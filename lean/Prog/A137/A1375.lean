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
import Seq.B000.C032
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C046
import Seq.B000.C048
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
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C004
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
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
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A137500: Binomial transform of b(n) = (0, 0, A007910).

The programs for A137500, the canonical program `A137500.P10173415657923203167` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A137500 has offset 0).

The definition of A137500 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A137500.P10173415657923203167

`3*a(n-1)+A009545(n-1)` with `a(0)=0`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A137500

/-- `3*a(n-1)+A009545(n-1)` -/
def P10173415657923203167.Spec : Prop :=
  ∀ n, P10173415657923203167.a n = A137500 n

theorem P10173415657923203167.correct : P10173415657923203167.Spec := by
  intro n
  simp only [A137500]

end A137500

/-! ## A137500.P12090759066335045874

`∑{#}[n-2, C(n, #+2)*A007910(#)]`
-/

namespace A137500.P12090759066335045874
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (Nat.choose n (k + 2) : ℤ) * A007910 k

end

end A137500.P12090759066335045874

namespace A137500

/-- `∑{#}[n-2, C(n, #+2)*A007910(#)]` -/
def P12090759066335045874.Spec : Prop :=
  ∀ n, P12090759066335045874.a n = A137500 n

end A137500

/-! ## A137500.P8652622366927857139

`5*a(n-1)-8*a(n-2)+6*a(n-3)` with `a(0)=0, a(1)=0, a(2)=1`
-/

namespace A137500.P8652622366927857139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 1] fun n a =>
  5 * a (n - 1) - 8 * a (n - 2) + 6 * a (n - 3)

end

end A137500.P8652622366927857139

namespace A137500

/-- `5*a(n-1)-8*a(n-2)+6*a(n-3)` -/
def P8652622366927857139.Spec : Prop :=
  ∀ n, P8652622366927857139.a n = A137500 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8652622366927857139.correct : P8652622366927857139.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A137500] [A137500.P8652622366927857139.a, A137500.P10173415657923203167.a] [A009545, A009545.P3649878572304201088.a]

end A137500

/-! ## A137500.P523125174710026085

`ogf(x^2/(1-5x+8x^2-6x^3))`
-/

namespace A137500.P523125174710026085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 1] [1, -5, 8, -6] n

end

end A137500.P523125174710026085

namespace A137500

/-- `ogf(x^2/(1-5x+8x^2-6x^3))` -/
def P523125174710026085.Spec : Prop :=
  ∀ n, P523125174710026085.a n = A137500 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P523125174710026085.correct : P523125174710026085.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A137500] [A137500.P523125174710026085.a, A137500.P10173415657923203167.a] [A009545, A009545.P3649878572304201088.a]

end A137500

/-! ## A137500.P14072511811070282996

`A005843(A116521(n+1))-∑[A115390(n)]`
-/

namespace A137500.P14072511811070282996
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115390 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A116521 (n + 1)).toNat - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A137500.P14072511811070282996

namespace A137500

/-- `A005843(A116521(n+1))-∑[A115390(n)]` -/
def P14072511811070282996.Spec : Prop :=
  ∀ n, P14072511811070282996.a n = A137500 n

end A137500

/-!
# A137501: The even numbers repeated, with alternating signs.

The programs for A137501, the canonical program `A137501.P11709509657593621733` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A137501 has offset 0).

The definition of A137501 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A137501.P13721160181246265456

`ogf(2x^2/(1+x-x^2-x^3))`
-/

namespace A137501.P13721160181246265456
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 2] [1, 1, -1, -1] n

end

end A137501.P13721160181246265456

namespace A137501

/-- `ogf(2x^2/(1+x-x^2-x^3))` -/
def P13721160181246265456.Spec : Prop :=
  ∀ n, P13721160181246265456.a n = A137501 n

end A137501

/-! ## A137501.P11709509657593621733

`(-1)^n*2*floor(n/2)`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A137501

/-- `(-1)^n*2*floor(n/2)` -/
def P11709509657593621733.Spec : Prop :=
  ∀ n, P11709509657593621733.a n = A137501 n

theorem P11709509657593621733.correct : P11709509657593621733.Spec := by
  intro n
  simp only [A137501]

end A137501

/-! ## A137501.P1445894304447660985

`Δ[n^(n%2)]`
-/

namespace A137501.P1445894304447660985
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ (n % 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A137501.P1445894304447660985

namespace A137501

/-- `Δ[n^(n%2)]` -/
def P1445894304447660985.Spec : Prop :=
  ∀ n, P1445894304447660985.a n = A137501 n

end A137501

/-! ## A137501.P11384633140235862967

`Δ[n^and(1, n)]`
-/

namespace A137501.P11384633140235862967
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ Nat.land 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A137501.P11384633140235862967

namespace A137501

/-- `Δ[n^and(1, n)]` -/
def P11384633140235862967.Spec : Prop :=
  ∀ n, P11384633140235862967.a n = A137501 n

end A137501

/-! ## A137501.P10417977118283651942

`Δ[gcd(or(1, n), n)]`
-/

namespace A137501.P10417977118283651942
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd (Nat.lor 1 n) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A137501.P10417977118283651942

namespace A137501

/-- `Δ[gcd(or(1, n), n)]` -/
def P10417977118283651942.Spec : Prop :=
  ∀ n, P10417977118283651942.a n = A137501 n

end A137501

/-! ## A137501.P8843102479254619369

`Δ[C(n, and(1, n))]`
-/

namespace A137501.P8843102479254619369
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n (Nat.land 1 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A137501.P8843102479254619369

namespace A137501

/-- `Δ[C(n, and(1, n))]` -/
def P8843102479254619369.Spec : Prop :=
  ∀ n, P8843102479254619369.a n = A137501 n

end A137501

/-! ## A137501.P17449904555241193679

`Δ[C(n, n²%2)]`
-/

namespace A137501.P17449904555241193679
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n (n ^ 2 % 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A137501.P17449904555241193679

namespace A137501

/-- `Δ[C(n, n²%2)]` -/
def P17449904555241193679.Spec : Prop :=
  ∀ n, P17449904555241193679.a n = A137501 n

end A137501

/-! ## A137501.P11647102854633810422

`Δ[(n-1)*and(1, n)]`
-/

namespace A137501.P11647102854633810422
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) * (Nat.land 1 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A137501.P11647102854633810422

namespace A137501

/-- `Δ[(n-1)*and(1, n)]` -/
def P11647102854633810422.Spec : Prop :=
  ∀ n, P11647102854633810422.a n = A137501 n

end A137501

/-! ## A137501.P14159348620290730872

`Δ[xor(1, n)%(n+1)]`
-/

namespace A137501.P14159348620290730872
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n % (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A137501.P14159348620290730872

namespace A137501

/-- `Δ[xor(1, n)%(n+1)]` -/
def P14159348620290730872.Spec : Prop :=
  ∀ n, P14159348620290730872.a n = A137501 n

end A137501

/-! ## A137501.P5076660808507142528

`Δ[lcm(1-n, and(1, n))]`
-/

namespace A137501.P5076660808507142528
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (1 - (n : ℤ)) (Nat.land 1 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A137501.P5076660808507142528

namespace A137501

/-- `Δ[lcm(1-n, and(1, n))]` -/
def P5076660808507142528.Spec : Prop :=
  ∀ n, P5076660808507142528.a n = A137501 n

end A137501

/-! ## A137501.P12121475532303364986

`-xor(-and(1, n), -n)`
-/

namespace A137501.P12121475532303364986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.xor (-(Nat.land 1 n : ℤ)) (-(n : ℤ))

end

end A137501.P12121475532303364986

namespace A137501

/-- `-xor(-and(1, n), -n)` -/
def P12121475532303364986.Spec : Prop :=
  ∀ n, P12121475532303364986.a n = A137501 n

end A137501

/-! ## A137501.P14933358055351204273

`gcd(2*n, and(1, n))-n`
-/

namespace A137501.P14933358055351204273
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.gcd (2 * n) (Nat.land 1 n) : ℤ) - (n : ℤ)

end

end A137501.P14933358055351204273

namespace A137501

/-- `gcd(2*n, and(1, n))-n` -/
def P14933358055351204273.Spec : Prop :=
  ∀ n, P14933358055351204273.a n = A137501 n

end A137501

/-! ## A137501.P15380405684593421213

`Δ[(n-1)%or(1, -n)]`
-/

namespace A137501.P15380405684593421213
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((n : ℤ) - 1) (Int.lor 1 (-(n : ℤ)))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A137501.P15380405684593421213

namespace A137501

/-- `Δ[(n-1)%or(1, -n)]` -/
def P15380405684593421213.Spec : Prop :=
  ∀ n, P15380405684593421213.a n = A137501 n

end A137501

/-! ## A137501.P15298932117768621516

`Δ[and(n-1, -n%2)]`
-/

namespace A137501.P15298932117768621516
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land ((n : ℤ) - 1) (Int.tmod (-(n : ℤ)) 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A137501.P15298932117768621516

namespace A137501

/-- `Δ[and(n-1, -n%2)]` -/
def P15298932117768621516.Spec : Prop :=
  ∀ n, P15298932117768621516.a n = A137501 n

end A137501

/-! ## A137501.P11254468080782751749

`Δ[C(n, 2-gcd(2, n²))]`
-/

namespace A137501.P11254468080782751749
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n (2 - (Nat.gcd 2 (n ^ 2) : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A137501.P11254468080782751749

namespace A137501

/-- `Δ[C(n, 2-gcd(2, n²))]` -/
def P11254468080782751749.Spec : Prop :=
  ∀ n, P11254468080782751749.a n = A137501 n

end A137501

/-! ## A137501.P10374811909598882248

`Δ[and(n, -((2*n)%4))]`
-/

namespace A137501.P10374811909598882248
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n : ℤ) (-((2 * n % 4 : ℕ) : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A137501.P10374811909598882248

namespace A137501

/-- `Δ[and(n, -((2*n)%4))]` -/
def P10374811909598882248.Spec : Prop :=
  ∀ n, P10374811909598882248.a n = A137501 n

end A137501

/-! ## A137501.P8928937978128409206

`Δ[C(n, 2*floor(n/2))]`
-/

namespace A137501.P8928937978128409206
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n (2 * ⌊(n : ℚ) / 2⌋).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A137501.P8928937978128409206

namespace A137501

/-- `Δ[C(n, 2*floor(n/2))]` -/
def P8928937978128409206.Spec : Prop :=
  ∀ n, P8928937978128409206.a n = A137501 n

end A137501

/-! ## A137501.P3237407697491185602

`∑[ogf(2x^2/(1+2x+x^2))]`
-/

namespace A137501.P3237407697491185602
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 2] [1, 2, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A137501.P3237407697491185602

namespace A137501

/-- `∑[ogf(2x^2/(1+2x+x^2))]` -/
def P3237407697491185602.Spec : Prop :=
  ∀ n, P3237407697491185602.a n = A137501 n

end A137501

/-! ## A137501.P8609207343167432276

`Δ[(n-1)*(n+2)%2]`
-/

namespace A137501.P8609207343167432276
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) * (((n + 2) % 2 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A137501.P8609207343167432276

namespace A137501

/-- `Δ[(n-1)*(n+2)%2]` -/
def P8609207343167432276.Spec : Prop :=
  ∀ n, P8609207343167432276.a n = A137501 n

end A137501

/-! ## A137501.P9800443613220111531

`Δ[lcm(2, lcm(2, n)-(n-1))]`
-/

namespace A137501.P9800443613220111531
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 2 ((Nat.lcm 2 n : ℤ) - ((n : ℤ) - 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A137501.P9800443613220111531

namespace A137501

/-- `Δ[lcm(2, lcm(2, n)-(n-1))]` -/
def P9800443613220111531.Spec : Prop :=
  ∀ n, P9800443613220111531.a n = A137501 n

end A137501

/-!
# A137502: Reverse sequence of powers in prime decomposition of n.

The programs for A137502, there is no canonical definition to state claims against.
-/

/-! ## A137502.P2423443243364536603

`A293448(A348717(1+n))`
-/

namespace A137502.P2423443243364536603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293448 (A348717 (1 + n)).toNat

end

end A137502.P2423443243364536603

/-! ## A137502.P11396518782872748944

`(A241916(n+1)+A241916(n+1))/A006530(2*(n+1))`
-/

namespace A137502.P11396518782872748944
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A241916 (n + 1) + A241916 (n + 1) : ℚ) / (A006530 (2 * (n + 1)) : ℚ)

end

end A137502.P11396518782872748944

/-! ## A137502.P13820753059792206147

`A293448(2*(n+1))/A006530(2*(n+1))`
-/

namespace A137502.P13820753059792206147
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A293448 (2 * (n + 1)) : ℚ) / (A006530 (2 * (n + 1)) : ℚ)

end

end A137502.P13820753059792206147

/-! ## A137502.P4960711108209368892

`A293448(2*(n+1))/A000040(A061395(2*(n+1)))`
-/

namespace A137502.P4960711108209368892
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A293448 (2 * (n + 1)) : ℚ) / (A000040 (A061395 (2 * (n + 1))).toNat : ℚ)

end

end A137502.P4960711108209368892

/-! ## A137502.P3548058371683136424

`A293448(2*(n+1))²/A293448(4*(n+1))`
-/

namespace A137502.P3548058371683136424
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A293448 (2 * (n + 1)) ^ 2 : ℚ) / (A293448 (4 * (n + 1)) : ℚ)

end

end A137502.P3548058371683136424

/-! ## A137502.P7622444017426855904

`A243057(A119416(n+1))/A117366(n+1)`
-/

namespace A137502.P7622444017426855904
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A243057 (A119416 (n + 1)).toNat : ℚ) / (A117366 (n + 1) : ℚ)

end

end A137502.P7622444017426855904

/-! ## A137502.P2900217188202243963

`A241916(A253560(n+1))/A006530(n+1)`
-/

namespace A137502.P2900217188202243963
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A241916 (A253560 (n + 1)).toNat : ℚ) / (A006530 (n + 1) : ℚ)

end

end A137502.P2900217188202243963

/-! ## A137502.P789398123091851793

`A241916((n+1)*A006530(n+1))/A006530(n+1)`
-/

namespace A137502.P789398123091851793
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A241916 ((n + 1 : ℤ) * A006530 (n + 1)).toNat : ℚ) / (A006530 (n + 1) : ℚ)

end

end A137502.P789398123091851793

/-! ## A137502.P10948889140465138925

`A241916((n+1)²)/A241916(n+1)`
-/

namespace A137502.P10948889140465138925
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A241916 ((n + 1) ^ 2) : ℚ) / (A241916 (n + 1) : ℚ)

end

end A137502.P10948889140465138925

/-! ## A137502.P15031458146371370720

`A040000(n)*A358195(n+1)`
-/

namespace A137502.P15031458146371370720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n * A358195 (n + 1)

end

end A137502.P15031458146371370720

/-!
# A137503: Number of Frobenius equivalence classes of size n over GF(2^n) with their trace equal to the trace of their inverse.

The programs for A137503, there is no canonical definition to state claims against.
-/

/-! ## A137503.P14267818449566733404

`A012265((n+1)*A300301(n))`
-/

namespace A137503.P14267818449566733404
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012265 ((n + 1 : ℤ) * A300301 n).toNat

end

end A137503.P14267818449566733404

/-! ## A137503.P736786399835793845

`A001319(A342576(2*n+5))-n`
-/

namespace A137503.P736786399835793845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001319 (A342576 (2 * n + 5)).toNat - (n : ℤ)

end

end A137503.P736786399835793845

/-!
# A137504: Limiting values of A136406: a(n) = A136406(m,m-n) for any m >= 2n.

The programs for A137504, there is no canonical definition to state claims against.
-/

/-! ## A137504.P1994313616090358491

`A136406(A004277(n²))`
-/

namespace A137504.P1994313616090358491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136406 (A004277 (n ^ 2)).toNat

end

end A137504.P1994313616090358491

/-! ## A137504.P3626349617763650512

`A136406((n+1)²+n²)`
-/

namespace A137504.P3626349617763650512
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136406 ((n + 1) ^ 2 + n ^ 2)

end

end A137504.P3626349617763650512

/-! ## A137504.P15318244317771759876

`A252474(A279328(n))`
-/

namespace A137504.P15318244317771759876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252474 (A279328 n).toNat

end

end A137504.P15318244317771759876

/-! ## A137504.P4431378122209121547

`A299703(A299069(n+1))`
-/

namespace A137504.P4431378122209121547
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299703 (A299069 (n + 1)).toNat

end

end A137504.P4431378122209121547

/-!
# A137505: Inverse binomial transform of A007910.

The programs for A137505, the canonical program `A137505.P5932675182532102781` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A137505 has offset 0).

The definition of A137505 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A137505.P5932675182532102781

`ogf((1+2x+x^2)/(1+x-2x^3))`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A137505

/-- `ogf((1+2x+x^2)/(1+x-2x^3))` -/
def P5932675182532102781.Spec : Prop :=
  ∀ n, P5932675182532102781.a n = A137505 n

theorem P5932675182532102781.correct : P5932675182532102781.Spec := by
  intro n
  simp only [A137505]

end A137505

/-! ## A137505.P230652170337525921

`∑[ogf((1+2x+x^2)/(1+2x+2x^2))]`
-/

namespace A137505.P230652170337525921
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 1] [1, 2, 2] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A137505.P230652170337525921

namespace A137505

/-- `∑[ogf((1+2x+x^2)/(1+2x+2x^2))]` -/
def P230652170337525921.Spec : Prop :=
  ∀ n, P230652170337525921.a n = A137505 n

/-- Found by the tactic `common_recurrence`. -/
theorem P230652170337525921.correct : P230652170337525921.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A137505, Nat.add_sub_cancel, A137505.P230652170337525921.f1, A137505.P230652170337525921.a, A137505.P5932675182532102781.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 2, 1] [1, 1, 0, -2] [1] [1, 1, 0, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 2, 1] [1, 2, 2] [1] [1, 2, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A137505

/-! ## A137505.P7046979023749365477

`4*(1-a(n-4))` with `a(0)=1, a(1)=1, a(2)=0, a(3)=2`
-/

namespace A137505.P7046979023749365477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 0, 2] fun n a =>
  4 * (1 - a (n - 4))

end

end A137505.P7046979023749365477

namespace A137505

/-- `4*(1-a(n-4))` -/
def P7046979023749365477.Spec : Prop :=
  ∀ n, P7046979023749365477.a n = A137505 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7046979023749365477.correct : P7046979023749365477.Spec := by
  sequence_tactic Tactics.keepers_merged [A137505] [A137505.P7046979023749365477.a, A137505.P5932675182532102781.a] []

end A137505

/-! ## A137505.P307274642728538947

`a(n-3)-a(n-1)+a(n-3)` with `a(0)=1, a(1)=1, a(2)=0`
-/

namespace A137505.P307274642728538947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 0] fun n a =>
  a (n - 3) - a (n - 1) + a (n - 3)

end

end A137505.P307274642728538947

namespace A137505

/-- `a(n-3)-a(n-1)+a(n-3)` -/
def P307274642728538947.Spec : Prop :=
  ∀ n, P307274642728538947.a n = A137505 n

/-- Found by the tactic `generating_function`. -/
theorem P307274642728538947.correct : P307274642728538947.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A137505, Nat.add_sub_cancel, A137505.P307274642728538947.a, A137505.P5932675182532102781.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A137505

/-! ## A137505.P10822982733860345918

`floor(a(n-3)-(a(n-1)-a(n-3)))` with `a(0)=1, a(1)=1, a(2)=0`

`floor` is left out, it is the identity on integers.
-/

namespace A137505.P10822982733860345918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 0] fun n a =>
  a (n - 3) - (a (n - 1) - a (n - 3))

end

end A137505.P10822982733860345918

namespace A137505

/-- `floor(a(n-3)-(a(n-1)-a(n-3)))` -/
def P10822982733860345918.Spec : Prop :=
  ∀ n, P10822982733860345918.a n = A137505 n

/-- Found by the tactic `generating_function`. -/
theorem P10822982733860345918.correct : P10822982733860345918.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A137505, Nat.add_sub_cancel, A137505.P10822982733860345918.a, A137505.P5932675182532102781.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A137505

/-! ## A137505.P15190049527763405516

`∑[a(n-3)-(a(n-1)-a(n-3))]` with `a(0)=1, a(1)=0, a(2)=-1, a(3)=2`
-/

namespace A137505.P15190049527763405516
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 0, -1, 2] fun n f1 =>
  f1 (n - 3) - (f1 (n - 1) - f1 (n - 3))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A137505.P15190049527763405516

namespace A137505

/-- `∑[a(n-3)-(a(n-1)-a(n-3))]` -/
def P15190049527763405516.Spec : Prop :=
  ∀ n, P15190049527763405516.a n = A137505 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15190049527763405516.correct : P15190049527763405516.Spec := by
  sequence_tactic Tactics.keepers_merged [A137505] [A137505.P15190049527763405516.f1, A137505.P15190049527763405516.a, A137505.P5932675182532102781.a] []

end A137505

/-! ## A137505.P2002080109735277738

`4-a(n-1)-a(n-1)-a(n-2)-a(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A137505.P2002080109735277738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  4 - a (n - 1) - a (n - 1) - a (n - 2) - a (n - 2)

end

end A137505.P2002080109735277738

namespace A137505

/-- `4-a(n-1)-a(n-1)-a(n-2)-a(n-2)` -/
def P2002080109735277738.Spec : Prop :=
  ∀ n, P2002080109735277738.a n = A137505 n

/-- Found by the tactic `generating_function`. -/
theorem P2002080109735277738.correct : P2002080109735277738.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A137505, Nat.add_sub_cancel, A137505.P2002080109735277738.a, A137505.P5932675182532102781.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A137505

/-! ## A137505.P6896412376714768052

`a(n-1)-A108520(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A137505.P6896412376714768052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (n - 1) - A108520 (n - 2)

end

end A137505.P6896412376714768052

namespace A137505

/-- `a(n-1)-A108520(n-2)` -/
def P6896412376714768052.Spec : Prop :=
  ∀ n, P6896412376714768052.a n = A137505 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6896412376714768052.correct : P6896412376714768052.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A137505] [A137505.P6896412376714768052.a, A137505.P5932675182532102781.a] [A108520, A108520.P3281839290057182931.a]

end A137505

/-! ## A137505.P1568329743832122697

`(∑[-A009116(n+1)]+1)/2`
-/

namespace A137505.P1568329743832122697
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A009116 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j + 1 : ℤ) : ℚ) / 2

end

end A137505.P1568329743832122697

namespace A137505

/-- `(∑[-A009116(n+1)]+1)/2` -/
def P1568329743832122697.Spec : Prop :=
  ∀ n, P1568329743832122697.a n = (A137505 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1568329743832122697.correct : P1568329743832122697.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A137505] [A137505.P1568329743832122697.f1, A137505.P1568329743832122697.a, A137505.P5932675182532102781.a] [A009116, A009116.P721434042884447878.a, A146559, A146559.P10823798363315330489.a]

end A137505

/-! ## A137505.P15942577556938343215

`A009116(n)+∑[A084102(n)]-1`
-/

namespace A137505.P15942577556938343215
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084102 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009116 n + (∑ j ∈ Finset.range (n + 1), f1 j - 1)

end

end A137505.P15942577556938343215

namespace A137505

/-- `A009116(n)+∑[A084102(n)]-1` -/
def P15942577556938343215.Spec : Prop :=
  ∀ n, P15942577556938343215.a n = A137505 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15942577556938343215.correct : P15942577556938343215.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A137505] [A137505.P15942577556938343215.f1, A137505.P15942577556938343215.a, A137505.P5932675182532102781.a] [A009116, A009116.P721434042884447878.a, A084102, A084102.P17820667499074235676.a, A146559, A146559.P10823798363315330489.a]

end A137505

/-! ## A137505.P16882919780449936564

`A009116(n)+1-∑[A108520(n)]`
-/

namespace A137505.P16882919780449936564
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108520 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009116 n + (1 - ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A137505.P16882919780449936564

namespace A137505

/-- `A009116(n)+1-∑[A108520(n)]` -/
def P16882919780449936564.Spec : Prop :=
  ∀ n, P16882919780449936564.a n = A137505 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16882919780449936564.correct : P16882919780449936564.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A137505] [A137505.P16882919780449936564.f1, A137505.P16882919780449936564.a, A137505.P5932675182532102781.a] [A009116, A009116.P721434042884447878.a, A108520, A108520.P3281839290057182931.a, A146559, A146559.P10823798363315330489.a]

end A137505

/-! ## A137505.P13212710592119515459

`(A137470(n)+1)/2`
-/

namespace A137505.P13212710592119515459
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A137470 n + 1 : ℚ) / 2

end

end A137505.P13212710592119515459

namespace A137505

/-- `(A137470(n)+1)/2` -/
def P13212710592119515459.Spec : Prop :=
  ∀ n, P13212710592119515459.a n = (A137505 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P13212710592119515459.correct : P13212710592119515459.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A137505, Nat.add_sub_cancel, A137505.P13212710592119515459.a, A137505.P5932675182532102781.a, A137470, A137470.P1967813595513653783.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 2, 1] [1, 1, 0, -2] [1] [1, 1, 0, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 2] [1, 1, 0, -2] [1] [1, 1, 0, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A137505

/-! ## A137505.P2494500837787986518

`A108520(n+1)/2-∑[A108520(n+1)]`
-/

namespace A137505.P2494500837787986518
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108520 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A108520 (n + 1) : ℚ) / 2 - ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ)

end

end A137505.P2494500837787986518

namespace A137505

/-- `A108520(n+1)/2-∑[A108520(n+1)]` -/
def P2494500837787986518.Spec : Prop :=
  ∀ n, P2494500837787986518.a n = (A137505 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2494500837787986518.correct : P2494500837787986518.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A137505] [A137505.P2494500837787986518.f1, A137505.P2494500837787986518.a, A137505.P5932675182532102781.a] [A108520, A108520.P3281839290057182931.a]

end A137505

/-! ## A137505.P17287117179153190828

`(∏[-(2/a(n-1)+2)]+4)/5` with `a(0)=1, a(1)=1`
-/

namespace A137505.P17287117179153190828
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  -(2 / f1 (n - 1) + 2)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (∏ j ∈ Finset.range (n + 1), f1 j + 4) / 5

end

end A137505.P17287117179153190828

namespace A137505

/-- `(∏[-(2/a(n-1)+2)]+4)/5` -/
def P17287117179153190828.Spec : Prop :=
  ∀ n, P17287117179153190828.a n = (A137505 n : ℚ)

end A137505

/-! ## A137505.P4372464770568657541

`(∑[A090132(n)]+1)/2`
-/

namespace A137505.P4372464770568657541
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090132 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j + 1 : ℤ) : ℚ) / 2

end

end A137505.P4372464770568657541

namespace A137505

/-- `(∑[A090132(n)]+1)/2` -/
def P4372464770568657541.Spec : Prop :=
  ∀ n, P4372464770568657541.a n = (A137505 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4372464770568657541.correct : P4372464770568657541.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A137505] [A137505.P4372464770568657541.f1, A137505.P4372464770568657541.a, A137505.P5932675182532102781.a] [A090132, A090132.P12173721879526071538.a]

end A137505

/-! ## A137505.P1632452127668704926

`A137470(n+1)+A009116(n)-A137426(n+1)`
-/

namespace A137505.P1632452127668704926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137470 (n + 1) + (A009116 n - A137426 (n + 1))

end

end A137505.P1632452127668704926

namespace A137505

/-- `A137470(n+1)+A009116(n)-A137426(n+1)` -/
def P1632452127668704926.Spec : Prop :=
  ∀ n, P1632452127668704926.a n = A137505 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1632452127668704926.correct : P1632452127668704926.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A137505] [A137505.P1632452127668704926.a, A137505.P5932675182532102781.a] [A009116, A009116.P721434042884447878.a, A137426, A137426.P13244163208833681710.a, A137470, A137470.P1967813595513653783.a, A146559, A146559.P10823798363315330489.a]

end A137505

/-! ## A137505.P7711853432004696514

`∑{#}[n, (-1)^(n-#)*C(n, #)*A007910(#)]`
-/

namespace A137505.P7711853432004696514
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A007910 k : ℚ)

end

end A137505.P7711853432004696514

namespace A137505

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A007910(#)]` -/
def P7711853432004696514.Spec : Prop :=
  ∀ n, P7711853432004696514.a n = (A137505 n : ℚ)

end A137505

/-!
# A137506: a(2*n+1) = 141 + 124*n, a(2*n+2) = |a(2*n) - 24| with a(2)=59, thus a(4,6,8,...) = 35,11,13,11,13...

The programs for A137506, the canonical program `A137506.P5169515490967183314` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A137506 has offset 1).

The definition of A137506 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A137506.P15746641440872503940

`ogf((141+59x+124x^2-24x^3-17x^4-83x^5+26x^7+22x^9)/(1-x^2-x^4+x^6))`
-/

namespace A137506.P15746641440872503940
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [141, 59, 124, -24, -17, -83, 0, 26, 0, 22] [1, 0, -1, 0, -1, 0, 1] n

end

end A137506.P15746641440872503940

namespace A137506

/-- `ogf((141+59x+124x^2-24x^3-17x^4-83x^5+26x^7+22x^9)/(1-x^2-x^4+x^6))` -/
def P15746641440872503940.Spec : Prop :=
  ∀ n, P15746641440872503940.a n = A137506 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P15746641440872503940.correct : P15746641440872503940.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A137506, Nat.add_sub_cancel, A137506.P15746641440872503940.a, A137506.P5169515490967183314.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 10 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 10) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 10 - 2 = m + 8 by omega, show m + 8 < m + 10 by omega, show m + 10 - 4 = m + 6 by omega, show m + 6 < m + 10 by omega, show m + 10 - 6 = m + 4 by omega, show m + 4 < m + 10 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 10) _ _ (by simp)]
        simp only [show m + 10 - 2 = m + 8 by omega, show m + 8 < m + 10 by omega, show m + 10 - 4 = m + 6 by omega, show m + 6 < m + 10 by omega, show m + 10 - 6 = m + 4 by omega, show m + 4 < m + 10 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A137506

/-! ## A137506.P5169515490967183314

`a(n-2)+a(n-4)-a(n-6)` with `a(0)=141, a(1)=59, a(2)=265, a(3)=35, a(4)=389, a(5)=11, a(6)=513, a(7)=13, a(8)=637, a(9)=11`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A137506

/-- `a(n-2)+a(n-4)-a(n-6)` -/
def P5169515490967183314.Spec : Prop :=
  ∀ n, P5169515490967183314.a n = A137506 (n + 1)

theorem P5169515490967183314.correct : P5169515490967183314.Spec := by
  intro n
  simp only [A137506, Nat.add_sub_cancel]

end A137506

/-!
# A137507: a(n) = 100^[n/10] + 2*n*10^[n/10]: inspired by Engel expansion of Pi.

The programs for A137507, the canonical program `A137507.P15363507378294162363` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A137507 has offset 0).

The definition of A137507 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A137507.P15363507378294162363

`(n+10^floor(n/10))²-n²`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A137507

/-- `(n+10^floor(n/10))²-n²` -/
def P15363507378294162363.Spec : Prop :=
  ∀ n, P15363507378294162363.a n = (A137507 n : ℚ)

end A137507

/-! ## A137507.P10887246593643430065

`record[gcd(A118868(n+1)², ∑[n])]`
-/

namespace A137507.P10887246593643430065
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A118868 (n + 1) ^ 2) ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A137507.P10887246593643430065

namespace A137507

/-- `record[gcd(A118868(n+1)², ∑[n])]` -/
def P10887246593643430065.Spec : Prop :=
  ∀ n, (P10887246593643430065.a n : ℤ) = A137507 n

end A137507

/-! ## A137507.P5107356607680587908

`record[gcd(A274846(n+2)², ∑[n+1])]`
-/

namespace A137507.P5107356607680587908
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A274846 (n + 2) ^ 2) ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A137507.P5107356607680587908

namespace A137507

/-- `record[gcd(A274846(n+2)², ∑[n+1])]` -/
def P5107356607680587908.Spec : Prop :=
  ∀ n, (P5107356607680587908.a n : ℤ) = A137507 n

end A137507

/-! ## A137507.P15527932674110441813

`Δ[A117707(A277209(n))²]`
-/

namespace A137507.P15527932674110441813
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117707 (A277209 n).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A137507.P15527932674110441813

namespace A137507

/-- `Δ[A117707(A277209(n))²]` -/
def P15527932674110441813.Spec : Prop :=
  ∀ n, P15527932674110441813.a n = A137507 n

end A137507

/-! ## A137507.P9996838147296499446

`Δ[(A193979(∑[A056960(n)])-1)²]`
-/

namespace A137507.P9996838147296499446
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056960 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A193979 (∑ j ∈ Finset.range (n + 1), f2 j).toNat - 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A137507.P9996838147296499446

namespace A137507

/-- `Δ[(A193979(∑[A056960(n)])-1)²]` -/
def P9996838147296499446.Spec : Prop :=
  ∀ n, P9996838147296499446.a n = A137507 n

end A137507

/-!
# A137508: Successive structures of alkaline earth metals (periodic table elements from 2nd column).

The programs for A137508, there is no canonical definition to state claims against.
-/

/-! ## A137508.P2574438438210942539

`A168281(2+n)`
-/

namespace A137508.P2574438438210942539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168281 (2 + n)

end

end A137508.P2574438438210942539

/-! ## A137508.P2827150060314644829

`2*A106314(2+n)`
-/

namespace A137508.P2827150060314644829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A106314 (2 + n)

end

end A137508.P2827150060314644829

/-! ## A137508.P12160854470676051057

`2*A003983(2+n)²`
-/

namespace A137508.P12160854470676051057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A003983 (2 + n) ^ 2

end

end A137508.P12160854470676051057

/-! ## A137508.P12378864686188790172

`2*A087062(n+2)²`
-/

namespace A137508.P12378864686188790172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A087062 (n + 2) ^ 2

end

end A137508.P12378864686188790172

/-! ## A137508.P8985356506944330167

`2*(A004197(n+1)+1)²`
-/

namespace A137508.P8985356506944330167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A004197 (n + 1) + 1) ^ 2

end

end A137508.P8985356506944330167

/-!
# A137509: a(1)=2. For n >= 2, a(n) = the smallest integer > a(n-1) that has the same multiset of prime-factorization exponents as n has.

The programs for A137509, there is no canonical definition to state claims against.
-/

/-! ## A137509.P8447265765718891199

`A178442(n+1)+A008683(A056450(n))`
-/

namespace A137509.P8447265765718891199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178442 (n + 1) + A008683 (A056450 n).toNat

end

end A137509.P8447265765718891199

/-! ## A137509.P14870486308783805017

`A178442(n+1)+A000045(A091536(n))`
-/

namespace A137509.P14870486308783805017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178442 (n + 1) + A000045 (A091536 n).toNat

end

end A137509.P14870486308783805017

/-! ## A137509.P5700838592398806440

`A178442(n+1)+A010054(A178440(n))`
-/

namespace A137509.P5700838592398806440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178442 (n + 1) + A010054 (A178440 n).toNat

end

end A137509.P5700838592398806440

/-! ## A137509.P3106414701215841415

`A209229(A000716(n))+A178442(n+1)`
-/

namespace A137509.P3106414701215841415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209229 (A000716 n).toNat + A178442 (n + 1)

end

end A137509.P3106414701215841415

/-! ## A137509.P4109330789670844450

`A178442(n+1)+A010054(A384175(n))`
-/

namespace A137509.P4109330789670844450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178442 (n + 1) + A010054 (A384175 n).toNat

end

end A137509.P4109330789670844450

/-!
# A137510: Irregular triangle read by rows in which row n lists the divisors of n in the range 1 < d < n; or 0 if there are no such divisors.

The programs for A137510, there is no canonical definition to state claims against.
-/

/-! ## A137510.P15037674399811780005

`A247303(n)%A006530(A080549(n))`
-/

namespace A137510.P15037674399811780005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A247303 n) (A006530 (A080549 n).toNat)

end

end A137510.P15037674399811780005

/-! ## A137510.P4584085734344460672

`and(A126052(A076345(n+1)), A247303(n))`
-/

namespace A137510.P4584085734344460672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A126052 (A076345 (n + 1)).toNat) (A247303 n)

end

end A137510.P4584085734344460672

/-! ## A137510.P12091091762073460519

`A057078(A157401(2*(n+2)))*A247303(n)`
-/

namespace A137510.P12091091762073460519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057078 (A157401 (2 * (n + 2))).toNat * A247303 n

end

end A137510.P12091091762073460519

/-! ## A137510.P10067073777532569256

`and(A247303(n), A285961(A217356(n+1)))`
-/

namespace A137510.P10067073777532569256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A247303 n) (A285961 (A217356 (n + 1)).toNat)

end

end A137510.P10067073777532569256

/-!
# A137512: The number of nodes visible from underneath a binary tree, where the nodes are placed such that the innermost of the two sprouting nodes should be underneath the mother.

The programs for A137512, there is no canonical definition to state claims against.
-/

/-! ## A137512.P15169003503964398620

`fp[2*n+1-xor(n, 2*n+1)/(n+1)]`
-/

namespace A137512.P15169003503964398620
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * n + 1 : ℚ) - (Nat.xor n (2 * n + 1) : ℚ) / (n + 1 : ℚ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0

end

end A137512.P15169003503964398620

/-! ## A137512.P5238718616372315159

`round(A346302(n+1)/4)`
-/

namespace A137512.P5238718616372315159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A346302 (n + 1) : ℚ) / 4)

end

end A137512.P5238718616372315159

/-! ## A137512.P8315082578352179990

`∑[A080950(n+1)%2]`
-/

namespace A137512.P8315082578352179990
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A080950 (n + 1)) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A137512.P8315082578352179990

/-! ## A137512.P6009270297991697280

`∑[char[A346301(n+2)]]+1`
-/

namespace A137512.P6009270297991697280
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346301 (n + 2)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A137512.P6009270297991697280

/-! ## A137512.P11615694737516581564

`floor((n-A079882(n))/2)+2`
-/

namespace A137512.P11615694737516581564
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((n : ℤ) - A079882 n : ℚ) / 2⌋ + 2

end

end A137512.P11615694737516581564

/-!
# A137513: Triangle read by rows: the coefficients of the Mittag-Leffler polynomials.

The programs for A137513, there is no canonical definition to state claims against.
-/

/-! ## A137513.P4191211874890316075

`T(n-1,k-1)+T(n-1,k-1)+(1-row(n))*(2-row(n))*T(n-2,k)` with `a(0)=1`
-/

namespace A137513.P4191211874890316075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n + (SequenceMachineLib.triUpLeft a n + (1 - (SequenceMachineLib.triRow n : ℤ)) * (2 - (SequenceMachineLib.triRow n : ℤ)) * SequenceMachineLib.triUp2 a n)

end

end A137513.P4191211874890316075

/-! ## A137513.P3668111004166198227

`2^col(n)*A111594(n)`
-/

namespace A137513.P3668111004166198227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ SequenceMachineLib.triCol n : ℤ) * A111594 n

end

end A137513.P3668111004166198227

/-! ## A137513.P5816369572828417201

`A059268(n)*A111594(n)`
-/

namespace A137513.P5816369572828417201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059268 n * A111594 n

end

end A137513.P5816369572828417201

/-! ## A137513.P3714459407697252469

`A111594(n)*A130125(n)`
-/

namespace A137513.P3714459407697252469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111594 n * A130125 n

end

end A137513.P3714459407697252469

/-! ## A137513.P1784705259649529436

`2^A025682(n+1)*A111594(n)`
-/

namespace A137513.P1784705259649529436
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A025682 (n + 1) : ℤ) * (A111594 n : ℚ)

end

end A137513.P1784705259649529436

/-! ## A137513.P16681969753311035193

`A000079(A002262(n))*A111594(n)`
-/

namespace A137513.P16681969753311035193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A002262 n).toNat * A111594 n

end

end A137513.P16681969753311035193

/-! ## A137513.P10376117575171709647

`A003958(A036561(n))*A111594(n)`
-/

namespace A137513.P10376117575171709647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003958 (A036561 n).toNat * A111594 n

end

end A137513.P10376117575171709647

/-! ## A137513.P13552821734982034406

`A036561(A112367(n))*A111594(n)`
-/

namespace A137513.P13552821734982034406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036561 (A112367 n).toNat * A111594 n

end

end A137513.P13552821734982034406

/-! ## A137513.P17415114831094382750

`A111594(n)*A130321(A061579(n))`
-/

namespace A137513.P17415114831094382750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111594 n * A130321 (A061579 n).toNat

end

end A137513.P17415114831094382750

/-! ## A137513.P9703908632736994873

`A011782(A002260(n+1))*A111594(n)`
-/

namespace A137513.P9703908632736994873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 (A002260 (n + 1)).toNat * A111594 n

end

end A137513.P9703908632736994873

/-!
# A137515: Maximal number of right triangles in n turns of Pythagoras's snail.

The programs for A137515, there is no canonical definition to state claims against.
-/

/-! ## A137515.P5494885357642592594

`A072895(n+1)-1`
-/

namespace A137515.P5494885357642592594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072895 (n + 1) - 1

end

end A137515.P5494885357642592594

/-! ## A137515.P9269457771952854656

`∑[A295338(n+1)]-1`
-/

namespace A137515.P9269457771952854656
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295338 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A137515.P9269457771952854656

/-! ## A137515.P12174126658191762692

`A066182(A072895(n+1))`
-/

namespace A137515.P12174126658191762692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066182 (A072895 (n + 1)).toNat

end

end A137515.P12174126658191762692

/-! ## A137515.P13375113733931211595

`record[A072895(A065648(n))-1]`
-/

namespace A137515.P13375113733931211595
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072895 (A065648 n).toNat - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A137515.P13375113733931211595

/-! ## A137515.P11506744503596716415

`1+A295339(n+1)`
-/

namespace A137515.P11506744503596716415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A295339 (n + 1)

end

end A137515.P11506744503596716415

/-!
# A137516: Let 2n = p + q where p and q are primes. Take the p and q that produce the smallest product, then set a(n) = p*q - 2n.

The programs for A137516, there is no canonical definition to state claims against.
-/

/-! ## A137516.P8107952627683329730

`A073046(n+2)-2*(n+2)`
-/

namespace A137516.P8107952627683329730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073046 (n + 2) - (2 * (n + 2) : ℤ)

end

end A137516.P8107952627683329730

/-! ## A137516.P14039078190192932754

`(n+1)²-(A047949(n+2)²+1)`
-/

namespace A137516.P14039078190192932754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) - (A047949 (n + 2) ^ 2 + 1)

end

end A137516.P14039078190192932754

/-! ## A137516.P15581881562600884250

`A005563(n)-A047949(n+2)²`
-/

namespace A137516.P15581881562600884250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005563 n - A047949 (n + 2) ^ 2

end

end A137516.P15581881562600884250

/-! ## A137516.P6158038491037096801

`A073046(n+2)-1-A144396(n+1)`
-/

namespace A137516.P6158038491037096801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073046 (n + 2) - 1 - A144396 (n + 1)

end

end A137516.P6158038491037096801

/-! ## A137516.P18271044500481621581

`A073046(n+2)-2-A317440(n+1)`
-/

namespace A137516.P18271044500481621581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073046 (n + 2) - 2 - A317440 (n + 1)

end

end A137516.P18271044500481621581

/-! ## A137516.P8403342599687784820

`A073046(n+2)-A049653(n+2)-A060265(n+2)`
-/

namespace A137516.P8403342599687784820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073046 (n + 2) - A049653 (n + 2) - A060265 (n + 2)

end

end A137516.P8403342599687784820

/-! ## A137516.P7661579473207008122

`(n+1)²-(A002620(A303603(n+2))+1)`
-/

namespace A137516.P7661579473207008122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) - (A002620 (A303603 (n + 2)).toNat + 1)

end

end A137516.P7661579473207008122

/-! ## A137516.P11449138854707614244

`A003958(A073046(n+2))-1`
-/

namespace A137516.P11449138854707614244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003958 (A073046 (n + 2)).toNat - 1

end

end A137516.P11449138854707614244

/-! ## A137516.P11563670456263361312

`A075255(A073046(n+2))`
-/

namespace A137516.P11563670456263361312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075255 (A073046 (n + 2)).toNat

end

end A137516.P11563670456263361312

/-! ## A137516.P14303557763615542374

`A023445(A073046(n+2)-A005408(n))`
-/

namespace A137516.P14303557763615542374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023445 (A073046 (n + 2) - A005408 n).toNat

end

end A137516.P14303557763615542374

/-!
# A137517: a(0) = 121; for n>0, a(n) = a(n-1) - n + 1.

The programs for A137517, the canonical program `A137517.P9975030600692947567` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A137517 has offset 0).

The definition of A137517 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)-n+1` (program `A137517.P9975030600692947567`, by `A137517.P9975030600692947567.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A137517.P9975030600692947567

`a(n-1)-n+1` with `a(0)=121`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A137517

/-- `a(n-1)-n+1` -/
def P9975030600692947567.Spec : Prop :=
  ∀ n, P9975030600692947567.a n = A137517 n

theorem P9975030600692947567.correct : P9975030600692947567.Spec := by
  intro n
  simp only [A137517]

end A137517

/-! ## A137517.P1457339389180246595

`ogf((121-242x+120x^2)/(1-3x+3x^2-x^3))`
-/

namespace A137517.P1457339389180246595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [121, -242, 120] [1, -3, 3, -1] n

end

end A137517.P1457339389180246595

namespace A137517

/-- `ogf((121-242x+120x^2)/(1-3x+3x^2-x^3))` -/
def P1457339389180246595.Spec : Prop :=
  ∀ n, P1457339389180246595.a n = A137517 n

/-- Found by the tactic `generating_function`. -/
theorem P1457339389180246595.correct : P1457339389180246595.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A137517, Nat.add_sub_cancel, A137517.P1457339389180246595.a, A137517.P9975030600692947567.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A137517

/-! ## A137517.P961401829681949289

`1/2*(242-n²+n)`
-/

namespace A137517.P961401829681949289
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 2 * (242 - (n ^ 2 : ℤ) + (n : ℤ) : ℚ)

end

end A137517.P961401829681949289

namespace A137517

/-- `1/2*(242-n²+n)` -/
def P961401829681949289.Spec : Prop :=
  ∀ n, P961401829681949289.a n = (A137517 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P961401829681949289.correct : P961401829681949289.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A137517, Nat.add_sub_cancel, A137517.P961401829681949289.a, A137517.P9975030600692947567.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A137517, Nat.add_sub_cancel, A137517.P961401829681949289.a, A137517.P9975030600692947567.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A137517

/-! ## A137517.P9833234871748992284

`121-C(n, 2)`
-/

namespace A137517.P9833234871748992284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  121 - (Nat.choose n 2 : ℤ)

end

end A137517.P9833234871748992284

namespace A137517

/-- `121-C(n, 2)` -/
def P9833234871748992284.Spec : Prop :=
  ∀ n, P9833234871748992284.a n = A137517 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9833234871748992284.correct : P9833234871748992284.Spec := by
  sequence_tactic Tactics.keepers_merged [A137517] [A137517.P9833234871748992284.a, A137517.P9975030600692947567.a] []

end A137517

/-! ## A137517.P8093356382630527557

`∑[gcd(11, dr(n))²-n]`
-/

namespace A137517.P8093356382630527557
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.gcd 11 (SequenceMachineLib.digitalRoot (n : ℤ)) ^ 2 : ℤ) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A137517.P8093356382630527557

namespace A137517

/-- `∑[gcd(11, dr(n))²-n]` -/
def P8093356382630527557.Spec : Prop :=
  ∀ n, P8093356382630527557.a n = A137517 n

end A137517

/-! ## A137517.P9745459657819622277

`a(n-1)-(n-1)` with `a(0)=121`
-/

namespace A137517.P9745459657819622277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [121] fun n a =>
  a (n - 1) - ((n : ℤ) - 1)

end

end A137517.P9745459657819622277

namespace A137517

/-- `a(n-1)-(n-1)` -/
def P9745459657819622277.Spec : Prop :=
  ∀ n, P9745459657819622277.a n = A137517 n

/-- Found by the tactic `unfold_ring`. -/
theorem P9745459657819622277.correct : P9745459657819622277.Spec := by
  intro n
  simp only [A137517, Nat.add_sub_cancel, A137517.P9745459657819622277.a, A137517.P9975030600692947567.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A137517

/-! ## A137517.P7771181698100844348

`A080956(n)+120`
-/

namespace A137517.P7771181698100844348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080956 n + 120

end

end A137517.P7771181698100844348

namespace A137517

/-- `A080956(n)+120` -/
def P7771181698100844348.Spec : Prop :=
  ∀ n, P7771181698100844348.a n = A137517 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7771181698100844348.correct : P7771181698100844348.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A137517] [A137517.P7771181698100844348.a, A137517.P9975030600692947567.a] [A080956, A080956.P12689175688767201437.a, A000217, A000217.P10269402890581615239.a]

end A137517

/-! ## A137517.P8340858381124168806

`1-n+a(A023443(n))` with `a(0)=121`
-/

namespace A137517.P8340858381124168806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [121] fun n a =>
  1 - (n : ℤ) + a (A023443 n).toNat

end

end A137517.P8340858381124168806

namespace A137517

/-- `1-n+a(A023443(n))` -/
def P8340858381124168806.Spec : Prop :=
  ∀ n, P8340858381124168806.a n = A137517 n

end A137517

/-! ## A137517.P14720035898723984933

`∑[gcd(n, A023279(n+1)²)-n]`
-/

namespace A137517.P14720035898723984933
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd (n : ℤ) (A023279 (n + 1) ^ 2) : ℤ) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A137517.P14720035898723984933

namespace A137517

/-- `∑[gcd(n, A023279(n+1)²)-n]` -/
def P14720035898723984933.Spec : Prop :=
  ∀ n, P14720035898723984933.a n = A137517 n

end A137517

/-! ## A137517.P17388280544601400260

`∑[gcd(A001222(n+1), A049048(n+2))-n]`
-/

namespace A137517.P17388280544601400260
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd (A001222 (n + 1)) (A049048 (n + 2)) : ℤ) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A137517.P17388280544601400260

namespace A137517

/-- `∑[gcd(A001222(n+1), A049048(n+2))-n]` -/
def P17388280544601400260.Spec : Prop :=
  ∀ n, P17388280544601400260.a n = A137517 n

end A137517

/-!
# A137519: a(1)=1. a(2)=2. For n>=3, a(n) = the smallest integer > a(n-1) that is coprime to (a(n-1)+1)*(a(n-2)+1).

The programs for A137519, there is no canonical definition to state claims against.
-/

/-! ## A137519.P10897511911311495835

`lt[A003415(n), A363625(A371246(n+1))]`
-/

namespace A137519.P10897511911311495835
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363625 (A371246 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A137519.P10897511911311495835

/-! ## A137519.P7188335064564711321

`A000040(n+1)-A054054(A179959(n))`
-/

namespace A137519.P7188335064564711321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) - A054054 (A179959 n).toNat

end

end A137519.P7188335064564711321

/-! ## A137519.P12828630167215950203

`A000040(n+1)-A261517(A023023(n+3))`
-/

namespace A137519.P12828630167215950203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) - A261517 (A023023 (n + 3)).toNat

end

end A137519.P12828630167215950203

/-! ## A137519.P13035398880877692404

`A000040(n+1)-A000129(A179959(n))`
-/

namespace A137519.P13035398880877692404
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) - A000129 (A179959 n).toNat

end

end A137519.P13035398880877692404

/-! ## A137519.P6866922682625735224

`A000040(n+1)-A035185(A283477(n))`
-/

namespace A137519.P6866922682625735224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) - A035185 (A283477 n).toNat

end

end A137519.P6866922682625735224

/-!
# A137521: Prime numbers concatenated with 45.

The programs for A137521, the canonical program `A137521.P15071082635701805979` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A137521 has offset 1).

The definition of A137521 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A137521.P15071082635701805979

`100*A000040(n+1)+45`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A137521

/-- `100*A000040(n+1)+45` -/
def P15071082635701805979.Spec : Prop :=
  ∀ n, P15071082635701805979.a n = A137521 (n + 1)

theorem P15071082635701805979.correct : P15071082635701805979.Spec := by
  intro n
  simp only [A137521, Nat.add_sub_cancel]

end A137521

/-! ## A137521.P5845985036463759859

`5*A137558(n+1)`
-/

namespace A137521.P5845985036463759859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A137558 (n + 1)

end

end A137521.P5845985036463759859

namespace A137521

/-- `5*A137558(n+1)` -/
def P5845985036463759859.Spec : Prop :=
  ∀ n, P5845985036463759859.a n = A137521 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5845985036463759859.correct : P5845985036463759859.Spec := by
  intro n
  simp only [A137521, Nat.add_sub_cancel, A137521.P5845985036463759859.a, A137521.P15071082635701805979.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A137558, A137558.P7502320317032024637.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A137521

/-! ## A137521.P311171472292394913

`50*A100484(n+1)+45`
-/

namespace A137521.P311171472292394913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  50 * A100484 (n + 1) + 45

end

end A137521.P311171472292394913

namespace A137521

/-- `50*A100484(n+1)+45` -/
def P311171472292394913.Spec : Prop :=
  ∀ n, P311171472292394913.a n = A137521 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P311171472292394913.correct : P311171472292394913.Spec := by
  intro n
  simp only [A137521, Nat.add_sub_cancel, A137521.P311171472292394913.a, A137521.P15071082635701805979.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A100484, A100484.P9678625670825099636.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A137521

/-! ## A137521.P7449334696640008414

`50*A089241(n+1)-55`
-/

namespace A137521.P7449334696640008414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  50 * A089241 (n + 1) - 55

end

end A137521.P7449334696640008414

namespace A137521

/-- `50*A089241(n+1)-55` -/
def P7449334696640008414.Spec : Prop :=
  ∀ n, P7449334696640008414.a n = A137521 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7449334696640008414.correct : P7449334696640008414.Spec := by
  intro n
  simp only [A137521, Nat.add_sub_cancel, A137521.P7449334696640008414.a, A137521.P15071082635701805979.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A089241, A089241.P14705987553220613803.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A137521

/-! ## A137521.P12661084035975751759

`5*xor(3, 10*(2*p?[abs(xor(n, -2))]+1))`
-/

namespace A137521.P12661084035975751759
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.xor (n : ℤ) (-2)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * Int.xor 3 (10 * (2 * f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + 1))

end

end A137521.P12661084035975751759

namespace A137521

/-- `5*xor(3, 10*(2*p?[abs(xor(n, -2))]+1))` -/
def P12661084035975751759.Spec : Prop :=
  ∀ n, P12661084035975751759.a n = A137521 (n + 1)

end A137521

/-! ## A137521.P14402674696556064320

`A053743(A000040(n+1))`
-/

namespace A137521.P14402674696556064320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053743 (A000040 (n + 1)).toNat

end

end A137521.P14402674696556064320

namespace A137521

/-- `A053743(A000040(n+1))` -/
def P14402674696556064320.Spec : Prop :=
  ∀ n, P14402674696556064320.a n = A137521 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14402674696556064320.correct : P14402674696556064320.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A137521] [A137521.P14402674696556064320.a, A137521.P15071082635701805979.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A053743, A053743.P1433997258938577713.a]

end A137521

/-! ## A137521.P10770316091328745536

`A008587(A137558(n+1))`
-/

namespace A137521.P10770316091328745536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008587 (A137558 (n + 1)).toNat

end

end A137521.P10770316091328745536

namespace A137521

/-- `A008587(A137558(n+1))` -/
def P10770316091328745536.Spec : Prop :=
  ∀ n, P10770316091328745536.a n = A137521 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10770316091328745536.correct : P10770316091328745536.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A137521] [A137521.P10770316091328745536.a, A137521.P15071082635701805979.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A008587, A008587.P15238079008432610842.a, A137558, A137558.P7502320317032024637.a]

end A137521

/-!
# A137522: Triangle read by rows: T(n, k) = n! * [t^n*x^k] (1-1/(1-14*t^4+t^8)) * exp(t*x).

The programs for A137522, there is no canonical definition to state claims against.
-/

/-! ## A137522.P11814332469219977493

`A321527(lcm(13, A267351(n)))`
-/

namespace A137522.P11814332469219977493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321527 (Int.lcm 13 (A267351 n))

end

end A137522.P11814332469219977493

/-! ## A137522.P10178880816172087395

`A215585(A300215(n+1))/A156920(n)`
-/

namespace A137522.P10178880816172087395
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A215585 (A300215 (n + 1)).toNat : ℚ) / (A156920 n : ℚ)

end

end A137522.P10178880816172087395

/-! ## A137522.P3223120169406461718

`A215585(A303456(n+1))/A156920(n)`
-/

namespace A137522.P3223120169406461718
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A215585 (A303456 (n + 1)).toNat : ℚ) / (A156920 n : ℚ)

end

end A137522.P3223120169406461718

/-!
# A137524: Triangular sequence from coefficients of the umbral calculus expansion of a Golden -Mean Bernoulli function(A001898): p(x,t)=t*phi^(x*t)/(phi^t - 1), where the golden ratio replaces "e".

The programs for A137524, there is no canonical definition to state claims against.
-/

/-! ## A137524.P10205727484254858214

`(comp[∑[n]]-n)*A048998(n)`
-/

namespace A137524.P10205727484254858214
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)) * A048998 n

end

end A137524.P10205727484254858214

/-! ## A137524.P894548051962664971

`(comp[∑[n]]-n)*A137777(n)/2`
-/

namespace A137524.P894548051962664971
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ) : ℚ) * ((A137777 n : ℚ) / 2)

end

end A137524.P894548051962664971

/-! ## A137524.P6392268107383303530

`A003057(n+2)/2*A137777(n)`
-/

namespace A137524.P6392268107383303530
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003057 (n + 2) : ℚ) / 2 * (A137777 n : ℚ)

end

end A137524.P6392268107383303530

/-! ## A137524.P14139866258025099182

`(comp[∑[n]]-n)*A048999(A061579(n))`
-/

namespace A137524.P14139866258025099182
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)) * A048999 (A061579 n).toNat

end

end A137524.P14139866258025099182

/-! ## A137524.P10881725345627571628

`(comp[∑[n]]-n)*A080779(n)*A140756(n+1)`
-/

namespace A137524.P10881725345627571628
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)) * (A080779 n * A140756 (n + 1))

end

end A137524.P10881725345627571628

/-! ## A137524.P782972046751219353

`A048998(n)*A058321(A003056(n))`
-/

namespace A137524.P782972046751219353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048998 n * A058321 (A003056 n).toNat

end

end A137524.P782972046751219353

/-! ## A137524.P17656469631313707194

`A048998(n)*A051597(A127739(n+1))`
-/

namespace A137524.P17656469631313707194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048998 n * A051597 (A127739 (n + 1)).toNat

end

end A137524.P17656469631313707194

/-! ## A137524.P6325052033157474192

`A048998(n)*A205130(A205128(n+1))`
-/

namespace A137524.P6325052033157474192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048998 n * A205130 (A205128 (n + 1)).toNat

end

end A137524.P6325052033157474192

/-! ## A137524.P1074271404949650743

`A048998(n)*A205146(A205144(n+1))`
-/

namespace A137524.P1074271404949650743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048998 n * A205146 (A205144 (n + 1)).toNat

end

end A137524.P1074271404949650743

/-! ## A137524.P9274157504526650573

`A048998(n)+∑[A010054(n)]*A048998(n)`
-/

namespace A137524.P9274157504526650573
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048998 n + (∑ j ∈ Finset.range (n + 1), f1 j) * A048998 n

end

end A137524.P9274157504526650573

/-!
# A137526: Triangle read by rows: T(n,k) = n! * [t^n*x^k] (1-t^2) * exp(t*x).

The programs for A137526, the canonical program `A137526.P6070767795907343383` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A137526 has offset 0).

The definition of A137526 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A137526.P9884674180374856090

`T(n-1,k-1)-(row(n)+col(n))*T(T(n-1,k+1), 1)` with `a(0)=1`
-/

namespace A137526.P9884674180374856090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n - (SequenceMachineLib.triRow n + SequenceMachineLib.triCol n : ℤ) * SequenceMachineLib.triAt a (SequenceMachineLib.triUpRight a n) 1

end

end A137526.P9884674180374856090

namespace A137526

/-- `T(n-1,k-1)-(row(n)+col(n))*T(T(n-1,k+1), 1)` -/
def P9884674180374856090.Spec : Prop :=
  ∀ n, P9884674180374856090.a n = A137526 n

end A137526

/-! ## A137526.P14400906496724216902

`T(n-1,k-1)-2*(col(n)+1)*T(T(n-1,k+1), 1)` with `a(0)=1`
-/

namespace A137526.P14400906496724216902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n - (2 * (SequenceMachineLib.triCol n + 1) : ℤ) * SequenceMachineLib.triAt a (SequenceMachineLib.triUpRight a n) 1

end

end A137526.P14400906496724216902

namespace A137526

/-- `T(n-1,k-1)-2*(col(n)+1)*T(T(n-1,k+1), 1)` -/
def P14400906496724216902.Spec : Prop :=
  ∀ n, P14400906496724216902.a n = A137526 n

end A137526

/-! ## A137526.P17223130584873437453

`T(n-1,k-1)+2*(1-row(n))*T(T(n-1,k+1), 1)` with `a(0)=1`
-/

namespace A137526.P17223130584873437453
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n + 2 * (1 - (SequenceMachineLib.triRow n : ℤ)) * SequenceMachineLib.triAt a (SequenceMachineLib.triUpRight a n) 1

end

end A137526.P17223130584873437453

namespace A137526

/-- `T(n-1,k-1)+2*(1-row(n))*T(T(n-1,k+1), 1)` -/
def P17223130584873437453.Spec : Prop :=
  ∀ n, P17223130584873437453.a n = A137526 n

end A137526

/-! ## A137526.P9328174067135888243

`T(n-1,k-1)-2*(row(n)-1)*T(T(n-1,k+1), 1)` with `a(0)=1`
-/

namespace A137526.P9328174067135888243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n - 2 * ((SequenceMachineLib.triRow n : ℤ) - 1) * SequenceMachineLib.triAt a (SequenceMachineLib.triUpRight a n) 1

end

end A137526.P9328174067135888243

namespace A137526

/-- `T(n-1,k-1)-2*(row(n)-1)*T(T(n-1,k+1), 1)` -/
def P9328174067135888243.Spec : Prop :=
  ∀ n, P9328174067135888243.a n = A137526 n

end A137526

/-! ## A137526.P6070767795907343383

`T(n-1,k-1)+(T(n-2,k)-(T(n-1,k+1)+row(n)+col(n)))*T(n-1,k+1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A137526

/-- `T(n-1,k-1)+(T(n-2,k)-(T(n-1,k+1)+row(n)+col(n)))*T(n-1,k+1)` -/
def P6070767795907343383.Spec : Prop :=
  ∀ n, P6070767795907343383.a n = A137526 n

theorem P6070767795907343383.correct : P6070767795907343383.Spec := by
  intro n
  simp only [A137526]

end A137526

/-! ## A137526.P9642346774268866343

`(2-gcd(2, comp[∑[4*n]]))*A110314(n)`
-/

namespace A137526.P9642346774268866343
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - (Nat.gcd 2 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n) : ℤ)) * A110314 n

end

end A137526.P9642346774268866343

namespace A137526

/-- `(2-gcd(2, comp[∑[4*n]]))*A110314(n)` -/
def P9642346774268866343.Spec : Prop :=
  ∀ n, P9642346774268866343.a n = A137526 n

end A137526

/-! ## A137526.P17195890080964336023

`A132440(n)+A110314(n)`
-/

namespace A137526.P17195890080964336023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132440 n + A110314 n

end

end A137526.P17195890080964336023

namespace A137526

/-- `A132440(n)+A110314(n)` -/
def P17195890080964336023.Spec : Prop :=
  ∀ n, P17195890080964336023.a n = A137526 n

end A137526

/-! ## A137526.P10484040632569214642

`A104974(n)*A110314(n)`
-/

namespace A137526.P10484040632569214642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104974 n * A110314 n

end

end A137526.P10484040632569214642

namespace A137526

/-- `A104974(n)*A110314(n)` -/
def P10484040632569214642.Spec : Prop :=
  ∀ n, P10484040632569214642.a n = A137526 n

end A137526

/-! ## A137526.P905258648906867014

`A104974(n)*A110330(n)`
-/

namespace A137526.P905258648906867014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104974 n * A110330 n

end

end A137526.P905258648906867014

namespace A137526

/-- `A104974(n)*A110330(n)` -/
def P905258648906867014.Spec : Prop :=
  ∀ n, P905258648906867014.a n = A137526 n

end A137526

/-! ## A137526.P6882652197579043070

`A106467(n)*A109187(n)`
-/

namespace A137526.P6882652197579043070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106467 n * A109187 n

end

end A137526.P6882652197579043070

namespace A137526

/-- `A106467(n)*A109187(n)` -/
def P6882652197579043070.Spec : Prop :=
  ∀ n, P6882652197579043070.a n = A137526 n

end A137526

/-! ## A137526.P15291379182052933730

`A106246(n)*A113680(n)`
-/

namespace A137526.P15291379182052933730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106246 n * A113680 n

end

end A137526.P15291379182052933730

namespace A137526

/-- `A106246(n)*A113680(n)` -/
def P15291379182052933730.Spec : Prop :=
  ∀ n, P15291379182052933730.a n = A137526 n

end A137526

/-! ## A137526.P6172730230385833150

`A110314(n)*A112413(n)`
-/

namespace A137526.P6172730230385833150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110314 n * A112413 n

end

end A137526.P6172730230385833150

namespace A137526

/-- `A110314(n)*A112413(n)` -/
def P6172730230385833150.Spec : Prop :=
  ∀ n, P6172730230385833150.a n = A137526 n

end A137526

/-! ## A137526.P13827272751799431821

`A110330(n)*A112413(n)`
-/

namespace A137526.P13827272751799431821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110330 n * A112413 n

end

end A137526.P13827272751799431821

namespace A137526

/-- `A110330(n)*A112413(n)` -/
def P13827272751799431821.Spec : Prop :=
  ∀ n, P13827272751799431821.a n = A137526 n

end A137526

/-! ## A137526.P4009341355547592835

`A055137(n)*A167684(n)`
-/

namespace A137526.P4009341355547592835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055137 n * A167684 n

end

end A137526.P4009341355547592835

namespace A137526

/-- `A055137(n)*A167684(n)` -/
def P4009341355547592835.Spec : Prop :=
  ∀ n, P4009341355547592835.a n = A137526 n

end A137526

/-! ## A137526.P17214369559496737344

`A106246(n)*A116949(n)`
-/

namespace A137526.P17214369559496737344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106246 n * A116949 n

end

end A137526.P17214369559496737344

namespace A137526

/-- `A106246(n)*A116949(n)` -/
def P17214369559496737344.Spec : Prop :=
  ∀ n, P17214369559496737344.a n = A137526 n

end A137526

/-! ## A137526.P6800438659434985274

`A106246(n)*A118407(n)`
-/

namespace A137526.P6800438659434985274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106246 n * A118407 n

end

end A137526.P6800438659434985274

namespace A137526

/-- `A106246(n)*A118407(n)` -/
def P6800438659434985274.Spec : Prop :=
  ∀ n, P6800438659434985274.a n = A137526 n

end A137526

/-! ## A137526.P3310526814618841735

`A110314(n)*A116598(n)`
-/

namespace A137526.P3310526814618841735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110314 n * A116598 n

end

end A137526.P3310526814618841735

namespace A137526

/-- `A110314(n)*A116598(n)` -/
def P3310526814618841735.Spec : Prop :=
  ∀ n, P3310526814618841735.a n = A137526 n

end A137526

/-! ## A137526.P1362118801400260846

`A110330(n)*A116598(n)`
-/

namespace A137526.P1362118801400260846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110330 n * A116598 n

end

end A137526.P1362118801400260846

namespace A137526

/-- `A110330(n)*A116598(n)` -/
def P1362118801400260846.Spec : Prop :=
  ∀ n, P1362118801400260846.a n = A137526 n

end A137526

/-! ## A137526.P8188828445217251408

`A110314(n)*A117274(n)`
-/

namespace A137526.P8188828445217251408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110314 n * A117274 n

end

end A137526.P8188828445217251408

namespace A137526

/-- `A110314(n)*A117274(n)` -/
def P8188828445217251408.Spec : Prop :=
  ∀ n, P8188828445217251408.a n = A137526 n

end A137526

/-! ## A137526.P3006135553175056901

`A110330(n)*A117274(n)`
-/

namespace A137526.P3006135553175056901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110330 n * A117274 n

end

end A137526.P3006135553175056901

namespace A137526

/-- `A110330(n)*A117274(n)` -/
def P3006135553175056901.Spec : Prop :=
  ∀ n, P3006135553175056901.a n = A137526 n

end A137526

/-!
# A137527: Lexicographically earliest subset of {0,1,...,13^2+13} that does not contain a nontrivial solution to 2a+b=2c+d (mod 13^2+13+1). Up to affine transformations, it is the unique such set with 11 elements.

The programs for A137527, there is no canonical definition to state claims against.
-/

/-! ## A137527.P1401993122487788432

`record[and(A051242(n+1), A268585(n+1))]`
-/

namespace A137527.P1401993122487788432
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A051242 (n + 1)) (A268585 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A137527.P1401993122487788432

/-! ## A137527.P18021984661174568596

`record[and(A155584(3*n+5), A305495(3*n+4))]`
-/

namespace A137527.P18021984661174568596
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A155584 (3 * n + 5)) (A305495 (3 * n + 4))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A137527.P18021984661174568596

/-! ## A137527.P7441251779235111737

`A331292(A356458(n))+A000695(n)`
-/

namespace A137527.P7441251779235111737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331292 (A356458 n).toNat + A000695 n

end

end A137527.P7441251779235111737

/-!
# A137529: a(n) = 8*a(n-4).

The programs for A137529, the canonical program `A137529.P4578933752264571110` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A137529 has offset 0).

The definition of A137529 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `8*a(n-4)` (program `A137529.P4578933752264571110`, by `A137529.P4578933752264571110.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A137529.P4578933752264571110

`8*a(n-4)` with `a(0)=1, a(1)=3, a(2)=4, a(3)=4`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A137529

/-- `8*a(n-4)` -/
def P4578933752264571110.Spec : Prop :=
  ∀ n, (P4578933752264571110.a n : ℤ) = A137529 n

theorem P4578933752264571110.correct : P4578933752264571110.Spec := by
  intro n
  simp only [A137529]

end A137529

/-! ## A137529.P9328298746586345518

`ogf((1+3x+4x^2+4x^3)/(1-8x^4))`
-/

namespace A137529.P9328298746586345518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3, 4, 4] [1, 0, 0, 0, -8] n

end

end A137529.P9328298746586345518

namespace A137529

/-- `ogf((1+3x+4x^2+4x^3)/(1-8x^4))` -/
def P9328298746586345518.Spec : Prop :=
  ∀ n, P9328298746586345518.a n = A137529 n

/-- Found by the tactic `generating_function`. -/
theorem P9328298746586345518.correct : P9328298746586345518.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A137529, Nat.add_sub_cancel, A137529.P9328298746586345518.a, A137529.P4578933752264571110.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A137529

/-! ## A137529.P13744100197051064350

`Δ[A047260(n+1)]*A016116(A047260(n+1))`
-/

namespace A137529.P13744100197051064350
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047260 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A016116 (A047260 (n + 1)).toNat

end

end A137529.P13744100197051064350

namespace A137529

/-- `Δ[A047260(n+1)]*A016116(A047260(n+1))` -/
def P13744100197051064350.Spec : Prop :=
  ∀ n, P13744100197051064350.a n = A137529 n

end A137529

/-! ## A137529.P14074446404919087176

`A074323(or(char[2*n], A001651(n+1)))`
-/

namespace A137529.P14074446404919087176
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074323 (Int.lor ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) (A001651 (n + 1))).toNat

end

end A137529.P14074446404919087176

namespace A137529

/-- `A074323(or(char[2*n], A001651(n+1)))` -/
def P14074446404919087176.Spec : Prop :=
  ∀ n, P14074446404919087176.a n = A137529 n

end A137529

/-! ## A137529.P14222049764269390042

`A164073(or(A001651(n+1), A059841(n)))`
-/

namespace A137529.P14222049764269390042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164073 (Int.lor (A001651 (n + 1)) (A059841 n)).toNat

end

end A137529.P14222049764269390042

namespace A137529

/-- `A164073(or(A001651(n+1), A059841(n)))` -/
def P14222049764269390042.Spec : Prop :=
  ∀ n, P14222049764269390042.a n = A137529 n

end A137529

/-!
# A137530: Primes of the form 5k^2 + 1.

The programs for A137530, there is no canonical definition to state claims against.
-/

/-! ## A137530.P6367008914948605383

`A158493(A111147(1+n)/2)`
-/

namespace A137530.P6367008914948605383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158493 (SequenceMachineLib.roundAway ((A111147 (1 + n) : ℚ) / 2)).toNat

end

end A137530.P6367008914948605383

/-! ## A137530.P16544611223772308711

`A212656(A111147(n+1))`
-/

namespace A137530.P16544611223772308711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212656 (A111147 (n + 1)).toNat

end

end A137530.P16544611223772308711

/-! ## A137530.P15503821351279838762

`∩[A142312(n+1), A158493(n)]`
-/

namespace A137530.P15503821351279838762
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142312 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158493 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A137530.P15503821351279838762

/-! ## A137530.P6024285718789854088

`∩[A142312(n+1), A212656(n)]`
-/

namespace A137530.P6024285718789854088
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142312 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212656 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A137530.P6024285718789854088

/-! ## A137530.P16666009187603857260

`∩[A088955(n+1), A158493(n)]`
-/

namespace A137530.P16666009187603857260
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088955 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158493 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A137530.P16666009187603857260

/-!
# A137531: a(n) = 3*a(n-1) - 2*a(n-2) + a(n-3).

The programs for A137531, the canonical program `A137531.P9638001557659427685` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A137531 has offset 0).

The definition of A137531 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3*a(n-1)-2*a(n-2)+a(n-3)` (program `A137531.P9638001557659427685`, by `A137531.P9638001557659427685.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A137531.P6954560111847765258

`ogf((1+x)/(1-3x+2x^2-x^3))`
-/

namespace A137531.P6954560111847765258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1] [1, -3, 2, -1] n

end

end A137531.P6954560111847765258

namespace A137531

/-- `ogf((1+x)/(1-3x+2x^2-x^3))` -/
def P6954560111847765258.Spec : Prop :=
  ∀ n, P6954560111847765258.a n = A137531 n

/-- Found by the tactic `generating_function`. -/
theorem P6954560111847765258.correct : P6954560111847765258.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A137531, Nat.add_sub_cancel, A137531.P6954560111847765258.a, A137531.P9638001557659427685.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A137531

/-! ## A137531.P9638001557659427685

`3*a(n-1)-2*a(n-2)+a(n-3)` with `a(0)=1, a(1)=4, a(2)=10`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A137531

/-- `3*a(n-1)-2*a(n-2)+a(n-3)` -/
def P9638001557659427685.Spec : Prop :=
  ∀ n, P9638001557659427685.a n = A137531 n

theorem P9638001557659427685.correct : P9638001557659427685.Spec := by
  intro n
  simp only [A137531]

end A137531

/-! ## A137531.P13565257645881063839

`A159347(2+n)`
-/

namespace A137531.P13565257645881063839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159347 (2 + n)

end

end A137531.P13565257645881063839

namespace A137531

/-- `A159347(2+n)` -/
def P13565257645881063839.Spec : Prop :=
  ∀ n, P13565257645881063839.a n = A137531 n

end A137531

/-! ## A137531.P3351529145438891414

`∑[∑[A135364(n)]]`
-/

namespace A137531.P3351529145438891414
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135364 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A137531.P3351529145438891414

namespace A137531

/-- `∑[∑[A135364(n)]]` -/
def P3351529145438891414.Spec : Prop :=
  ∀ n, P3351529145438891414.a n = A137531 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P3351529145438891414.correct : P3351529145438891414.Spec := by
  sequence_tactic Tactics.window7_closers_references [A137531] [A137531.P3351529145438891414.f2, A137531.P3351529145438891414.f1, A137531.P3351529145438891414.a, A137531.P9638001557659427685.a] [A135364, A135364.P15359680529372283036.a]

end A137531

/-! ## A137531.P8548411543251458111

`∑[A137584(n)]+1`
-/

namespace A137531.P8548411543251458111
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137584 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A137531.P8548411543251458111

namespace A137531

/-- `∑[A137584(n)]+1` -/
def P8548411543251458111.Spec : Prop :=
  ∀ n, P8548411543251458111.a n = A137531 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8548411543251458111.correct : P8548411543251458111.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A137531] [A137531.P8548411543251458111.f1, A137531.P8548411543251458111.a, A137531.P9638001557659427685.a] [A137584, A137584.P12189240112993728314.a]

end A137531

/-! ## A137531.P14617153319841040310

`∑[∑[∑[A159347(n)]]]`
-/

namespace A137531.P14617153319841040310
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159347 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A137531.P14617153319841040310

namespace A137531

/-- `∑[∑[∑[A159347(n)]]]` -/
def P14617153319841040310.Spec : Prop :=
  ∀ n, P14617153319841040310.a n = A137531 n

end A137531

/-! ## A137531.P17860527980000096803

`A007307(3*(n+1))`
-/

namespace A137531.P17860527980000096803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007307 (3 * (n + 1))

end

end A137531.P17860527980000096803

namespace A137531

/-- `A007307(3*(n+1))` -/
def P17860527980000096803.Spec : Prop :=
  ∀ n, P17860527980000096803.a n = A137531 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17860527980000096803.correct : P17860527980000096803.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A137531] [A137531.P17860527980000096803.a, A137531.P9638001557659427685.a] [A007307, A007307.P1862521173156794449.a]

end A137531

/-! ## A137531.P17545476573037270583

`A097550(n)+Δ[Δ[A034943(n)]]`
-/

namespace A137531.P17545476573037270583
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034943 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097550 n + (f1 (n + 1) - f1 n)

end

end A137531.P17545476573037270583

namespace A137531

/-- `A097550(n)+Δ[Δ[A034943(n)]]` -/
def P17545476573037270583.Spec : Prop :=
  ∀ n, P17545476573037270583.a n = A137531 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17545476573037270583.correct : P17545476573037270583.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A137531] [A137531.P17545476573037270583.f2, A137531.P17545476573037270583.f1, A137531.P17545476573037270583.a, A137531.P9638001557659427685.a] [A034943, A034943.P7979161656748620110.a, A097550, A097550.P6935689270028629698.a]

end A137531

/-! ## A137531.P13653489205448414433

`A181984(n+1)-A034943(n+1)`
-/

namespace A137531.P13653489205448414433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181984 (n + 1) - A034943 (n + 1)

end

end A137531.P13653489205448414433

namespace A137531

/-- `A181984(n+1)-A034943(n+1)` -/
def P13653489205448414433.Spec : Prop :=
  ∀ n, P13653489205448414433.a n = A137531 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13653489205448414433.correct : P13653489205448414433.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A137531] [A137531.P13653489205448414433.a, A137531.P9638001557659427685.a] [A034943, A034943.P7979161656748620110.a, A181984, A181984.P13479675070080437777.a]

end A137531

/-! ## A137531.P6147590236344640435

`A034943(n+3)-A034943(n+1)`
-/

namespace A137531.P6147590236344640435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034943 (n + 3) - A034943 (n + 1)

end

end A137531.P6147590236344640435

namespace A137531

/-- `A034943(n+3)-A034943(n+1)` -/
def P6147590236344640435.Spec : Prop :=
  ∀ n, P6147590236344640435.a n = A137531 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6147590236344640435.correct : P6147590236344640435.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A137531] [A137531.P6147590236344640435.a, A137531.P9638001557659427685.a] [A034943, A034943.P7979161656748620110.a]

end A137531

/-! ## A137531.P4800843949648345514

`A181984(n+1)-A181984(A289207(n+1))`
-/

namespace A137531.P4800843949648345514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181984 (n + 1) - A181984 (A289207 (n + 1)).toNat

end

end A137531.P4800843949648345514

namespace A137531

/-- `A181984(n+1)-A181984(A289207(n+1))` -/
def P4800843949648345514.Spec : Prop :=
  ∀ n, P4800843949648345514.a n = A137531 n

end A137531

/-! ## A137531.P548319607222572212

`A095263(n+1)+A095263(n+1)-A052921(n)`
-/

namespace A137531.P548319607222572212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095263 (n + 1) + (A095263 (n + 1) - A052921 n)

end

end A137531.P548319607222572212

namespace A137531

/-- `A095263(n+1)+A095263(n+1)-A052921(n)` -/
def P548319607222572212.Spec : Prop :=
  ∀ n, P548319607222572212.a n = A137531 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P548319607222572212.correct : P548319607222572212.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A137531] [A137531.P548319607222572212.a, A137531.P9638001557659427685.a] [A052921, A052921.P10942325696102487285.a, A095263, A095263.P8832766277265287307.a]

end A137531

/-! ## A137531.P5095327692635371154

`Δ[A135364(n+1)]`
-/

namespace A137531.P5095327692635371154
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135364 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A137531.P5095327692635371154

namespace A137531

/-- `Δ[A135364(n+1)]` -/
def P5095327692635371154.Spec : Prop :=
  ∀ n, P5095327692635371154.a n = A137531 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5095327692635371154.correct : P5095327692635371154.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A137531] [A137531.P5095327692635371154.f1, A137531.P5095327692635371154.a, A137531.P9638001557659427685.a] [A135364, A135364.P15359680529372283036.a]

end A137531

/-! ## A137531.P17014075441787564107

`A136305(n)-A159328(n)`
-/

namespace A137531.P17014075441787564107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136305 n - A159328 n

end

end A137531.P17014075441787564107

namespace A137531

/-- `A136305(n)-A159328(n)` -/
def P17014075441787564107.Spec : Prop :=
  ∀ n, P17014075441787564107.a n = A137531 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17014075441787564107.correct : P17014075441787564107.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A137531] [A137531.P17014075441787564107.a, A137531.P9638001557659427685.a] [A136305, A136305.P1688726428976492828.a, A159328, A159328.P6853743607200588841.a, A034943, A034943.P7979161656748620110.a]

end A137531

/-! ## A137531.P623197725128778994

`Δ[A097550(n)]-A034943(n)`
-/

namespace A137531.P623197725128778994
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097550 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A034943 n

end

end A137531.P623197725128778994

namespace A137531

/-- `Δ[A097550(n)]-A034943(n)` -/
def P623197725128778994.Spec : Prop :=
  ∀ n, P623197725128778994.a n = A137531 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P623197725128778994.correct : P623197725128778994.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A137531] [A137531.P623197725128778994.f1, A137531.P623197725128778994.a, A137531.P9638001557659427685.a] [A034943, A034943.P7979161656748620110.a, A097550, A097550.P6935689270028629698.a]

end A137531

/-! ## A137531.P12622963814906762961

`A136302(n+1)-A181984(n)`
-/

namespace A137531.P12622963814906762961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136302 (n + 1) - A181984 n

end

end A137531.P12622963814906762961

namespace A137531

/-- `A136302(n+1)-A181984(n)` -/
def P12622963814906762961.Spec : Prop :=
  ∀ n, P12622963814906762961.a n = A137531 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12622963814906762961.correct : P12622963814906762961.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A137531] [A137531.P12622963814906762961.a, A137531.P9638001557659427685.a] [A136302, A136302.P9008239984659550942.a, A181984, A181984.P13479675070080437777.a, A034943, A034943.P7979161656748620110.a, A141038, A141038.P8561844892133511011.a]

end A137531

/-! ## A137531.P8637154705465288573

`A136305(n)-2*A181984(n)`
-/

namespace A137531.P8637154705465288573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136305 n - 2 * A181984 n

end

end A137531.P8637154705465288573

namespace A137531

/-- `A136305(n)-2*A181984(n)` -/
def P8637154705465288573.Spec : Prop :=
  ∀ n, P8637154705465288573.a n = A137531 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8637154705465288573.correct : P8637154705465288573.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A137531] [A137531.P8637154705465288573.a, A137531.P9638001557659427685.a] [A136305, A136305.P1688726428976492828.a, A181984, A181984.P13479675070080437777.a, A034943, A034943.P7979161656748620110.a]

end A137531

/-! ## A137531.P5033248681501371437

`Δ[A007307(Δ[A002378(n)]+n)]`
-/

namespace A137531.P5033248681501371437
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002378 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007307 (f2 (n + 1) - f2 n + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A137531.P5033248681501371437

namespace A137531

/-- `Δ[A007307(Δ[A002378(n)]+n)]` -/
def P5033248681501371437.Spec : Prop :=
  ∀ n, P5033248681501371437.a n = A137531 n

end A137531

/-! ## A137531.P13346097660664780297

`Δ[A007307(Δ[A014206(n)]+n)]`
-/

namespace A137531.P13346097660664780297
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014206 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007307 (f2 (n + 1) - f2 n + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A137531.P13346097660664780297

namespace A137531

/-- `Δ[A007307(Δ[A014206(n)]+n)]` -/
def P13346097660664780297.Spec : Prop :=
  ∀ n, P13346097660664780297.a n = A137531 n

end A137531

/-! ## A137531.P1320322975274160009

`Δ[A181984(n)+A034943(n+1)]`
-/

namespace A137531.P1320322975274160009
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181984 n + A034943 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A137531.P1320322975274160009

namespace A137531

/-- `Δ[A181984(n)+A034943(n+1)]` -/
def P1320322975274160009.Spec : Prop :=
  ∀ n, P1320322975274160009.a n = A137531 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1320322975274160009.correct : P1320322975274160009.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A137531] [A137531.P1320322975274160009.f1, A137531.P1320322975274160009.a, A137531.P9638001557659427685.a] [A034943, A034943.P7979161656748620110.a, A181984, A181984.P13479675070080437777.a]

end A137531

/-!
# A137534: Number of permutations in S_n avoiding 352{bar 4}1 (i.e., every occurrence of 3521 is contained in an occurrence of a 35241).

The programs for A137534, there is no canonical definition to state claims against.
-/

/-! ## A137534.P7869229529131076743

`A085898(A117106(n))`
-/

namespace A137534.P7869229529131076743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085898 (A117106 n).toNat

end

end A137534.P7869229529131076743

/-! ## A137534.P7108830488504539413

`A023443(A145515(n)+A117106(n))`
-/

namespace A137534.P7108830488504539413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A145515 n + A117106 n).toNat

end

end A137534.P7108830488504539413

/-! ## A137534.P13147709922256885957

`A117106(n)+A093488(A190661(n))`
-/

namespace A137534.P13147709922256885957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117106 n + A093488 (A190661 n).toNat

end

end A137534.P13147709922256885957

/-! ## A137534.P15575094626518223058

`A117106(n)+A010051(A116316(n+1))`
-/

namespace A137534.P15575094626518223058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117106 n + A010051 (A116316 (n + 1)).toNat

end

end A137534.P15575094626518223058

/-!
# A137535: Number of permutations in S_n avoiding 1{bar 4}235 (i.e., every occurrence of 1235 is contained in an occurrence of a 14235).

The programs for A137535, there is no canonical definition to state claims against.
-/

/-! ## A137535.P8342150097136204120

`A004277(A137536(n))-A137541(n)`
-/

namespace A137535.P8342150097136204120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A137536 n).toNat - A137541 n

end

end A137535.P8342150097136204120

/-!
# A137536: Number of permutations in S_n avoiding {bar 4}2153 (i.e., every occurrence of 2153 is contained in an occurrence of a 42153).

The programs for A137536, there is no canonical definition to state claims against.
-/

/-! ## A137536.P12870334857805074615

`A226862(A230231(n))+A137538(n)`
-/

namespace A137536.P12870334857805074615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226862 (A230231 n).toNat + A137538 n

end

end A137536.P12870334857805074615

/-! ## A137536.P15780372502194846795

`A004277(A137537(n))-A137538(n)`
-/

namespace A137536.P15780372502194846795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A137537 n).toNat - A137538 n

end

end A137536.P15780372502194846795

/-! ## A137536.P9465070036674004986

`A137539(n)-A137579(A011782(n))`
-/

namespace A137536.P9465070036674004986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137539 n - A137579 (A011782 n).toNat

end

end A137536.P9465070036674004986

/-! ## A137536.P11011508242139280885

`A137537(n)-A185238(A000642(n+1))`
-/

namespace A137536.P11011508242139280885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137537 n - A185238 (A000642 (n + 1)).toNat

end

end A137536.P11011508242139280885

/-!
# A137537: Number of permutations in S_n avoiding 5134{bar 2} (i.e., every occurrence of 5134 is contained in an occurrence of a 51342).

The programs for A137537, there is no canonical definition to state claims against.
-/

/-! ## A137537.P3880645921156041432

`A137536(n)+A103675(A000142(n))`
-/

namespace A137537.P3880645921156041432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137536 n + A103675 (A000142 n).toNat

end

end A137537.P3880645921156041432

/-! ## A137537.P5278116744347716201

`A262028(A026595(n))+A137536(n)`
-/

namespace A137537.P5278116744347716201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262028 (A026595 n).toNat + A137536 n

end

end A137537.P5278116744347716201

/-! ## A137537.P10137104289820876093

`A252463(A137538(n)+A137536(n))`
-/

namespace A137537.P10137104289820876093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252463 (A137538 n + A137536 n).toNat

end

end A137537.P10137104289820876093

/-! ## A137537.P13570674189547962246

`A359100(A137536(n))+A308927(n)`
-/

namespace A137537.P13570674189547962246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359100 (A137536 n).toNat + A308927 n

end

end A137537.P13570674189547962246

/-!
# A137538: Number of permutations in S_n avoiding 25{bar 1}34 (i.e., every occurrence of 2534 is contained in an occurrence of a 25134).

The programs for A137538, there is no canonical definition to state claims against.
-/

/-! ## A137538.P4764907017756708847

`A252463(A137539(n)+A137537(n))`
-/

namespace A137538.P4764907017756708847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252463 (A137539 n + A137537 n).toNat

end

end A137538.P4764907017756708847

/-! ## A137538.P11775422971797694505

`A269249(A137534(n))+A137536(n)`
-/

namespace A137538.P11775422971797694505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269249 (A137534 n).toNat + A137536 n

end

end A137538.P11775422971797694505

/-! ## A137538.P18422025010926736886

`A289439(A137539(n)+A137537(n))`
-/

namespace A137538.P18422025010926736886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289439 (A137539 n + A137537 n).toNat

end

end A137538.P18422025010926736886

/-! ## A137538.P7355510503437499157

`A137539(n)-A085982(A005388(n))`
-/

namespace A137538.P7355510503437499157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137539 n - A085982 (A005388 n).toNat

end

end A137538.P7355510503437499157

/-!
# A137539: Number of permutations in S_n avoiding 1{bar 5}324 (i.e., every occurrence of 1324 is contained in an occurrence of a 15324).

The programs for A137539, there is no canonical definition to state claims against.
-/

/-! ## A137539.P7095163081629036693

`A137537(n)+A093569(A137542(n))`
-/

namespace A137539.P7095163081629036693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137537 n + A093569 (A137542 n).toNat

end

end A137539.P7095163081629036693

/-! ## A137539.P6529727707902049705

`A137537(n)+A093569(A137545(n))`
-/

namespace A137539.P6529727707902049705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137537 n + A093569 (A137545 n).toNat

end

end A137539.P6529727707902049705

/-! ## A137539.P1801780503443158487

`A137538(n)+A101605(A137538(n))`
-/

namespace A137539.P1801780503443158487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137538 n + A101605 (A137538 n).toNat

end

end A137539.P1801780503443158487

/-! ## A137539.P17441053256275629221

`A249817(A137538(n))+A011719(n)`
-/

namespace A137539.P17441053256275629221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249817 (A137538 n).toNat + A011719 n

end

end A137539.P17441053256275629221

/-!
# A137540: Number of permutations in S_n avoiding {bar 4}1253 (i.e., every occurrence of 1253 is contained in an occurrence of a 41253).

The programs for A137540, there is no canonical definition to state claims against.
-/

/-! ## A137540.P8136063963123398529

`A028310(A137541(n)-A002882(n))`
-/

namespace A137540.P8136063963123398529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (A137541 n - A002882 n).toNat

end

end A137540.P8136063963123398529

/-! ## A137540.P890717601848268052

`A137541(n)-A184963(A034348(n+1))`
-/

namespace A137540.P890717601848268052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137541 n - A184963 (A034348 (n + 1)).toNat

end

end A137540.P890717601848268052

/-! ## A137540.P18309177719593223795

`A137541(n)-A373372(A240841(3*(n+1)))`
-/

namespace A137540.P18309177719593223795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137541 n - A373372 (A240841 (3 * (n + 1))).toNat

end

end A137540.P18309177719593223795

/-! ## A137540.P2065262989074222195

`A137541(n)-A117943(A362641(3*n+5))`
-/

namespace A137540.P2065262989074222195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137541 n - A117943 (A362641 (3 * n + 5)).toNat

end

end A137540.P2065262989074222195

/-!
# A137541: Number of permutations in S_n avoiding 1{bar 5}234 (i.e., every occurrence of 1234 is contained in an occurrence of a 15234).

The programs for A137541, there is no canonical definition to state claims against.
-/

/-! ## A137541.P15079309756536535018

`A240467(A001764(n))+A137540(n)`
-/

namespace A137541.P15079309756536535018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240467 (A001764 n).toNat + A137540 n

end

end A137541.P15079309756536535018

/-! ## A137541.P15146755315141797552

`A137540(n)+A084904(A242587(n))`
-/

namespace A137541.P15146755315141797552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137540 n + A084904 (A242587 n).toNat

end

end A137541.P15146755315141797552

/-! ## A137541.P4421820986983071567

`or(A137540(n), A238130(A002534(n)))`
-/

namespace A137541.P4421820986983071567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A137540 n) (A238130 (A002534 n).toNat)

end

end A137541.P4421820986983071567

/-! ## A137541.P15963618579081472520

`A137540(n)+A084904(∑[A049774(n)])`
-/

namespace A137541.P15963618579081472520
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049774 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137540 n + A084904 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A137541.P15963618579081472520

/-!
# A137542: Number of permutations in S_n avoiding {bar 1}3425 (i.e., every occurrence of 3425 is contained in an occurrence of a 13425).

The programs for A137542, there is no canonical definition to state claims against.
-/

/-! ## A137542.P9158031147198580160

`A004277(A137543(n))-A137546(n)`
-/

namespace A137542.P9158031147198580160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A137543 n).toNat - A137546 n

end

end A137542.P9158031147198580160

/-! ## A137542.P3615744180307282590

`A137541(n^((n+1)/∏{p}[n+1, gcd(n+1, #²)]))`
-/

namespace A137542.P3615744180307282590
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137541 (SequenceMachineLib.roundAway ((n : ℝ) ^ ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), Nat.gcd (n + 1) (p ^ 2) : ℕ) : ℚ) : ℝ))).toNat

end

end A137542.P3615744180307282590

/-! ## A137542.P9718909967188295114

`A137540(n-A092726(n))`
-/

namespace A137542.P9718909967188295114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137540 ((n : ℤ) - A092726 n).toNat

end

end A137542.P9718909967188295114

/-!
# A137543: Number of permutations in S_n avoiding {bar 1}3245 (i.e., every occurrence of 3245 is contained in an occurrence of a 13245).

The programs for A137543, there is no canonical definition to state claims against.
-/

/-! ## A137543.P2387634527456462827

`A137544(n)-A184955(2*n+1)`
-/

namespace A137543.P2387634527456462827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137544 n - A184955 (2 * n + 1)

end

end A137543.P2387634527456462827

/-! ## A137543.P3342633533511874721

`A032742(A137546(n)+A137542(n))`
-/

namespace A137543.P3342633533511874721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032742 (A137546 n + A137542 n).toNat

end

end A137543.P3342633533511874721

/-! ## A137543.P11052365428466468466

`A252463(A137546(n)+A137542(n))`
-/

namespace A137543.P11052365428466468466
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252463 (A137546 n + A137542 n).toNat

end

end A137543.P11052365428466468466

/-! ## A137543.P4568792200098531062

`A137544(n)-A137579(A324166(n))`
-/

namespace A137543.P4568792200098531062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137544 n - A137579 (A324166 n).toNat

end

end A137543.P4568792200098531062

/-!
# A137544: Number of permutations in S_n avoiding {bar 5}1342 (i.e., every occurrence of 1342 is contained in an occurrence of a 51342).

The programs for A137544, there is no canonical definition to state claims against.
-/

/-! ## A137544.P17675588863020136538

`A184955(2*n+1)+A137543(n)`
-/

namespace A137544.P17675588863020136538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184955 (2 * n + 1) + A137543 n

end

end A137544.P17675588863020136538

/-! ## A137544.P7387635420106184104

`A137546(n)-A235358(A007869(n+1))`
-/

namespace A137544.P7387635420106184104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137546 n - A235358 (A007869 (n + 1)).toNat

end

end A137544.P7387635420106184104

/-!
# A137545: Number of permutations in S_n avoiding {bar 5}2143 (i.e., every occurrence of 2143 is contained in an occurrence of a 52143).

The programs for A137545, there is no canonical definition to state claims against.
-/

/-! ## A137545.P17345774993858914023

`A137547(n)-A184955(2*n+1)`
-/

namespace A137545.P17345774993858914023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137547 n - A184955 (2 * n + 1)

end

end A137545.P17345774993858914023

/-! ## A137545.P3414100008856978026

`A137546(n)-A185284(A004148(n))`
-/

namespace A137545.P3414100008856978026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137546 n - A185284 (A004148 n).toNat

end

end A137545.P3414100008856978026

/-! ## A137545.P3436069298513528627

`A137546(n)-A068932(A165655(n))`
-/

namespace A137545.P3436069298513528627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137546 n - A068932 (A165655 n).toNat

end

end A137545.P3436069298513528627

/-!
# A137546: Number of permutations in S_n avoiding 5234{bar 1} (i.e., every occurrence of 5234 is contained in an occurrence of a 52341).

The programs for A137546, there is no canonical definition to state claims against.
-/

/-! ## A137546.P11816895245332153894

`A137545(n)+A085982(A005388(n))`
-/

namespace A137546.P11816895245332153894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137545 n + A085982 (A005388 n).toNat

end

end A137546.P11816895245332153894

/-! ## A137546.P13020938625019294898

`A137545(n)+A011719(A230231(n))`
-/

namespace A137546.P13020938625019294898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137545 n + A011719 (A230231 n).toNat

end

end A137546.P13020938625019294898

/-! ## A137546.P4766259599023779620

`A363225(A165655(n))+A137545(n)`
-/

namespace A137546.P4766259599023779620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363225 (A165655 n).toNat + A137545 n

end

end A137546.P4766259599023779620

/-! ## A137546.P404166806269138643

`A226464(A302995(n))+A137545(n)`
-/

namespace A137546.P404166806269138643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226464 (A302995 n).toNat + A137545 n

end

end A137546.P404166806269138643

/-!
# A137547: Number of permutations in S_n avoiding {bar 5}1243 (i.e., every occurrence of 1243 is contained in an occurrence of a 51243).

The programs for A137547, there is no canonical definition to state claims against.
-/

/-! ## A137547.P15515349052731178459

`A184955(2*n+1)+A137545(n)`
-/

namespace A137547.P15515349052731178459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184955 (2 * n + 1) + A137545 n

end

end A137547.P15515349052731178459

/-! ## A137547.P11872111145742616386

`A004526(A137548(n)+A137546(n))`
-/

namespace A137547.P11872111145742616386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A137548 n + A137546 n).toNat

end

end A137547.P11872111145742616386

/-! ## A137547.P8125600480529022701

`A137545(n)+A006822(A329430(n))`
-/

namespace A137547.P8125600480529022701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137545 n + A006822 (A329430 n).toNat

end

end A137547.P8125600480529022701

/-! ## A137547.P5808446257301742860

`A252463(A137548(n)+A137546(n))`
-/

namespace A137547.P5808446257301742860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252463 (A137548 n + A137546 n).toNat

end

end A137547.P5808446257301742860

/-!
# A137548: Number of permutations in S_n avoiding {bar 5}1234 (i.e., every occurrence of 1234 is contained in an occurrence of a 51234).

The programs for A137548, there is no canonical definition to state claims against.
-/

/-! ## A137548.P4006771965786448199

`A235358(A137543(n))+A137545(n)`
-/

namespace A137548.P4006771965786448199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235358 (A137543 n).toNat + A137545 n

end

end A137548.P4006771965786448199

/-! ## A137548.P4379936759282319381

`A004277(A137547(n))-A137546(n)`
-/

namespace A137548.P4379936759282319381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A137547 n).toNat - A137546 n

end

end A137548.P4379936759282319381

/-! ## A137548.P2706466075532983387

`A137579(A274552(n+1))+A137547(n)`
-/

namespace A137548.P2706466075532983387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137579 (A274552 (n + 1)).toNat + A137547 n

end

end A137548.P2706466075532983387

/-! ## A137548.P4401517757129617174

`A028310(A137545(n))+A000579(A000579(n))`
-/

namespace A137548.P4401517757129617174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (A137545 n).toNat + A000579 (A000579 n).toNat

end

end A137548.P4401517757129617174

/-!
# A137549: Number of permutations in S_n avoiding 5{bar 1}{bar 2}43 (i.e., every occurrence of 543 is contained in an occurrence of a 51243).

The programs for A137549, there is no canonical definition to state claims against.
-/

/-! ## A137549.P3878175921881758850

`A202060(n)+A185284(A119911(n+1))`
-/

namespace A137549.P3878175921881758850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202060 n + A185284 (A119911 (n + 1)).toNat

end

end A137549.P3878175921881758850

/-! ## A137549.P15175038330142128819

`A202060(n)+A185284(A007494(3*n))`
-/

namespace A137549.P15175038330142128819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202060 n + A185284 (A007494 (3 * n)).toNat

end

end A137549.P15175038330142128819

/-! ## A137549.P13926924909725532725

`or(∏{p}[A249562(n)², #], A202060(n))`
-/

namespace A137549.P13926924909725532725
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249562 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor ((∏ p ∈ Nat.primeFactors (f1 n).natAbs, p : ℕ) : ℤ) (A202060 n)

end

end A137549.P13926924909725532725

/-! ## A137549.P14573080177283014248

`or(A006789(n), A083914(C(3*n, n)/(2*n+1)))`
-/

namespace A137549.P14573080177283014248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A006789 n) (A083914 (SequenceMachineLib.roundAway ((Nat.choose (3 * n) n : ℚ) / (2 * n + 1 : ℚ))).toNat)

end

end A137549.P14573080177283014248

/-!
# A137550: Number of permutations in S_n avoiding 31{bar 5}{bar 4}2 (i.e., every occurrence of 312 is contained in an occurrence of a 31542).

The programs for A137550, there is no canonical definition to state claims against.
-/

/-! ## A137550.P119140318832569878

`A249562(n)+A185213(A007090(n))`
-/

namespace A137550.P119140318832569878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249562 n + A185213 (A007090 n).toNat

end

end A137550.P119140318832569878

/-! ## A137550.P5502364484827265464

`A137551(n)-A382135(A382122(n))`
-/

namespace A137550.P5502364484827265464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137551 n - A382135 (A382122 n).toNat

end

end A137550.P5502364484827265464

/-! ## A137550.P15303106491380072302

`A137551(n)-A341936(A337413(n+1))`
-/

namespace A137550.P15303106491380072302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137551 n - A341936 (A337413 (n + 1)).toNat

end

end A137550.P15303106491380072302

/-!
# A137551: Number of permutations in S_n avoiding {bar 2}413{bar 5} (i.e., every occurrence of 413 is contained in an occurrence of a 24135).

The programs for A137551, there is no canonical definition to state claims against.
-/

/-! ## A137551.P151769886205960497

`A225545(A363555(n))`
-/

namespace A137551.P151769886205960497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225545 (A363555 n).toNat

end

end A137551.P151769886205960497

/-! ## A137551.P18050664647608378202

`A173453(A240444(n+1))+A173437(n+1)`
-/

namespace A137551.P18050664647608378202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173453 (A240444 (n + 1)).toNat + A173437 (n + 1)

end

end A137551.P18050664647608378202

/-! ## A137551.P13956153672708103775

`A172471(∏[abs(1-2*n)])`
-/

namespace A137551.P13956153672708103775
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - (2 * n : ℤ)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172471 (∏ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A137551.P13956153672708103775

/-!
# A137552: Number of permutations in S_n avoiding {bar 1}5{bar 2}43 (i.e., every occurrence of 543 is contained in an occurrence of 15243).

The programs for A137552, there is no canonical definition to state claims against.
-/

/-! ## A137552.P8791107829007046851

`A023193(A149466(n))`
-/

namespace A137552.P8791107829007046851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023193 (A149466 n).toNat

end

end A137552.P8791107829007046851

/-! ## A137552.P3280401321810254703

`A055086(A191811(n))`
-/

namespace A137552.P3280401321810254703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055086 (A191811 n).toNat

end

end A137552.P3280401321810254703

/-! ## A137552.P4005953861553616977

`A130446(A137550(n))`
-/

namespace A137552.P4005953861553616977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130446 (A137550 n).toNat

end

end A137552.P4005953861553616977

/-!
# A137553: Number of permutations in S_n avoiding {bar 5}{bar 4}231 (i.e., every occurrence of 231 is contained in an occurrence of a 54231).

The programs for A137553, there is no canonical definition to state claims against.
-/

/-! ## A137553.P11365782543305465445

`row(row(A004466(A000522(n))))`
-/

namespace A137553.P11365782543305465445
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (SequenceMachineLib.triRow (A004466 (A000522 n).toNat).toNat)

end

end A137553.P11365782543305465445

/-! ## A137553.P1533929779573354867

`∑[A030530(A391299(n)-A119281(n))]`
-/

namespace A137553.P1533929779573354867
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030530 (A391299 n - A119281 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A137553.P1533929779573354867

/-! ## A137553.P6325258696522234063

`A249624(A020126(n))+A000108(n+1)`
-/

namespace A137553.P6325258696522234063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249624 (A020126 n).toNat + A000108 (n + 1)

end

end A137553.P6325258696522234063

/-!
# A137554: Number of permutations in S_n avoiding {bar 5}{bar 4}132 (i.e., every occurrence of 132 is contained in an occurrence of a 54132).

The programs for A137554, there is no canonical definition to state claims against.
-/

/-! ## A137554.P4378265831615513412

`A193832(A000698(n))`
-/

namespace A137554.P4378265831615513412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193832 (A000698 n).toNat

end

end A137554.P4378265831615513412

/-! ## A137554.P7340886689396150538

`A051889(A149973(n))`
-/

namespace A137554.P7340886689396150538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051889 (A149973 n).toNat

end

end A137554.P7340886689396150538

/-! ## A137554.P5625778825351735644

`A148334(A073788(n))`
-/

namespace A137554.P5625778825351735644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A148334 (A073788 n).toNat

end

end A137554.P5625778825351735644

/-!
# A137555: Number of permutations in S_n avoiding {bar 4}{bar 5}123 (i.e., every occurrence of 123 is contained in an occurrence of a 45123).

The programs for A137555, there is no canonical definition to state claims against.
-/

/-! ## A137555.P17740898166778880843

`A137579(A274552(n+1))+A137554(n)`
-/

namespace A137555.P17740898166778880843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137579 (A274552 (n + 1)).toNat + A137554 n

end

end A137555.P17740898166778880843

/-!
# A137556: Number of permutations in S_n avoiding {bar 1}432{bar 5} (i.e., every occurrence of 432 is contained in an occurrence of a 14325).

The programs for A137556, there is no canonical definition to state claims against.
-/

/-! ## A137556.P5796757406473592767

`A152467(A230620(n))+A000108(n)`
-/

namespace A137556.P5796757406473592767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152467 (A230620 n).toNat + A000108 n

end

end A137556.P5796757406473592767

/-! ## A137556.P11844976815884436095

`A023193(A151488(n))`
-/

namespace A137556.P11844976815884436095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023193 (A151488 n).toNat

end

end A137556.P11844976815884436095

/-! ## A137556.P9407094874804106081

`A051889(A149974(n))`
-/

namespace A137556.P9407094874804106081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051889 (A149974 n).toNat

end

end A137556.P9407094874804106081

/-!
# A137557: Number of permutations in S_n avoiding 345{bar 2}{bar 1} (i.e., every occurrence of 345 is contained in an occurrence of a 34521).

The programs for A137557, there is no canonical definition to state claims against.
-/

/-! ## A137557.P16574606819489659137

`A120836(A005217(n))`
-/

namespace A137557.P16574606819489659137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120836 (A005217 n).toNat

end

end A137557.P16574606819489659137

/-! ## A137557.P15088081362207071392

`A106432(A149445(n))`
-/

namespace A137557.P15088081362207071392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106432 (A149445 n).toNat

end

end A137557.P15088081362207071392

/-! ## A137557.P10389417510455021443

`A108141(A219231(n))`
-/

namespace A137557.P10389417510455021443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108141 (A219231 n).toNat

end

end A137557.P10389417510455021443

/-!
# A137558: A137521(n)/5.

The programs for A137558, the canonical program `A137558.P7502320317032024637` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A137558 has offset 1).

The definition of A137558 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A137558.P15771038239932581240

`A137521(n+1)/5`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A137558.P15771038239932581240
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A137521 (n + 1) : ℚ) / 5

end

end A137558.P15771038239932581240

namespace A137558

/-- `A137521(n+1)/5` -/
def P15771038239932581240.Spec : Prop :=
  ∀ n, P15771038239932581240.a n = (A137558 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P15771038239932581240.correct : P15771038239932581240.Spec := by
  intro n
  simp only [A137558, Nat.add_sub_cancel, A137558.P15771038239932581240.a, A137558.P7502320317032024637.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A137521, A137521.P15071082635701805979.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A137558

/-! ## A137558.P7502320317032024637

`20*A000040(n+1)+9`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A137558

/-- `20*A000040(n+1)+9` -/
def P7502320317032024637.Spec : Prop :=
  ∀ n, P7502320317032024637.a n = A137558 (n + 1)

theorem P7502320317032024637.correct : P7502320317032024637.Spec := by
  intro n
  simp only [A137558, Nat.add_sub_cancel]

end A137558

/-! ## A137558.P9202686854312419460

`5*(4*p?[round(8*n/7)]+2)-1`
-/

namespace A137558.P9202686854312419460
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (8 * ((n : ℚ) / 7))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * (4 * f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + 2) - 1

end

end A137558.P9202686854312419460

namespace A137558

/-- `5*(4*p?[round(8*n/7)]+2)-1` -/
def P9202686854312419460.Spec : Prop :=
  ∀ n, P9202686854312419460.a n = A137558 (n + 1)

end A137558

/-! ## A137558.P4948949105130682791

`xor(3, 10*(2*p?[abs(xor(n, -2))]+1))`
-/

namespace A137558.P4948949105130682791
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.xor (n : ℤ) (-2)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 3 (10 * (2 * f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + 1))

end

end A137558.P4948949105130682791

namespace A137558

/-- `xor(3, 10*(2*p?[abs(xor(n, -2))]+1))` -/
def P4948949105130682791.Spec : Prop :=
  ∀ n, P4948949105130682791.a n = A137558 (n + 1)

end A137558

/-! ## A137558.P11858604452256433517

`record[20*A162753(n)]+9`
-/

namespace A137558.P11858604452256433517
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  20 * A162753 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + 9

end

end A137558.P11858604452256433517

namespace A137558

/-- `record[20*A162753(n)]+9` -/
def P11858604452256433517.Spec : Prop :=
  ∀ n, P11858604452256433517.a n = A137558 (n + 1)

end A137558

/-! ## A137558.P6319132061328919684

`A017377(A100484(n+1))`
-/

namespace A137558.P6319132061328919684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017377 (A100484 (n + 1)).toNat

end

end A137558.P6319132061328919684

namespace A137558

/-- `A017377(A100484(n+1))` -/
def P6319132061328919684.Spec : Prop :=
  ∀ n, P6319132061328919684.a n = A137558 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6319132061328919684.correct : P6319132061328919684.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A137558] [A137558.P6319132061328919684.a, A137558.P7502320317032024637.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A017377, A017377.P8985772118360569930.a, A100484, A100484.P9678625670825099636.a]

end A137558

/-! ## A137558.P12200016376515812075

`A166525(A001749(n+1))`
-/

namespace A137558.P12200016376515812075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166525 (A001749 (n + 1)).toNat

end

end A137558.P12200016376515812075

namespace A137558

/-- `A166525(A001749(n+1))` -/
def P12200016376515812075.Spec : Prop :=
  ∀ n, P12200016376515812075.a n = A137558 (n + 1)

end A137558

/-!
# A137560: Let f(z) = z^2 + c, then row k lists the expansion of the n-fold composition f(f(...f(0)...)) in rising powers of c.

The programs for A137560, there is no canonical definition to state claims against.
-/

/-! ## A137560.P4906138679881221542

`A327201(xor(2, A327277(n+1)))`
-/

namespace A137560.P4906138679881221542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327201 (Int.xor 2 (A327277 (n + 1))).toNat

end

end A137560.P4906138679881221542

/-! ## A137560.P15563812825510653072

`A327127(xor(7, A327277(n+1)))`
-/

namespace A137560.P15563812825510653072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327127 (Int.xor 7 (A327277 (n + 1))).toNat

end

end A137560.P15563812825510653072

/-! ## A137560.P6451752195627053893

`A330714(A003277(A138882(n+1)²))`
-/

namespace A137560.P6451752195627053893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330714 (A003277 (A138882 (n + 1) ^ 2).toNat).toNat

end

end A137560.P6451752195627053893

/-! ## A137560.P14944093925029283495

`A136868(A138882(n+1))`
-/

namespace A137560.P14944093925029283495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136868 (A138882 (n + 1)).toNat

end

end A137560.P14944093925029283495

/-! ## A137560.P16579892048331861742

`A214015(comp[A000005(7^n+n)])`
-/

namespace A137560.P16579892048331861742
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (7 ^ n + n)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214015 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A137560.P16579892048331861742

/-!
# A137561: A triangular sequence of coefficients of the fixed point Chebyshev polynomials: p(x,n)=T(x,n)-x:A053120[x,n]-x.

The programs for A137561, there is no canonical definition to state claims against.
-/

/-! ## A137561.P12753336906739149538

`A053120(n)-char[∑[n]+1]`
-/

namespace A137561.P12753336906739149538
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053120 n - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A137561.P12753336906739149538

/-! ## A137561.P10437395019015292799

`A039991(A061579(n))-char[∑[n]+1]`
-/

namespace A137561.P10437395019015292799
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039991 (A061579 n).toNat - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A137561.P10437395019015292799

/-! ## A137561.P13980992165182474134

`floor(A139569(n+1)/2)-char[A000124(n)]`
-/

namespace A137561.P13980992165182474134
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000124 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A139569 (n + 1) : ℚ) / 2⌋ - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A137561.P13980992165182474134

/-! ## A137561.P633772897640680491

`A137423(n)-A007318(n)-char[∑[n]+1]`
-/

namespace A137561.P633772897640680491
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137423 n - A007318 n - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A137561.P633772897640680491

/-! ## A137561.P12970348689599755013

`floor(A139569(n+1)/2)-char[A152947(n+1)]`
-/

namespace A137561.P12970348689599755013
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152947 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A139569 (n + 1) : ℚ) / 2⌋ - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A137561.P12970348689599755013

/-! ## A137561.P4236200684072954444

`A039991(A114327(n)+n)-char[A000124(n)]`
-/

namespace A137561.P4236200684072954444
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000124 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039991 (A114327 n + (n : ℤ)).toNat - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A137561.P4236200684072954444

/-! ## A137561.P15274662383217388338

`A039991(A038722(n+1)-1)-char[A000124(n)]`
-/

namespace A137561.P15274662383217388338
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000124 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039991 (A038722 (n + 1) - 1).toNat - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A137561.P15274662383217388338

/-! ## A137561.P7142386736311454368

`A039991(A002024(n+1)²-(n+1))-char[A000124(n)]`
-/

namespace A137561.P7142386736311454368
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000124 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039991 (A002024 (n + 1) ^ 2 - (n + 1 : ℤ)).toNat - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A137561.P7142386736311454368

/-!
# A137563: Fibonacci numbers with three distinct prime divisors.

The programs for A137563, there is no canonical definition to state claims against.
-/

/-! ## A137563.P11970608039784067367

`A000045(A114841(n+1))`
-/

namespace A137563.P11970608039784067367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (A114841 (n + 1)).toNat

end

end A137563.P11970608039784067367

/-! ## A137563.P4336542654682727369

`A212804(A114841(n+1)+1)`
-/

namespace A137563.P4336542654682727369
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 (A114841 (n + 1) + 1).toNat

end

end A137563.P4336542654682727369

/-! ## A137563.P3516137046868025528

`A020695(A114841(n+1)-3)`
-/

namespace A137563.P3516137046868025528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020695 (A114841 (n + 1) - 3).toNat

end

end A137563.P3516137046868025528

/-! ## A137563.P14811303918551431424

`A053602(2*A114841(n+1))`
-/

namespace A137563.P14811303918551431424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053602 (2 * A114841 (n + 1)).toNat

end

end A137563.P14811303918551431424

/-!
# A137564: a(n) is the number formed by removing from n all duplicate digits except the leftmost copy of each.

The programs for A137564, there is no canonical definition to state claims against.
-/

/-! ## A137564.P3810972129938055814

`A337864(A087019(n))`
-/

namespace A137564.P3810972129938055814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337864 (A087019 n).toNat

end

end A137564.P3810972129938055814

/-! ## A137564.P9248521766257909944

`A118759(A337864(n))`
-/

namespace A137564.P9248521766257909944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118759 (A337864 n).toNat

end

end A137564.P9248521766257909944

/-! ## A137564.P2917266598488220428

`A337864(n)%A004009(n²)`
-/

namespace A137564.P2917266598488220428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A337864 n) (A004009 (n ^ 2))

end

end A137564.P2917266598488220428

/-! ## A137564.P4371121220878551148

`A337864(n)+A000007(A045918(n))`
-/

namespace A137564.P4371121220878551148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337864 n + A000007 (A045918 n).toNat

end

end A137564.P4371121220878551148

/-! ## A137564.P10655132707231683702

`A337864(n)+A321537(A051022(n))`
-/

namespace A137564.P10655132707231683702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337864 n + A321537 (A051022 n).toNat

end

end A137564.P10655132707231683702

/-! ## A137564.P1353038652957875762

`A000196(A337864(n)*A337864(n))`
-/

namespace A137564.P1353038652957875762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (A337864 n * A337864 n).toNat

end

end A137564.P1353038652957875762

/-! ## A137564.P13607641026963983239

`lcm(A040001(A000384(n)), A337864(n))`
-/

namespace A137564.P13607641026963983239
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A040001 (A000384 n).toNat) (A337864 n)

end

end A137564.P13607641026963983239

/-!
# A137565: Hankel transform of quadruple factorial numbers A001813.

The programs for A137565, there is no canonical definition to state claims against.
-/

/-! ## A137565.P6931055165370126241

`8^C(n+1, 2)*A000178(n)*A057863(n)`
-/

namespace A137565.P6931055165370126241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (8 ^ Nat.choose (n + 1) 2 : ℤ) * A000178 n * A057863 n

end

end A137565.P6931055165370126241

/-! ## A137565.P3975418805468592410

`∏[4^n*(2*n)!]`
-/

namespace A137565.P3975418805468592410
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 ^ n * Nat.factorial (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A137565.P3975418805468592410

/-! ## A137565.P10836805539100191242

`∏[record[-(n*a(n-2))]]` with `a(0)=1, a(1)=0`
-/

namespace A137565.P10836805539100191242
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n f2 =>
  -((n : ℤ) * f2 (n - 2))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A137565.P10836805539100191242

/-! ## A137565.P4950741193520048502

`∏[A067624(n)]`
-/

namespace A137565.P4950741193520048502
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067624 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A137565.P4950741193520048502

/-! ## A137565.P9200176531672439069

`∏[∏[A067239(n)]]`
-/

namespace A137565.P9200176531672439069
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067239 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A137565.P9200176531672439069

/-!
# A137566: Expansion of f(-x, -x^5) / f(-x^6)^2 in powers of x where f(, ) is Ramanujan's general theta function.

The programs for A137566, there is no canonical definition to state claims against.
-/

/-! ## A137566.P17384831462235349756

`(-1)^(n+1)*A279479(4*n+1)`
-/

namespace A137566.P17384831462235349756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ (n + 1) * A279479 (4 * n + 1)

end

end A137566.P17384831462235349756

/-! ## A137566.P1047362062436747933

`-(A033999(n)*A279479(4*n+1))`
-/

namespace A137566.P1047362062436747933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(A033999 n * A279479 (4 * n + 1))

end

end A137566.P1047362062436747933

/-! ## A137566.P3234693902198133698

`abs(A279479(4*n+1))*A062157(n+1)`
-/

namespace A137566.P3234693902198133698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A279479 (4 * n + 1)| * A062157 (n + 1)

end

end A137566.P3234693902198133698

/-! ## A137566.P7260990710883139559

`-(A010892(A008585(n))*A279479(4*n+1))`
-/

namespace A137566.P7260990710883139559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(A010892 (A008585 n).toNat * A279479 (4 * n + 1))

end

end A137566.P7260990710883139559

/-!
# A137567: Number of chromatically nonunique simple graphs on n nodes.

The programs for A137567, there is no canonical definition to state claims against.
-/

/-! ## A137567.P17391099475792111616

`A000088(n+1)-A137568(n+1)`
-/

namespace A137567.P17391099475792111616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000088 (n + 1) - A137568 (n + 1)

end

end A137567.P17391099475792111616

/-! ## A137567.P14746147372832251956

`Δ[A006897(n)]-A137568(n+1)`
-/

namespace A137567.P14746147372832251956
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006897 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A137568 (n + 1)

end

end A137567.P14746147372832251956

/-! ## A137567.P12097387826347515399

`record[A327805(n)]-A137568(n+1)`
-/

namespace A137567.P12097387826347515399
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327805 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A137568 (n + 1)

end

end A137567.P12097387826347515399

/-!
# A137568: Number of chromatically unique simple graphs on n nodes.

The programs for A137568, there is no canonical definition to state claims against.
-/

/-! ## A137568.P18107556514879149758

`A000088(n+1)-A137567(n+1)`
-/

namespace A137568.P18107556514879149758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000088 (n + 1) - A137567 (n + 1)

end

end A137568.P18107556514879149758

/-! ## A137568.P1835019352208053672

`Δ[A006897(n)]-A137567(n+1)`
-/

namespace A137568.P1835019352208053672
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006897 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A137567 (n + 1)

end

end A137568.P1835019352208053672

/-! ## A137568.P2493792587561645032

`record[A327805(n)]-A137567(n+1)`
-/

namespace A137568.P2493792587561645032
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327805 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A137567 (n + 1)

end

end A137568.P2493792587561645032

/-!
# A137569: Expansion of f(-x) / f(-x^3) in powers of x where f() is a Ramanujan theta function.

The programs for A137569, there is no canonical definition to state claims against.
-/

/-! ## A137569.P4428830444217678174

`xor(A094363(n+1), A137579(A045674(n)))`
-/

namespace A137569.P4428830444217678174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A094363 (n + 1)) (A137579 (A045674 n).toNat)

end

end A137569.P4428830444217678174

/-! ## A137569.P6827483477196381117

`A094363(n+1)-A185063(A043319(n+1))`
-/

namespace A137569.P6827483477196381117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094363 (n + 1) - A185063 (A043319 (n + 1)).toNat

end

end A137569.P6827483477196381117

/-! ## A137569.P6318434733203077788

`A094363(n+1)-A137579(A185037(2*n))`
-/

namespace A137569.P6318434733203077788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094363 (n + 1) - A137579 (A185037 (2 * n)).toNat

end

end A137569.P6318434733203077788

/-!
# A137570: Square array, read by antidiagonals, where row n+1 equals the partial sums of the previous row after removing the terms in positions {n, n+1} from row n for n>=0, with row 0 equal to all 1's.

The programs for A137570, there is no canonical definition to state claims against.
-/

/-! ## A137570.P1149740360796356866

`A211449(A347811(n))+A007318(n)`
-/

namespace A137570.P1149740360796356866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211449 (A347811 n).toNat + A007318 n

end

end A137570.P1149740360796356866

/-! ## A137570.P232379297166023090

`A304038(A263159(n))+A077028(n)`
-/

namespace A137570.P232379297166023090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304038 (A263159 n).toNat + A077028 n

end

end A137570.P232379297166023090

/-! ## A137570.P7270684382655963457

`A304038(A263159(n))+A196416(n)`
-/

namespace A137570.P7270684382655963457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304038 (A263159 n).toNat + A196416 n

end

end A137570.P7270684382655963457

/-! ## A137570.P194407101584069663

`A275892(or(A008459(n), A028572(n)))`
-/

namespace A137570.P194407101584069663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275892 (Int.lor (A008459 n) (A028572 n)).toNat

end

end A137570.P194407101584069663

/-! ## A137570.P13349337837201414710

`A125749(A110112(n))`
-/

namespace A137570.P13349337837201414710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125749 (A110112 n).toNat

end

end A137570.P13349337837201414710

/-!
# A137571: Main diagonal of square array A137570.

The programs for A137571, there is no canonical definition to state claims against.
-/

/-! ## A137571.P4606776163700434030

`A137570(∑[4*n])`
-/

namespace A137571.P4606776163700434030
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137570 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A137571.P4606776163700434030

/-! ## A137571.P7298821347224874858

`record[A137570((ceil(n/2)+1)*n)]`
-/

namespace A137571.P7298821347224874858
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137570 ((⌈(n : ℚ) / 2⌉ + 1) * (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A137571.P7298821347224874858

/-!
# A137572: The first upper diagonal of square array A137570; equals the convolution of the main diagonal A137571 with A002293.

The programs for A137572, there is no canonical definition to state claims against.
-/

/-! ## A137572.P17735568732360480891

`A137570(2*(n+1)²)`
-/

namespace A137572.P17735568732360480891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137570 (2 * (n + 1) ^ 2)

end

end A137572.P17735568732360480891

/-! ## A137572.P12189890862354820302

`record[A137570(∑[A014682(n)])]`
-/

namespace A137572.P12189890862354820302
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137570 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A137572.P12189890862354820302

/-!
# A137573: The first lower diagonal in square array A137570; equals the convolution of the main diagonal A137571 with the Catalan numbers (A000108) and with the square of A002293.

The programs for A137573, there is no canonical definition to state claims against.
-/

/-! ## A137573.P877974385266109702

`A137570(2*(n+1)²-1)`
-/

namespace A137573.P877974385266109702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137570 (2 * (n + 1) ^ 2 - 1)

end

end A137573.P877974385266109702

/-! ## A137573.P1864591515281286109

`record[A137570(A342354(n))]`
-/

namespace A137573.P1864591515281286109
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137570 (A342354 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A137573.P1864591515281286109

/-!
# A137574: Fibonacci numbers and their distinct prime divisors having the same number of decimal digits.

The programs for A137574, there is no canonical definition to state claims against.
-/

/-! ## A137574.P2161771746773741302

`∩[A020695(n), A095410(n+1)]`
-/

namespace A137574.P2161771746773741302
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020695 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095410 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A137574.P2161771746773741302

/-! ## A137574.P15294879776167350622

`∩[A073958(n+1), A095410(n+1)]`
-/

namespace A137574.P15294879776167350622
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073958 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095410 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A137574.P15294879776167350622

/-! ## A137574.P1156215958207592375

`∩[A074317(n+1), A095410(n+1)]`
-/

namespace A137574.P1156215958207592375
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074317 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095410 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A137574.P1156215958207592375

/-! ## A137574.P1888271521780087450

`record[A335791(A020695(n))]`
-/

namespace A137574.P1888271521780087450
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335791 (A020695 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A137574.P1888271521780087450

/-! ## A137574.P17024748708620958270

`A246104(A287025(n+1))`
-/

namespace A137574.P17024748708620958270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246104 (A287025 (n + 1)).toNat

end

end A137574.P17024748708620958270

/-!
# A137575: Successive structures central number of Seaborg's periodic table of the elements (extended to 32 columns) for odd rows.

The programs for A137575, there is no canonical definition to state claims against.
-/

/-! ## A137575.P16084124740205866987

`2*∑[char[∑[2*n²]]]²-floor(acot(n))`
-/

namespace A137575.P16084124740205866987
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 * (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℤ) - ⌊SequenceMachineLib.acot (n : ℝ)⌋

end

end A137575.P16084124740205866987

/-! ## A137575.P8985354996074735780

`ceil(2*∑[char[∑[2*n²]]]²-acot(n))`
-/

namespace A137575.P8985354996074735780
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((2 * (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℝ) - SequenceMachineLib.acot (n : ℝ)⌉

end

end A137575.P8985354996074735780

/-! ## A137575.P16443352637897719403

`2*∑[char[∑[2*n²]]]²/ceil(acot(n))`
-/

namespace A137575.P16443352637897719403
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 * (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℚ) / (⌈SequenceMachineLib.acot (n : ℝ)⌉ : ℚ)

end

end A137575.P16443352637897719403

/-! ## A137575.P11088958012306529244

`gcd(2*∑[char[∑[2*n²]]]², floor(acot(n)))`
-/

namespace A137575.P11088958012306529244
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((2 * (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℤ) ⌊SequenceMachineLib.acot (n : ℝ)⌋

end

end A137575.P11088958012306529244

/-! ## A137575.P6105283259690815414

`(2*∑[char[∑[2*n²]]]²)^ceil(n/98)`
-/

namespace A137575.P6105283259690815414
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 * (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℚ) ^ (⌈(n : ℚ) / 98⌉ : ℤ)

end

end A137575.P6105283259690815414

/-! ## A137575.P3806270709800273657

`C(2*∑[char[∑[2*n²]]]², ceil(sin(n)²))`
-/

namespace A137575.P3806270709800273657
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 * (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2) ⌈Real.sin (n : ℝ) ^ 2⌉.toNat

end

end A137575.P3806270709800273657

/-! ## A137575.P7369273794056759392

`2*∑[char[∑[2*n²]]]²-C(2, n+2)`
-/

namespace A137575.P7369273794056759392
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 * (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℤ) - (Nat.choose 2 (n + 2) : ℤ)

end

end A137575.P7369273794056759392

/-! ## A137575.P17532424598348432468

`gcd(floor(acot(n)), A138102(n+1))`
-/

namespace A137575.P17532424598348432468
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ⌊SequenceMachineLib.acot (n : ℝ)⌋ (A138102 (n + 1))

end

end A137575.P17532424598348432468

/-! ## A137575.P17620231830982991251

`A137904(n)-A137937(n)`
-/

namespace A137575.P17620231830982991251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137904 n - A137937 n

end

end A137575.P17620231830982991251

/-! ## A137575.P5131884094664768899

`A138102(n+1)-A000007(n)`
-/

namespace A137575.P5131884094664768899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138102 (n + 1) - A000007 n

end

end A137575.P5131884094664768899

/-!
# A137576: a(n) = A002326(n) * A006694(n) + 1.

The programs for A137576, there is no canonical definition to state claims against.
-/

/-! ## A137576.P13417738279524266796

`A002326(n)*A006694(n)+1`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A137576.P13417738279524266796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002326 n * A006694 n + 1

end

end A137576.P13417738279524266796

/-! ## A137576.P10722431796380806758

`A002326(n)*(A081844(n)-1)+1`
-/

namespace A137576.P10722431796380806758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002326 n * (A081844 n - 1) + 1

end

end A137576.P10722431796380806758

/-! ## A137576.P7786120452305357297

`(A327551(n+1)-2)*A002326(n)+1`
-/

namespace A137576.P7786120452305357297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A327551 (n + 1) - 2) * A002326 n + 1

end

end A137576.P7786120452305357297

/-! ## A137576.P10164259961569236173

`A006694(n)*A007733(2*n+1)+1`
-/

namespace A137576.P10164259961569236173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006694 n * A007733 (2 * n + 1) + 1

end

end A137576.P10164259961569236173

/-! ## A137576.P11814066666938642399

`(A081844(n)-1)*A007733(2*n+1)%A016777(n+1)+1`
-/

namespace A137576.P11814066666938642399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A081844 n - 1) * Int.tmod (A007733 (2 * n + 1)) (A016777 (n + 1)) + 1

end

end A137576.P11814066666938642399

/-! ## A137576.P17358084381595662994

`(A081844(n)-1)*A004525(2*A007733(2*n+1))+1`
-/

namespace A137576.P17358084381595662994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A081844 n - 1) * A004525 (2 * A007733 (2 * n + 1)).toNat + 1

end

end A137576.P17358084381595662994

/-! ## A137576.P9732672827757369035

`A004442(A002326(n)*A006694(n))`
-/

namespace A137576.P9732672827757369035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004442 (A002326 n * A006694 n).toNat

end

end A137576.P9732672827757369035

/-! ## A137576.P14990598067282639987

`A079097(A002326(n)*A006694(n))`
-/

namespace A137576.P14990598067282639987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079097 (A002326 n * A006694 n).toNat

end

end A137576.P14990598067282639987

/-! ## A137576.P11509889512603002525

`A109613(A002326(n)*A006694(n))`
-/

namespace A137576.P11509889512603002525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109613 (A002326 n * A006694 n).toNat

end

end A137576.P11509889512603002525

/-! ## A137576.P10839701388739107882

`(A081844(n)-1)*log2(A352217(n+1))+1`
-/

namespace A137576.P10839701388739107882
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A081844 n - 1 : ℝ) * Real.logb 2 (A352217 (n + 1) : ℝ) + 1

end

end A137576.P10839701388739107882

/-!
# A137578: Smallest of the least frequent digits in decimal representation of n!.

The programs for A137578, there is no canonical definition to state claims against.
-/

/-! ## A137578.P8572822176426948882

`A392010(n)%A373557(A160761(2*n+3))`
-/

namespace A137578.P8572822176426948882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A392010 n) (A373557 (A160761 (2 * n + 3)).toNat)

end

end A137578.P8572822176426948882

/-! ## A137578.P6886798824858048539

`A392010(n)%A278447(n+1)`
-/

namespace A137578.P6886798824858048539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A392010 n) (A278447 (n + 1))

end

end A137578.P6886798824858048539

/-!
# A137579: Frequency of occurrence of the least frequent digits of decimal representation of n!.

The programs for A137579, there is no canonical definition to state claims against.
-/

/-! ## A137579.P11342279999607688899

`and(A006983(A115319(n+1)), A288699(n))`
-/

namespace A137579.P11342279999607688899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A006983 (A115319 (n + 1)).toNat) (A288699 n)

end

end A137579.P11342279999607688899

/-! ## A137579.P17693385451260516871

`A023443(A027965(n+2))%A027957(floor(n/10))`
-/

namespace A137579.P17693385451260516871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A023443 (A027965 (n + 2)).toNat) (A027957 ⌊(n : ℚ) / 10⌋.toNat)

end

end A137579.P17693385451260516871

/-! ## A137579.P12068185610973977566

`(5*n)%A061342(A133500(n+1))`
-/

namespace A137579.P12068185610973977566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (5 * n : ℤ) (A061342 (A133500 (n + 1)).toNat)

end

end A137579.P12068185610973977566

/-! ## A137579.P13071535184117220010

`A036487(n)%A000119(A224850(n+1))`
-/

namespace A137579.P13071535184117220010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A036487 n) (A000119 (A224850 (n + 1)).toNat)

end

end A137579.P13071535184117220010

/-! ## A137579.P8083254386223603737

`A185316(n)%A185317(A026801(n+1))`
-/

namespace A137579.P8083254386223603737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A185316 n) (A185317 (A026801 (n + 1)).toNat)

end

end A137579.P8083254386223603737

/-!
# A137581: Number of inner zeros in decimal representation of n!.

The programs for A137581, there is no canonical definition to state claims against.
-/

/-! ## A137581.P7308289909796079412

`A027869(n)-A027868(n)`
-/

namespace A137581.P7308289909796079412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027869 n - A027868 n

end

end A137581.P7308289909796079412

/-! ## A137581.P3999035003327759846

`A027869(n)-A191610(n+1)+n`
-/

namespace A137581.P3999035003327759846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027869 n - A191610 (n + 1) + (n : ℤ)

end

end A137581.P3999035003327759846

/-! ## A137581.P3402384663077254179

`A027869(n)-(n+1-A173525(n+1))/4`
-/

namespace A137581.P3402384663077254179
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A027869 n : ℚ) - ((n + 1 : ℤ) - A173525 (n + 1) : ℚ) / 4

end

end A137581.P3402384663077254179

/-! ## A137581.P11089345887011005009

`A112765(n+1)+A027869(n)-∑[A112765(n+1)]`
-/

namespace A137581.P11089345887011005009
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112765 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112765 (n + 1) + (A027869 n - ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A137581.P11089345887011005009

/-! ## A137581.P15817784530814122167

`A008906(n)-A356758(n)`
-/

namespace A137581.P15817784530814122167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008906 n - A356758 n

end

end A137581.P15817784530814122167

/-! ## A137581.P158483745884839362

`A008906(n)+A027869(n)-A034886(n)`
-/

namespace A137581.P158483745884839362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008906 n + (A027869 n - A034886 n)

end

end A137581.P158483745884839362

/-! ## A137581.P1419671982242519199

`A027869(n)-∑[A112765(A008574(n))]`
-/

namespace A137581.P1419671982242519199
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112765 (A008574 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027869 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A137581.P1419671982242519199

/-! ## A137581.P15478242461046725048

`(A137577(n)+A027869(n))%(A137577(n)+A027868(n))`
-/

namespace A137581.P15478242461046725048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A137577 n + A027869 n) (A137577 n + A027868 n)

end

end A137581.P15478242461046725048

/-!
# A137582: Numbers having no inner zeros in decimal representation of their factorial.

The programs for A137582, there is no canonical definition to state claims against.
-/

/-! ## A137582.P9424018341929445481

`lt[0, ∏{digits}[3-n!, #]]`
-/

namespace A137582.P9424018341929445481
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - (Nat.factorial n : ℤ)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f3 n).natAbs).map fun (x : ℕ) => x).prod

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A137582.P9424018341929445481

/-! ## A137582.P8761992177918810822

`eq[0, A137581(n)]`
-/

namespace A137582.P8761992177918810822
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137581 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A137582.P8761992177918810822

/-! ## A137582.P4074997462689914322

`lt[A027869(n), a(n-1)+val(n, 5)]` with `a(0)=1`
-/

namespace A137582.P4074997462689914322
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027869 n

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  f2 (n - 1) + SequenceMachineLib.valuation n 5

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A137582.P4074997462689914322

/-! ## A137582.P14747060287092725963

`lt[A137581(A028310(n)), 1]`
-/

namespace A137582.P14747060287092725963
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137581 (A028310 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A137582.P14747060287092725963

/-! ## A137582.P2660678781012607525

`eq[A027868(n), A027869(n)]`
-/

namespace A137582.P2660678781012607525
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027868 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027869 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A137582.P2660678781012607525

/-!
# A137584: a(n) = 3*a(n-1) - 2*a(n-2) + a(n-3), n > 3.

The programs for A137584, the canonical program `A137584.P12189240112993728314` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A137584 has offset 0).

The definition of A137584 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3*a(n-1)-2*a(n-2)+a(n-3)` (program `A137584.P12189240112993728314`, by `A137584.P12189240112993728314.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A137584.P5020919888494437934

`ogf((3x-3x^2+x^3)/(1-3x+2x^2-x^3))`
-/

namespace A137584.P5020919888494437934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 3, -3, 1] [1, -3, 2, -1] n

end

end A137584.P5020919888494437934

namespace A137584

/-- `ogf((3x-3x^2+x^3)/(1-3x+2x^2-x^3))` -/
def P5020919888494437934.Spec : Prop :=
  ∀ n, P5020919888494437934.a n = A137584 n

/-- Found by the tactic `generating_function`. -/
theorem P5020919888494437934.correct : P5020919888494437934.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A137584, Nat.add_sub_cancel, A137584.P5020919888494437934.a, A137584.P12189240112993728314.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A137584

/-! ## A137584.P12189240112993728314

`3*a(n-1)-2*a(n-2)+a(n-3)` with `a(0)=0, a(1)=3, a(2)=6, a(3)=13`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A137584

/-- `3*a(n-1)-2*a(n-2)+a(n-3)` -/
def P12189240112993728314.Spec : Prop :=
  ∀ n, P12189240112993728314.a n = A137584 n

theorem P12189240112993728314.correct : P12189240112993728314.Spec := by
  intro n
  simp only [A137584]

end A137584

/-! ## A137584.P7717985548181160714

`Δ[A159347(n+1)]`
-/

namespace A137584.P7717985548181160714
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159347 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A137584.P7717985548181160714

namespace A137584

/-- `Δ[A159347(n+1)]` -/
def P7717985548181160714.Spec : Prop :=
  ∀ n, P7717985548181160714.a n = A137584 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7717985548181160714.correct : P7717985548181160714.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A137584] [A137584.P7717985548181160714.f1, A137584.P7717985548181160714.a, A137584.P12189240112993728314.a] [A159347, A159347.P5324079294090841476.a]

end A137584

/-! ## A137584.P15603479383844757922

`Δ[A007307(A008486(n))]`
-/

namespace A137584.P15603479383844757922
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007307 (A008486 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A137584.P15603479383844757922

namespace A137584

/-- `Δ[A007307(A008486(n))]` -/
def P15603479383844757922.Spec : Prop :=
  ∀ n, P15603479383844757922.a n = A137584 n

end A137584

/-! ## A137584.P6498251442462820845

`record[Δ[A159347(A002264(n))]]`
-/

namespace A137584.P6498251442462820845
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159347 (A002264 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A137584.P6498251442462820845

namespace A137584

/-- `record[Δ[A159347(A002264(n))]]` -/
def P6498251442462820845.Spec : Prop :=
  ∀ n, P6498251442462820845.a n = A137584 n

end A137584

/-! ## A137584.P6314424843808672259

`∑[A135364(n)]-A000007(n)`
-/

namespace A137584.P6314424843808672259
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135364 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A000007 n

end

end A137584.P6314424843808672259

namespace A137584

/-- `∑[A135364(n)]-A000007(n)` -/
def P6314424843808672259.Spec : Prop :=
  ∀ n, P6314424843808672259.a n = A137584 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6314424843808672259.correct : P6314424843808672259.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A137584] [A137584.P6314424843808672259.f1, A137584.P6314424843808672259.a, A137584.P12189240112993728314.a] [A000007, A000007.P6599383543502402472.a, A135364, A135364.P15359680529372283036.a]

end A137584

/-! ## A137584.P409541919210051892

`A007307(A103517(n)-1+n)`
-/

namespace A137584.P409541919210051892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007307 (A103517 n - 1 + (n : ℤ)).toNat

end

end A137584.P409541919210051892

namespace A137584

/-- `A007307(A103517(n)-1+n)` -/
def P409541919210051892.Spec : Prop :=
  ∀ n, P409541919210051892.a n = A137584 n

end A137584

/-! ## A137584.P4609722435968205550

`A137531(n)-A159347(n+1)`
-/

namespace A137584.P4609722435968205550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137531 n - A159347 (n + 1)

end

end A137584.P4609722435968205550

namespace A137584

/-- `A137531(n)-A159347(n+1)` -/
def P4609722435968205550.Spec : Prop :=
  ∀ n, P4609722435968205550.a n = A137584 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4609722435968205550.correct : P4609722435968205550.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A137584] [A137584.P4609722435968205550.a, A137584.P12189240112993728314.a] [A137531, A137531.P9638001557659427685.a, A159347, A159347.P5324079294090841476.a]

end A137584

/-! ## A137584.P7515914366872520097

`Δ[A007307(A004273(n)+1+n)]`
-/

namespace A137584.P7515914366872520097
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007307 (A004273 n + 1 + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A137584.P7515914366872520097

namespace A137584

/-- `Δ[A007307(A004273(n)+1+n)]` -/
def P7515914366872520097.Spec : Prop :=
  ∀ n, P7515914366872520097.a n = A137584 n

end A137584

/-! ## A137584.P3623314621984925341

`∑[A135364(n)]%A137229(n+1)`
-/

namespace A137584.P3623314621984925341
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135364 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ j ∈ Finset.range (n + 1), f1 j) (A137229 (n + 1))

end

end A137584.P3623314621984925341

namespace A137584

/-- `∑[A135364(n)]%A137229(n+1)` -/
def P3623314621984925341.Spec : Prop :=
  ∀ n, P3623314621984925341.a n = A137584 n

end A137584

/-! ## A137584.P16674952593697623156

`A159347(n+2)-A159347(n+1)`
-/

namespace A137584.P16674952593697623156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159347 (n + 2) - A159347 (n + 1)

end

end A137584.P16674952593697623156

namespace A137584

/-- `A159347(n+2)-A159347(n+1)` -/
def P16674952593697623156.Spec : Prop :=
  ∀ n, P16674952593697623156.a n = A137584 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16674952593697623156.correct : P16674952593697623156.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A137584] [A137584.P16674952593697623156.a, A137584.P12189240112993728314.a] [A159347, A159347.P5324079294090841476.a]

end A137584

/-! ## A137584.P16929333675630428752

`A137531(n)-A137531(A289207(n+1))`
-/

namespace A137584.P16929333675630428752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137531 n - A137531 (A289207 (n + 1)).toNat

end

end A137584.P16929333675630428752

namespace A137584

/-- `A137531(n)-A137531(A289207(n+1))` -/
def P16929333675630428752.Spec : Prop :=
  ∀ n, P16929333675630428752.a n = A137584 n

end A137584

/-! ## A137584.P11190648439993012548

`A135364(n)+A137531(n)-A135364(n+1)`
-/

namespace A137584.P11190648439993012548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135364 n + (A137531 n - A135364 (n + 1))

end

end A137584.P11190648439993012548

namespace A137584

/-- `A135364(n)+A137531(n)-A135364(n+1)` -/
def P11190648439993012548.Spec : Prop :=
  ∀ n, P11190648439993012548.a n = A137584 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11190648439993012548.correct : P11190648439993012548.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A137584] [A137584.P11190648439993012548.a, A137584.P12189240112993728314.a] [A135364, A135364.P15359680529372283036.a, A137531, A137531.P9638001557659427685.a]

end A137584

/-! ## A137584.P7549570536576122670

`Δ[Δ[A135364(n)]]`
-/

namespace A137584.P7549570536576122670
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135364 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A137584.P7549570536576122670

namespace A137584

/-- `Δ[Δ[A135364(n)]]` -/
def P7549570536576122670.Spec : Prop :=
  ∀ n, P7549570536576122670.a n = A137584 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7549570536576122670.correct : P7549570536576122670.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A137584] [A137584.P7549570536576122670.f2, A137584.P7549570536576122670.f1, A137584.P7549570536576122670.a, A137584.P12189240112993728314.a] [A135364, A135364.P15359680529372283036.a]

end A137584

/-! ## A137584.P16381331768240337853

`∑[A135364(n)]%A136303(n)`
-/

namespace A137584.P16381331768240337853
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135364 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ j ∈ Finset.range (n + 1), f1 j) (A136303 n)

end

end A137584.P16381331768240337853

namespace A137584

/-- `∑[A135364(n)]%A136303(n)` -/
def P16381331768240337853.Spec : Prop :=
  ∀ n, P16381331768240337853.a n = A137584 n

end A137584

/-! ## A137584.P12003227783748637068

`A097550(n+1)-(A159336(n+1)+A034943(n+1))`
-/

namespace A137584.P12003227783748637068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097550 (n + 1) - (A159336 (n + 1) + A034943 (n + 1))

end

end A137584.P12003227783748637068

namespace A137584

/-- `A097550(n+1)-(A159336(n+1)+A034943(n+1))` -/
def P12003227783748637068.Spec : Prop :=
  ∀ n, P12003227783748637068.a n = A137584 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12003227783748637068.correct : P12003227783748637068.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A137584] [A137584.P12003227783748637068.a, A137584.P12189240112993728314.a] [A034943, A034943.P7979161656748620110.a, A097550, A097550.P6935689270028629698.a, A159336, A159336.P9357405427531420992.a]

end A137584

/-!
# A137585: Triangle read by rows: A054525 * A026794.

The programs for A137585, there is no canonical definition to state claims against.
-/

/-! ## A137585.P3507960157218791127

`A137586(n+1)+A125005(A186020(n))`
-/

namespace A137585.P3507960157218791127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137586 (n + 1) + A125005 (A186020 n).toNat

end

end A137585.P3507960157218791127

/-! ## A137585.P16148904959777655947

`A119026(A123163(n+1))`
-/

namespace A137585.P16148904959777655947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119026 (A123163 (n + 1)).toNat

end

end A137585.P16148904959777655947

/-! ## A137585.P7586723390961138000

`A076493(A134151(n+1))`
-/

namespace A137585.P7586723390961138000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076493 (A134151 (n + 1)).toNat

end

end A137585.P7586723390961138000

/-! ## A137585.P18234521632567362774

`A333816(A134146(n+1))`
-/

namespace A137585.P18234521632567362774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333816 (A134146 (n + 1)).toNat

end

end A137585.P18234521632567362774

/-!
# A137586: Triangle read by rows: A026794 * A054525.

The programs for A137586, there is no canonical definition to state claims against.
-/

/-! ## A137586.P11564082539721331241

`A117707(A247255(n+1)+A161363(n+1))`
-/

namespace A137586.P11564082539721331241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117707 (A247255 (n + 1) + A161363 (n + 1)).toNat

end

end A137586.P11564082539721331241

/-! ## A137586.P4657433715327397121

`A074220(n+1)%A000005(3^A137585(n+1))`
-/

namespace A137586.P4657433715327397121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A074220 (n + 1)) (A000005 (SequenceMachineLib.roundAway ((3 : ℚ) ^ (A137585 (n + 1) : ℤ))).toNat)

end

end A137586.P4657433715327397121

/-! ## A137586.P10097647889656645818

`A137585(n+1)-A170980(A005169(A137585(n+1)))`
-/

namespace A137586.P10097647889656645818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137585 (n + 1) - A170980 (A005169 (A137585 (n + 1)).toNat).toNat

end

end A137586.P10097647889656645818

/-! ## A137586.P1695094962934520282

`A038499(A176808(n+1)^A288972(n))`
-/

namespace A137586.P1695094962934520282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038499 (SequenceMachineLib.roundAway ((A176808 (n + 1) : ℚ) ^ (A288972 n : ℤ))).toNat

end

end A137586.P1695094962934520282

/-! ## A137586.P4430456444453161980

`A137585(n+1)-A316864(A193384(n))`
-/

namespace A137586.P4430456444453161980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137585 (n + 1) - A316864 (A193384 n).toNat

end

end A137586.P4430456444453161980

/-!
# A137587: Triangle read by rows: A051731 * A026794.

The programs for A137587, there is no canonical definition to state claims against.
-/

/-! ## A137587.P2544699666524139785

`A137639(n+1)-A125005(A186020(n))`
-/

namespace A137587.P2544699666524139785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137639 (n + 1) - A125005 (A186020 n).toNat

end

end A137587.P2544699666524139785

/-! ## A137587.P7145962358044491866

`A137639(n+1)-A316864(A193384(n))`
-/

namespace A137587.P7145962358044491866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137639 (n + 1) - A316864 (A193384 n).toNat

end

end A137587.P7145962358044491866

/-! ## A137587.P18055055239739289430

`A168019(A286158(n+1))-A316864(A193384(n))`
-/

namespace A137587.P18055055239739289430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168019 (A286158 (n + 1)).toNat - A316864 (A193384 n).toNat

end

end A137587.P18055055239739289430

/-! ## A137587.P11218103211142298985

`A137639(n+1)-A151667(A295797(n+1))`
-/

namespace A137587.P11218103211142298985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137639 (n + 1) - A151667 (A295797 (n + 1)).toNat

end

end A137587.P11218103211142298985

/-! ## A137587.P7768900739665070756

`A126988(n+1)+A010051(A053739(n))`
-/

namespace A137587.P7768900739665070756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126988 (n + 1) + A010051 (A053739 n).toNat

end

end A137587.P7768900739665070756

/-!
# A137588: Number of primes not greater than n that are greater than the number of primes not greater than n.

The programs for A137588, the canonical program `A137588.P15626744812434760758` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A137588 has offset 1).

The definition of A137588 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A137588.P353999317163591129

`fp[A007821(n+1)-1]`
-/

namespace A137588.P353999317163591129
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007821 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A137588.P353999317163591129

namespace A137588

/-- `fp[A007821(n+1)-1]` -/
def P353999317163591129.Spec : Prop :=
  ∀ n, (P353999317163591129.a n : ℤ) = A137588 (n + 1)

end A137588

/-! ## A137588.P12914347580517620212

`∑[char[A007821(1+n)-1]]`
-/

namespace A137588.P12914347580517620212
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007821 (1 + n) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A137588.P12914347580517620212

namespace A137588

/-- `∑[char[A007821(1+n)-1]]` -/
def P12914347580517620212.Spec : Prop :=
  ∀ n, (P12914347580517620212.a n : ℤ) = A137588 (n + 1)

end A137588

/-! ## A137588.P18385799864062088972

`∑[char[A006093(A018252(1+n))]]`
-/

namespace A137588.P18385799864062088972
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (A018252 (1 + n)).toNat

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A137588.P18385799864062088972

namespace A137588

/-- `∑[char[A006093(A018252(1+n))]]` -/
def P18385799864062088972.Spec : Prop :=
  ∀ n, (P18385799864062088972.a n : ℤ) = A137588 (n + 1)

end A137588

/-! ## A137588.P11992361064847229244

`∑[char[A006093(A143545(n+1))]]`
-/

namespace A137588.P11992361064847229244
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (A143545 (n + 1)).toNat

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A137588.P11992361064847229244

namespace A137588

/-- `∑[char[A006093(A143545(n+1))]]` -/
def P11992361064847229244.Spec : Prop :=
  ∀ n, (P11992361064847229244.a n : ℤ) = A137588 (n + 1)

end A137588

/-! ## A137588.P4002233082699043445

`∑[char[A006093(A240024(n+1))]]`
-/

namespace A137588.P4002233082699043445
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (A240024 (n + 1)).toNat

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A137588.P4002233082699043445

namespace A137588

/-- `∑[char[A006093(A240024(n+1))]]` -/
def P4002233082699043445.Spec : Prop :=
  ∀ n, (P4002233082699043445.a n : ℤ) = A137588 (n + 1)

end A137588

/-! ## A137588.P8041280714362212392

`A000720(n+1)-A132090(n+1)`
-/

namespace A137588.P8041280714362212392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (n + 1) - A132090 (n + 1)

end

end A137588.P8041280714362212392

namespace A137588

/-- `A000720(n+1)-A132090(n+1)` -/
def P8041280714362212392.Spec : Prop :=
  ∀ n, P8041280714362212392.a n = A137588 (n + 1)

end A137588

/-! ## A137588.P12397472106859820887

`∑[char[A006093(A207790(2*n+1))]]`
-/

namespace A137588.P12397472106859820887
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (A207790 (2 * n + 1)).toNat

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A137588.P12397472106859820887

namespace A137588

/-- `∑[char[A006093(A207790(2*n+1))]]` -/
def P12397472106859820887.Spec : Prop :=
  ∀ n, (P12397472106859820887.a n : ℤ) = A137588 (n + 1)

end A137588

/-! ## A137588.P2534504729297000633

`∑[char[A006093((A010051(n+1)+1)^7+n)]]`
-/

namespace A137588.P2534504729297000633
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 ((A010051 (n + 1) + 1) ^ 7 + (n : ℤ)).toNat

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A137588.P2534504729297000633

namespace A137588

/-- `∑[char[A006093((A010051(n+1)+1)^7+n)]]` -/
def P2534504729297000633.Spec : Prop :=
  ∀ n, (P2534504729297000633.a n : ℤ) = A137588 (n + 1)

end A137588

/-! ## A137588.P1843802130622836526

`char[A020639(A320628(n+1))-1]+a(n-1)` with `a(0)=0, a(1)=1`
-/

namespace A137588.P1843802130622836526
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A320628 (n + 1)).toNat - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n a =>
  (if ∃ j, f1 j = (n : ℤ) then 1 else 0) + a (n - 1)

end

end A137588.P1843802130622836526

namespace A137588

/-- `char[A020639(A320628(n+1))-1]+a(n-1)` -/
def P1843802130622836526.Spec : Prop :=
  ∀ n, (P1843802130622836526.a n : ℤ) = A137588 (n + 1)

end A137588

/-! ## A137588.P15626744812434760758

`A000720(n+1)-A000720(∑[A080545(n+1)])`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A137588

/-- `A000720(n+1)-A000720(∑[A080545(n+1)])` -/
def P15626744812434760758.Spec : Prop :=
  ∀ n, P15626744812434760758.a n = A137588 (n + 1)

theorem P15626744812434760758.correct : P15626744812434760758.Spec := by
  intro n
  simp only [A137588, Nat.add_sub_cancel]

end A137588

/-! ## A137588.P15186937342582110681

`A000720(n+1)-A000720(A033270(n+1)+1)`
-/

namespace A137588.P15186937342582110681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (n + 1) - A000720 (A033270 (n + 1) + 1).toNat

end

end A137588.P15186937342582110681

namespace A137588

/-- `A000720(n+1)-A000720(A033270(n+1)+1)` -/
def P15186937342582110681.Spec : Prop :=
  ∀ n, P15186937342582110681.a n = A137588 (n + 1)

end A137588

/-! ## A137588.P10182176034706226537

`A036234(n+1)-A036234(A033270(n+1)+1)`
-/

namespace A137588.P10182176034706226537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036234 (n + 1) - A036234 (A033270 (n + 1) + 1).toNat

end

end A137588.P10182176034706226537

namespace A137588

/-- `A036234(n+1)-A036234(A033270(n+1)+1)` -/
def P10182176034706226537.Spec : Prop :=
  ∀ n, P10182176034706226537.a n = A137588 (n + 1)

end A137588

/-! ## A137588.P2921934258007508361

`A282029(2*A000720(n+1))-A000720(n+1)`
-/

namespace A137588.P2921934258007508361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282029 (2 * A000720 (n + 1)).toNat - A000720 (n + 1)

end

end A137588.P2921934258007508361

namespace A137588

/-- `A282029(2*A000720(n+1))-A000720(n+1)` -/
def P2921934258007508361.Spec : Prop :=
  ∀ n, P2921934258007508361.a n = A137588 (n + 1)

end A137588

/-! ## A137588.P6644695550897126339

`A000720(n+1)-A000720(A000720(n+1)+A000007(n))`
-/

namespace A137588.P6644695550897126339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (n + 1) - A000720 (A000720 (n + 1) + A000007 n).toNat

end

end A137588.P6644695550897126339

namespace A137588

/-- `A000720(n+1)-A000720(A000720(n+1)+A000007(n))` -/
def P6644695550897126339.Spec : Prop :=
  ∀ n, P6644695550897126339.a n = A137588 (n + 1)

end A137588

/-! ## A137588.P9544349937285309837

`A036234(n+1)-A036234(A036234(n+1)-A057427(n))`
-/

namespace A137588.P9544349937285309837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036234 (n + 1) - A036234 (A036234 (n + 1) - A057427 n).toNat

end

end A137588.P9544349937285309837

namespace A137588

/-- `A036234(n+1)-A036234(A036234(n+1)-A057427(n))` -/
def P9544349937285309837.Spec : Prop :=
  ∀ n, P9544349937285309837.a n = A137588 (n + 1)

end A137588

/-! ## A137588.P9463856912661710282

`A230980(n+1)-A132090(n+1)`
-/

namespace A137588.P9463856912661710282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230980 (n + 1) - A132090 (n + 1)

end

end A137588.P9463856912661710282

namespace A137588

/-- `A230980(n+1)-A132090(n+1)` -/
def P9463856912661710282.Spec : Prop :=
  ∀ n, P9463856912661710282.a n = A137588 (n + 1)

end A137588

/-! ## A137588.P468271801825324287

`A000720(n+1)-A230980(A230980(n+1))`
-/

namespace A137588.P468271801825324287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (n + 1) - A230980 (A230980 (n + 1)).toNat

end

end A137588.P468271801825324287

namespace A137588

/-- `A000720(n+1)-A230980(A230980(n+1))` -/
def P468271801825324287.Spec : Prop :=
  ∀ n, P468271801825324287.a n = A137588 (n + 1)

end A137588

/-! ## A137588.P17982101522392309132

`A230980(n+1)-A230980(A230980(or(1, n)))`
-/

namespace A137588.P17982101522392309132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230980 (n + 1) - A230980 (A230980 (Nat.lor 1 n)).toNat

end

end A137588.P17982101522392309132

namespace A137588

/-- `A230980(n+1)-A230980(A230980(or(1, n)))` -/
def P17982101522392309132.Spec : Prop :=
  ∀ n, P17982101522392309132.a n = A137588 (n + 1)

end A137588

/-! ## A137588.P5220924320888486266

`A230980(A028310(n+1))-A230980(A230980(n+1))`
-/

namespace A137588.P5220924320888486266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230980 (A028310 (n + 1)).toNat - A230980 (A230980 (n + 1)).toNat

end

end A137588.P5220924320888486266

namespace A137588

/-- `A230980(A028310(n+1))-A230980(A230980(n+1))` -/
def P5220924320888486266.Spec : Prop :=
  ∀ n, P5220924320888486266.a n = A137588 (n + 1)

end A137588

/-! ## A137588.P6254025338812404460

`A230980(A014684(n+2))-A230980(A230980(n+1))`
-/

namespace A137588.P6254025338812404460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230980 (A014684 (n + 2)).toNat - A230980 (A230980 (n + 1)).toNat

end

end A137588.P6254025338812404460

namespace A137588

/-- `A230980(A014684(n+2))-A230980(A230980(n+1))` -/
def P6254025338812404460.Spec : Prop :=
  ∀ n, P6254025338812404460.a n = A137588 (n + 1)

end A137588

/-!
# A137589: a(n) is the integer that results after deletion of all digits of n-th prime, except the initial digit and the final digit.

The programs for A137589, the canonical program `A137589.P2849380671570973781` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A137589 has offset 1).

The definition of A137589 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A137589.P2849380671570973781

`A138840(n+1)%(10*n+5)`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A137589

/-- `A138840(n+1)%(10*n+5)` -/
def P2849380671570973781.Spec : Prop :=
  ∀ n, P2849380671570973781.a n = A137589 (n + 1)

theorem P2849380671570973781.correct : P2849380671570973781.Spec := by
  intro n
  simp only [A137589, Nat.add_sub_cancel]

end A137589

/-! ## A137589.P5147828853665538839

`min(A000040(n+1), A138840(n+1))`
-/

namespace A137589.P5147828853665538839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  min (A000040 (n + 1)) (A138840 (n + 1))

end

end A137589.P5147828853665538839

namespace A137589

/-- `min(A000040(n+1), A138840(n+1))` -/
def P5147828853665538839.Spec : Prop :=
  ∀ n, P5147828853665538839.a n = A137589 (n + 1)

end A137589

/-! ## A137589.P5752101288315416916

`gcd(A073531(2*n+3), A138840(n+1))`
-/

namespace A137589.P5752101288315416916
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A073531 (2 * n + 3)) (A138840 (n + 1))

end

end A137589.P5752101288315416916

namespace A137589

/-- `gcd(A073531(2*n+3), A138840(n+1))` -/
def P5752101288315416916.Spec : Prop :=
  ∀ n, (P5752101288315416916.a n : ℤ) = A137589 (n + 1)

end A137589

/-! ## A137589.P18335316306702375456

`A073729(A095320(n+1))%A061645(n+1)`
-/

namespace A137589.P18335316306702375456
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A073729 (A095320 (n + 1)).toNat) (A061645 (n + 1))

end

end A137589.P18335316306702375456

namespace A137589

/-- `A073729(A095320(n+1))%A061645(n+1)` -/
def P18335316306702375456.Spec : Prop :=
  ∀ n, P18335316306702375456.a n = A137589 (n + 1)

end A137589

/-! ## A137589.P16938720260899868341

`A020639(A007635(n+1)*A138840(n+1))`
-/

namespace A137589.P16938720260899868341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A007635 (n + 1) * A138840 (n + 1)).toNat

end

end A137589.P16938720260899868341

namespace A137589

/-- `A020639(A007635(n+1)*A138840(n+1))` -/
def P16938720260899868341.Spec : Prop :=
  ∀ n, P16938720260899868341.a n = A137589 (n + 1)

end A137589

/-!
# A137590: Number of alternating full cycles on n letters.

The programs for A137590, there is no canonical definition to state claims against.
-/

/-! ## A137590.P14972560368922187476

`A062299(A260786(n)+A008281(n))`
-/

namespace A137590.P14972560368922187476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062299 (A260786 n + A008281 n).toNat

end

end A137590.P14972560368922187476

/-! ## A137590.P3883216164460210790

`A081753(A101473(n)+A101461(n))`
-/

namespace A137590.P3883216164460210790
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081753 (A101473 n + A101461 n).toNat

end

end A137590.P3883216164460210790

/-! ## A137590.P11408576929006065155

`A194640(A112207(n)+A000111(n))`
-/

namespace A137590.P11408576929006065155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194640 (A112207 n + A000111 n).toNat

end

end A137590.P11408576929006065155

/-! ## A137590.P16145746733447089660

`A008651(A349458(n))+A008616(n)`
-/

namespace A137590.P16145746733447089660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008651 (A349458 n).toNat + A008616 n

end

end A137590.P16145746733447089660

/-!
# A137591: Number of parenthesizings of products formed by n factors assuming nonassociativity and partial commutativity: individual factors commute, but bracketed expressions don't commute with anything.

The programs for A137591, there is no canonical definition to state claims against.
-/

/-! ## A137591.P14258098324492975263

`A036774(n+1)/A071356(n)*A068764(n)`
-/

namespace A137591.P14258098324492975263
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A036774 (n + 1) : ℚ) / (A071356 n : ℚ) * (A068764 n : ℚ)

end

end A137591.P14258098324492975263

/-! ## A137591.P10708283789060636881

`A357309(n)+A006924(A006924(n))`
-/

namespace A137591.P10708283789060636881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357309 n + A006924 (A006924 n).toNat

end

end A137591.P10708283789060636881

/-!
# A137593: Triangle read by rows: matrix product A000012 * A136717.

The programs for A137593, there is no canonical definition to state claims against.
-/

/-! ## A137593.P9168633123701839543

`A136717(1+n)+T(n-1,k)` with `a(0)=1`
-/

namespace A137593.P9168633123701839543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A136717 (1 + n) + SequenceMachineLib.triUp a n

end

end A137593.P9168633123701839543

/-! ## A137593.P11223831800651985237

`A365171(A392337(n))`
-/

namespace A137593.P11223831800651985237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365171 (A392337 n).toNat

end

end A137593.P11223831800651985237

/-! ## A137593.P14910539757990714989

`A355911(A248842(n+1))`
-/

namespace A137593.P14910539757990714989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355911 (A248842 (n + 1)).toNat

end

end A137593.P14910539757990714989

/-! ## A137593.P15028325386337938081

`A124859(C(A209518(n), A059268(n)))`
-/

namespace A137593.P15028325386337938081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124859 (Nat.choose (A209518 n).toNat (A059268 n).toNat)

end

end A137593.P15028325386337938081

/-! ## A137593.P1178470377599789182

`A220527(A115597(n+2))`
-/

namespace A137593.P1178470377599789182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220527 (A115597 (n + 2)).toNat

end

end A137593.P1178470377599789182

/-!
# A137594: Triangle read by rows: A007318 * A136717.

The programs for A137594, there is no canonical definition to state claims against.
-/

/-! ## A137594.P3070783298413650394

`A350634(A108767(n+1))`
-/

namespace A137594.P3070783298413650394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350634 (A108767 (n + 1)).toNat

end

end A137594.P3070783298413650394

/-! ## A137594.P2757725541035693748

`A249871(A122670(n))+A123519(n)`
-/

namespace A137594.P2757725541035693748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249871 (A122670 n).toNat + A123519 n

end

end A137594.P2757725541035693748

/-!
# A137595: Integers k such that the run lengths of identical digits in their binary expansion are palindromic after the rightmost bit is duplicated.

The programs for A137595, the canonical program `A137595.P2754032097385745944` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A137595 has offset 1).

The definition of A137595 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 190 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A137595.P2754032097385745944

`eq[A006257(n), A109613(A056539(n))]`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A137595

/-- `eq[A006257(n), A109613(A056539(n))]` -/
def P2754032097385745944.Spec : Prop :=
  ∀ n, (P2754032097385745944.a n : ℤ) = A137595 (n + 1)

theorem P2754032097385745944.correct : P2754032097385745944.Spec := by
  intro n
  simp only [A137595, Nat.add_sub_cancel]

end A137595

/-! ## A137595.P15892581602692073334

`eq[A008619(A056539(n)), A060973(n+1)]`
-/

namespace A137595.P15892581602692073334
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A056539 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060973 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A137595.P15892581602692073334

namespace A137595

/-- `eq[A008619(A056539(n)), A060973(n+1)]` -/
def P15892581602692073334.Spec : Prop :=
  ∀ n, (P15892581602692073334.a n : ℤ) = A137595 (n + 1)

end A137595

/-! ## A137595.P5265047009304683261

`eq[A035327(2*n), A119608(n+1)]`
-/

namespace A137595.P5265047009304683261
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035327 (2 * n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119608 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A137595.P5265047009304683261

namespace A137595

/-- `eq[A035327(2*n), A119608(n+1)]` -/
def P5265047009304683261.Spec : Prop :=
  ∀ n, (P5265047009304683261.a n : ℤ) = A137595 (n + 1)

end A137595

/-! ## A137595.P17315134992434506248

`eq[A288003(A145341(n+1)), A295515(n+1)]`
-/

namespace A137595.P17315134992434506248
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288003 (A145341 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295515 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A137595.P17315134992434506248

namespace A137595

/-- `eq[A288003(A145341(n+1)), A295515(n+1)]` -/
def P17315134992434506248.Spec : Prop :=
  ∀ n, (P17315134992434506248.a n : ℤ) = A137595 (n + 1)

end A137595

/-! ## A137595.P4798498249359072384

`eq[A114214(n), A324337(A153153(n))]`
-/

namespace A137595.P4798498249359072384
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114214 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324337 (A153153 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A137595.P4798498249359072384

namespace A137595

/-- `eq[A114214(n), A324337(A153153(n))]` -/
def P4798498249359072384.Spec : Prop :=
  ∀ n, (P4798498249359072384.a n : ℤ) = A137595 (n + 1)

end A137595

/-!
# A137596: Triangle read by rows: T(n, k) = Sum_{i=0..n} Stirling2(i, k).

The programs for A137596, the canonical program `A137596.P1043749458200183742` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A137596 has offset 0).

The definition of A137596 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4119 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A137596.P10395740379583942840

`T(n-1,k-1)+(T(col(n)-1, 1)+1)*T(n-1,k)` with `a(0)=1`
-/

namespace A137596.P10395740379583942840
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n + (SequenceMachineLib.triAt a ((SequenceMachineLib.triCol n : ℤ) - 1) 1 + 1) * SequenceMachineLib.triUp a n

end

end A137596.P10395740379583942840

namespace A137596

/-- `T(n-1,k-1)+(T(col(n)-1, 1)+1)*T(n-1,k)` -/
def P10395740379583942840.Spec : Prop :=
  ∀ n, (P10395740379583942840.a n : ℤ) = A137596 n

end A137596

/-! ## A137596.P1043749458200183742

`T(n-1,k-1)+T(n-1,k)+(T(n-1,k)-T(n-2,k))*col(n)-T(n-2,k-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A137596

/-- `T(n-1,k-1)+T(n-1,k)+(T(n-1,k)-T(n-2,k))*col(n)-T(n-2,k-1)` -/
def P1043749458200183742.Spec : Prop :=
  ∀ n, P1043749458200183742.a n = A137596 n

theorem P1043749458200183742.correct : P1043749458200183742.Spec := by
  intro n
  simp only [A137596]

end A137596

/-! ## A137596.P1166874280153085332

`T(T(n-1,k-1), 2*T(n-1,k-1))+T(n-1,k-1)+col(n)*T(n-1,k)` with `a(0)=1`
-/

namespace A137596.P1166874280153085332
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triUpLeft a n : ℕ) : ℤ) (2 * SequenceMachineLib.triUpLeft a n : ℤ) + SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triCol n * SequenceMachineLib.triUp a n

end

end A137596.P1166874280153085332

namespace A137596

/-- `T(T(n-1,k-1), 2*T(n-1,k-1))+T(n-1,k-1)+col(n)*T(n-1,k)` -/
def P1166874280153085332.Spec : Prop :=
  ∀ n, (P1166874280153085332.a n : ℤ) = A137596 n

end A137596

/-! ## A137596.P8589939591809578884

`(C(1+char[∑[n]], 2)+col(n))*T(n-1,k)+T(n-1,k-1)` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A137596.P8589939591809578884
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  (Nat.choose (1 + (if ∃ j, f1 j = n then 1 else 0)) 2 + SequenceMachineLib.triCol n) * SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n

end

end A137596.P8589939591809578884

namespace A137596

/-- `(C(1+char[∑[n]], 2)+col(n))*T(n-1,k)+T(n-1,k-1)` -/
def P8589939591809578884.Spec : Prop :=
  ∀ n, (P8589939591809578884.a n : ℤ) = A137596 n

end A137596

/-! ## A137596.P16351994727244836807

`A048993(n)+T(n-1,k)` with `a(0)=1`
-/

namespace A137596.P16351994727244836807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A048993 n + SequenceMachineLib.triUp a n

end

end A137596.P16351994727244836807

namespace A137596

/-- `A048993(n)+T(n-1,k)` -/
def P16351994727244836807.Spec : Prop :=
  ∀ n, P16351994727244836807.a n = A137596 n

end A137596

/-! ## A137596.P15017705490938808113

`A010054(n)+col(n)*T(n-1,k)+T(n-1,k-1)` with `a(0)=1`
-/

namespace A137596.P15017705490938808113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A010054 n + ((SequenceMachineLib.triCol n : ℤ) * SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n)

end

end A137596.P15017705490938808113

namespace A137596

/-- `A010054(n)+col(n)*T(n-1,k)+T(n-1,k-1)` -/
def P15017705490938808113.Spec : Prop :=
  ∀ n, P15017705490938808113.a n = A137596 n

end A137596

/-! ## A137596.P15530981228739107401

`T(n-1,k)+A154844(n)-A106800(n)` with `a(0)=1`
-/

namespace A137596.P15530981228739107401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp a n + (A154844 n - A106800 n)

end

end A137596.P15530981228739107401

namespace A137596

/-- `T(n-1,k)+A154844(n)-A106800(n)` -/
def P15530981228739107401.Spec : Prop :=
  ∀ n, P15530981228739107401.a n = A137596 n

end A137596

/-! ## A137596.P653287463123377001

`A137649(A028310(A271439(n)))`
-/

namespace A137596.P653287463123377001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137649 (A028310 (A271439 n).toNat).toNat

end

end A137596.P653287463123377001

namespace A137596

/-- `A137649(A028310(A271439(n)))` -/
def P653287463123377001.Spec : Prop :=
  ∀ n, P653287463123377001.a n = A137596 n

end A137596

/-! ## A137596.P8580223158730499390

`A106800(A061579(n))+T(n-1,k)` with `a(0)=1`
-/

namespace A137596.P8580223158730499390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A106800 (A061579 n).toNat + SequenceMachineLib.triUp a n

end

end A137596.P8580223158730499390

namespace A137596

/-- `A106800(A061579(n))+T(n-1,k)` -/
def P8580223158730499390.Spec : Prop :=
  ∀ n, P8580223158730499390.a n = A137596 n

end A137596

/-!
# A137597: Triangle read by rows: A008277 * A007318.

The programs for A137597, the canonical program `A137597.P13882082986866223195` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A137597 has offset 1).

The definition of A137597 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3578 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A137597.P13882082986866223195

`T(n-1,k-1)+T(n-1,k)+(col(n)+1)*(T(n-1,k)+T(n-1,k+1))` with `a(0)=1`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A137597

/-- `T(n-1,k-1)+T(n-1,k)+(col(n)+1)*(T(n-1,k)+T(n-1,k+1))` -/
def P13882082986866223195.Spec : Prop :=
  ∀ n, (P13882082986866223195.a n : ℤ) = A137597 (n + 1)

theorem P13882082986866223195.correct : P13882082986866223195.Spec := by
  intro n
  simp only [A137597, Nat.add_sub_cancel]

end A137597

/-! ## A137597.P17505934789512611353

`A126350(∑[char[∑[n]]]²-n)`
-/

namespace A137597.P17505934789512611353
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126350 ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 - n)

end

end A137597.P17505934789512611353

namespace A137597

/-- `A126350(∑[char[∑[n]]]²-n)` -/
def P17505934789512611353.Spec : Prop :=
  ∀ n, P17505934789512611353.a n = A137597 (n + 1)

end A137597

/-! ## A137597.P12685134587510860477

`A325251(A107842(n))`
-/

namespace A137597.P12685134587510860477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325251 (A107842 n).toNat

end

end A137597.P12685134587510860477

namespace A137597

/-- `A325251(A107842(n))` -/
def P12685134587510860477.Spec : Prop :=
  ∀ n, P12685134587510860477.a n = A137597 (n + 1)

end A137597

