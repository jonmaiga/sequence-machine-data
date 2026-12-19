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
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C047
import Seq.B000.C048
import Seq.B000.C049
import Seq.B000.C050
import Seq.B000.C051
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
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C007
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
# A035200: Coefficients in expansion of Dirichlet series Product_p (1-(Kronecker(m,p)+1)*p^(-s)+Kronecker(m,p)*p^(-2s))^(-1) for m = 18.

The programs for A035200, the canonical program `A035200.P16687034952852074073` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A035200 has offset 1).

The definition of A035200 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A035200.P17665487622110764221

`A035185(A038502(1+n))`
-/

namespace A035200.P17665487622110764221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035185 (A038502 (1 + n)).toNat

end

end A035200.P17665487622110764221

namespace A035200

/-- `A035185(A038502(1+n))` -/
def P17665487622110764221.Spec : Prop :=
  ∀ n, P17665487622110764221.a n = A035200 (n + 1)

end A035200

/-! ## A035200.P16687034952852074073

`∑{d}[A065330(n+1), A091337(#)]`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A035200

/-- `∑{d}[A065330(n+1), A091337(#)]` -/
def P16687034952852074073.Spec : Prop :=
  ∀ n, P16687034952852074073.a n = A035200 (n + 1)

theorem P16687034952852074073.correct : P16687034952852074073.Spec := by
  intro n
  simp only [A035200, Nat.add_sub_cancel]

end A035200

/-! ## A035200.P13540777602748185840

`∑{d}[n+1, A035185(#)*A154272((n+1)/#)]`
-/

namespace A035200.P13540777602748185840
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A035185 d * A154272 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A035200.P13540777602748185840

namespace A035200

/-- `∑{d}[n+1, A035185(#)*A154272((n+1)/#)]` -/
def P13540777602748185840.Spec : Prop :=
  ∀ n, P13540777602748185840.a n = A035200 (n + 1)

end A035200

/-! ## A035200.P6250688299393048320

`∑{d}[n+1, A087780(#)*A145377((n+1)/#)]`
-/

namespace A035200.P6250688299393048320
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A087780 d * A145377 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A035200.P6250688299393048320

namespace A035200

/-- `∑{d}[n+1, A087780(#)*A145377((n+1)/#)]` -/
def P6250688299393048320.Spec : Prop :=
  ∀ n, P6250688299393048320.a n = A035200 (n + 1)

end A035200

/-! ## A035200.P17663147939587854896

`∑{d}[n+1, A091337(#)*A177702((n+1)/#-1)]`
-/

namespace A035200.P17663147939587854896
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A091337 d * A177702 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ) - 1)).toNat

end

end A035200.P17663147939587854896

namespace A035200

/-- `∑{d}[n+1, A091337(#)*A177702((n+1)/#-1)]` -/
def P17663147939587854896.Spec : Prop :=
  ∀ n, P17663147939587854896.a n = A035200 (n + 1)

end A035200

/-! ## A035200.P16198297672089264370

`A035185(3*(n+1))+A035185(n+1)`
-/

namespace A035200.P16198297672089264370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035185 (3 * (n + 1)) + A035185 (n + 1)

end

end A035200.P16198297672089264370

namespace A035200

/-- `A035185(3*(n+1))+A035185(n+1)` -/
def P16198297672089264370.Spec : Prop :=
  ∀ n, P16198297672089264370.a n = A035200 (n + 1)

end A035200

/-! ## A035200.P17700360536053045256

`A259829(4*A065330(n+1))`
-/

namespace A035200.P17700360536053045256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259829 (4 * A065330 (n + 1)).toNat

end

end A035200.P17700360536053045256

namespace A035200

/-- `A259829(4*A065330(n+1))` -/
def P17700360536053045256.Spec : Prop :=
  ∀ n, P17700360536053045256.a n = A035200 (n + 1)

end A035200

/-! ## A035200.P10074471844894682742

`A035185(lcm(81, n+1))`
-/

namespace A035200.P10074471844894682742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035185 (Nat.lcm 81 (n + 1))

end

end A035200.P10074471844894682742

namespace A035200

/-- `A035185(lcm(81, n+1))` -/
def P10074471844894682742.Spec : Prop :=
  ∀ n, P10074471844894682742.a n = A035200 (n + 1)

end A035200

/-!
# A035201: Coefficients in expansion of Dirichlet series Product_p (1-(Kronecker(m,p)+1)*p^(-s)+Kronecker(m,p)*p^(-2s))^(-1) for m = 19.

The programs for A035201, there is no canonical definition to state claims against.
-/

/-! ## A035201.P7681516653019236166

`and(∏{e}[n+1, #+1], A121871(A157751(n)))`
-/

namespace A035201.P7681516653019236166
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land ((∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1) : ℕ) : ℤ) (A121871 (A157751 n).toNat)

end

end A035201.P7681516653019236166

/-! ## A035201.P15839130734636786912

`and(A112329(n+1), A123084(A006955(n)))`
-/

namespace A035201.P15839130734636786912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A112329 (n + 1)) (A123084 (A006955 n).toNat)

end

end A035201.P15839130734636786912

/-! ## A035201.P16805695158455129090

`and(A000566(A121326(n+1)), A112329(n+1))`
-/

namespace A035201.P16805695158455129090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A000566 (A121326 (n + 1)).toNat) (A112329 (n + 1))

end

end A035201.P16805695158455129090

/-! ## A035201.P9998999378957014563

`and(A112329(n+1), A112418(A112323(n+1)))`
-/

namespace A035201.P9998999378957014563
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A112329 (n + 1)) (A112418 (A112323 (n + 1)).toNat)

end

end A035201.P9998999378957014563

/-! ## A035201.P6020625780941130268

`A035159(A003961(n+1)%A233552(2*n+5))`
-/

namespace A035201.P6020625780941130268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035159 (Int.tmod (A003961 (n + 1)) (A233552 (2 * n + 5))).toNat

end

end A035201.P6020625780941130268

/-!
# A035202: Coefficients in expansion of Dirichlet series Product_p (1-(Kronecker(m,p)+1)*p^(-s)+Kronecker(m,p)*p^(-2s))^(-1) for m = 20.

The programs for A035202, the canonical program `A035202.P10943062038879965690` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A035202 has offset 1).

The definition of A035202 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A035202.P18084785222718238774

`A035187((n+1)/2^val(n+1, 2))`
-/

namespace A035202.P18084785222718238774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035187 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℚ))).toNat

end

end A035202.P18084785222718238774

namespace A035202

/-- `A035187((n+1)/2^val(n+1, 2))` -/
def P18084785222718238774.Spec : Prop :=
  ∀ n, P18084785222718238774.a n = A035202 (n + 1)

end A035202

/-! ## A035202.P351470499126997495

`∑{d}[(n+1)/2^val(n+1, 2), A080891(#)]`
-/

namespace A035202.P351470499126997495
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℚ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (SequenceMachineLib.roundAway (f1 n)).natAbs, A080891 d

end

end A035202.P351470499126997495

namespace A035202

/-- `∑{d}[(n+1)/2^val(n+1, 2), A080891(#)]` -/
def P351470499126997495.Spec : Prop :=
  ∀ n, P351470499126997495.a n = A035202 (n + 1)

end A035202

/-! ## A035202.P15717834330224756072

`∑{d}[(n+1)/2^val(n+1, 2), A100047(#)]`
-/

namespace A035202.P15717834330224756072
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℚ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (SequenceMachineLib.roundAway (f1 n)).natAbs, A100047 d

end

end A035202.P15717834330224756072

namespace A035202

/-- `∑{d}[(n+1)/2^val(n+1, 2), A100047(#)]` -/
def P15717834330224756072.Spec : Prop :=
  ∀ n, P15717834330224756072.a n = A035202 (n + 1)

end A035202

/-! ## A035202.P10943062038879965690

`∑{d}[n+1, A019590(#)*A035187((n+1)/#)]`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A035202

/-- `∑{d}[n+1, A019590(#)*A035187((n+1)/#)]` -/
def P10943062038879965690.Spec : Prop :=
  ∀ n, P10943062038879965690.a n = A035202 (n + 1)

theorem P10943062038879965690.correct : P10943062038879965690.Spec := by
  intro n
  simp only [A035202, Nat.add_sub_cancel]

end A035202

/-! ## A035202.P677801550184086325

`∑{d}[n+1, A053866(#)*A087781((n+1)/#)]`
-/

namespace A035202.P677801550184086325
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A053866 d * A087781 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A035202.P677801550184086325

namespace A035202

/-- `∑{d}[n+1, A053866(#)*A087781((n+1)/#)]` -/
def P677801550184086325.Spec : Prop :=
  ∀ n, P677801550184086325.a n = A035202 (n + 1)

end A035202

/-! ## A035202.P12632771145604723575

`∑{d}[n+1, A023900(#)*A129303((n+1)/#)]`
-/

namespace A035202.P12632771145604723575
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A023900 d * A129303 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A035202.P12632771145604723575

namespace A035202

/-- `∑{d}[n+1, A023900(#)*A129303((n+1)/#)]` -/
def P12632771145604723575.Spec : Prop :=
  ∀ n, P12632771145604723575.a n = A035202 (n + 1)

end A035202

/-! ## A035202.P17026517539547922197

`∑{d}[n+1, A087781(#)*A093709((n+1)/#)]`
-/

namespace A035202.P17026517539547922197
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A087781 d * A093709 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A035202.P17026517539547922197

namespace A035202

/-- `∑{d}[n+1, A087781(#)*A093709((n+1)/#)]` -/
def P17026517539547922197.Spec : Prop :=
  ∀ n, P17026517539547922197.a n = A035202 (n + 1)

end A035202

/-! ## A035202.P9668079889329560303

`∑{d}[n+1, A259030(#)*A268361((n+1)/#)]`
-/

namespace A035202.P9668079889329560303
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A259030 d * A268361 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A035202.P9668079889329560303

namespace A035202

/-- `∑{d}[n+1, A259030(#)*A268361((n+1)/#)]` -/
def P9668079889329560303.Spec : Prop :=
  ∀ n, P9668079889329560303.a n = A035202 (n + 1)

end A035202

/-! ## A035202.P17578277853180326572

`A035227(A357872(n+1))`
-/

namespace A035202.P17578277853180326572
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035227 (A357872 (n + 1)).toNat

end

end A035202.P17578277853180326572

namespace A035202

/-- `A035227(A357872(n+1))` -/
def P17578277853180326572.Spec : Prop :=
  ∀ n, P17578277853180326572.a n = A035202 (n + 1)

end A035202

/-! ## A035202.P1819842751647842717

`A035187(2*(n+1))+A035187(n+1)`
-/

namespace A035202.P1819842751647842717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035187 (2 * (n + 1)) + A035187 (n + 1)

end

end A035202.P1819842751647842717

namespace A035202

/-- `A035187(2*(n+1))+A035187(n+1)` -/
def P1819842751647842717.Spec : Prop :=
  ∀ n, P1819842751647842717.a n = A035202 (n + 1)

end A035202

/-! ## A035202.P18063906382632818268

`A050999(A091574(n))%5`
-/

namespace A035202.P18063906382632818268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A050999 (A091574 n).toNat) 5

end

end A035202.P18063906382632818268

namespace A035202

/-- `A050999(A091574(n))%5` -/
def P18063906382632818268.Spec : Prop :=
  ∀ n, P18063906382632818268.a n = A035202 (n + 1)

end A035202

/-! ## A035202.P5108575770297952166

`A035227(A064614(n+1))`
-/

namespace A035202.P5108575770297952166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035227 (A064614 (n + 1)).toNat

end

end A035202.P5108575770297952166

namespace A035202

/-- `A035227(A064614(n+1))` -/
def P5108575770297952166.Spec : Prop :=
  ∀ n, P5108575770297952166.a n = A035202 (n + 1)

end A035202

/-!
# A035203: Coefficients in expansion of Dirichlet series Product_p (1-(Kronecker(m,p)+1)*p^(-s)+Kronecker(m,p)*p^(-2s))^(-1) for m = 21.

The programs for A035203, the canonical program `A035203.P12856241678771434086` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A035203 has offset 1).

The definition of A035203 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A035203.P12856241678771434086

`∑{d}[n+1, A322829(#)]`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A035203

/-- `∑{d}[n+1, A322829(#)]` -/
def P12856241678771434086.Spec : Prop :=
  ∀ n, P12856241678771434086.a n = A035203 (n + 1)

theorem P12856241678771434086.correct : P12856241678771434086.Spec := by
  intro n
  simp only [A035203, Nat.add_sub_cancel]

end A035203

/-! ## A035203.P5214093903879137979

`and(A001845(A349409(n+1)), A035169(n+1))`
-/

namespace A035203.P5214093903879137979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A001845 (A349409 (n + 1)).toNat) (A035169 (n + 1))

end

end A035203.P5214093903879137979

namespace A035203

/-- `and(A001845(A349409(n+1)), A035169(n+1))` -/
def P5214093903879137979.Spec : Prop :=
  ∀ n, P5214093903879137979.a n = A035203 (n + 1)

end A035203

/-! ## A035203.P6870062729409853260

`and(A035169(n+1), A120032(n))`
-/

namespace A035203.P6870062729409853260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A035169 (n + 1)) (A120032 n)

end

end A035203.P6870062729409853260

namespace A035203

/-- `and(A035169(n+1), A120032(n))` -/
def P6870062729409853260.Spec : Prop :=
  ∀ n, P6870062729409853260.a n = A035203 (n + 1)

end A035203

/-! ## A035203.P16530569665411192853

`and(A035169(n+1), A180403(n+1))`
-/

namespace A035203.P16530569665411192853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A035169 (n + 1)) (A180403 (n + 1))

end

end A035203.P16530569665411192853

namespace A035203

/-- `and(A035169(n+1), A180403(n+1))` -/
def P16530569665411192853.Spec : Prop :=
  ∀ n, P16530569665411192853.a n = A035203 (n + 1)

end A035203

/-! ## A035203.P15790264760519219783

`and(A003961(A326701(2*n+5)), A035169(n+1))`
-/

namespace A035203.P15790264760519219783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A003961 (A326701 (2 * n + 5)).toNat) (A035169 (n + 1))

end

end A035203.P15790264760519219783

namespace A035203

/-- `and(A003961(A326701(2*n+5)), A035169(n+1))` -/
def P15790264760519219783.Spec : Prop :=
  ∀ n, P15790264760519219783.a n = A035203 (n + 1)

end A035203

/-!
# A035204: Coefficients in expansion of Dirichlet series Product_p (1-(Kronecker(m,p)+1)*p^(-s)+Kronecker(m,p)*p^(-2s))^(-1) for m = 22.

The programs for A035204, there is no canonical definition to state claims against.
-/

/-! ## A035204.P10171176425933751768

`A030373(A343498(floor(n/(xor(n, n+1)+1))+1))`
-/

namespace A035204.P10171176425933751768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030373 (A343498 (⌊(n : ℚ) / (Nat.xor n (n + 1) + 1 : ℚ)⌋ + 1).toNat).toNat

end

end A035204.P10171176425933751768

/-! ## A035204.P4684229007339561842

`or(A055641(A007588(n)), A255648(n+1))`
-/

namespace A035204.P4684229007339561842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A055641 (A007588 n).toNat) (A255648 (n + 1))

end

end A035204.P4684229007339561842

/-!
# A035205: Coefficients in expansion of Dirichlet series Product_p (1-(Kronecker(m,p)+1)*p^(-s)+Kronecker(m,p)*p^(-2s))^(-1) for m = 23.

The programs for A035205, there is no canonical definition to state claims against.
-/

/-! ## A035205.P14474061000405734823

`Δ[A006218(n)]%A114695(A323626(n+1))`
-/

namespace A035205.P14474061000405734823
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006218 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) (A114695 (A323626 (n + 1)).toNat)

end

end A035205.P14474061000405734823

/-! ## A035205.P16697949643495547636

`A000005(n+1)%A114695(A323626(n+1))`
-/

namespace A035205.P16697949643495547636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000005 (n + 1)) (A114695 (A323626 (n + 1)).toNat)

end

end A035205.P16697949643495547636

/-! ## A035205.P2120586232131358780

`A179942(n+1)%A114695(A323626(n+1))`
-/

namespace A035205.P2120586232131358780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A179942 (n + 1)) (A114695 (A323626 (n + 1)).toNat)

end

end A035205.P2120586232131358780

/-! ## A035205.P1840543992450280651

`A359586(n+1)+A014682(A185284(2*n+1))`
-/

namespace A035205.P1840543992450280651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359586 (n + 1) + A014682 (A185284 (2 * n + 1)).toNat

end

end A035205.P1840543992450280651

/-!
# A035206: Number of multisets associated with least integer of each prime signature.

The programs for A035206, there is no canonical definition to state claims against.
-/

/-! ## A035206.P7136530203566132672

`A049009(n)/A036038(A028310(n))`
-/

namespace A035206.P7136530203566132672
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A049009 n : ℚ) / (A036038 (A028310 n).toNat : ℚ)

end

end A035206.P7136530203566132672

/-! ## A035206.P12709711526672236303

`A049009(n)/A036038(A000007(n)+n)`
-/

namespace A035206.P12709711526672236303
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A049009 n : ℚ) / (A036038 (A000007 n + (n : ℤ)).toNat : ℚ)

end

end A035206.P12709711526672236303

/-! ## A035206.P1375895121227414163

`A049009(n)/A036038(A065033(n)+A004526(n))`
-/

namespace A035206.P1375895121227414163
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A049009 n : ℚ) / (A036038 (A065033 n + A004526 n).toNat : ℚ)

end

end A035206.P1375895121227414163

/-! ## A035206.P18127700599695141319

`A049009(n)/A036038(A065033(2*n))`
-/

namespace A035206.P18127700599695141319
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A049009 n : ℚ) / (A036038 (A065033 (2 * n)).toNat : ℚ)

end

end A035206.P18127700599695141319

/-! ## A035206.P9541926474513279862

`A049009(n)/A036038(A101279(2*n+1))`
-/

namespace A035206.P9541926474513279862
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A049009 n : ℚ) / (A036038 (A101279 (2 * n + 1)).toNat : ℚ)

end

end A035206.P9541926474513279862

/-! ## A035206.P17626971847336856953

`A048996(n)*A098546(n)`
-/

namespace A035206.P17626971847336856953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048996 n * A098546 n

end

end A035206.P17626971847336856953

/-! ## A035206.P6564205125681748854

`A178888(n)/A096162(n)`
-/

namespace A035206.P6564205125681748854
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A178888 n : ℚ) / (A096162 n : ℚ)

end

end A035206.P6564205125681748854

/-! ## A035206.P13769550556063942930

`A130561(n)/A179972(n)`
-/

namespace A035206.P13769550556063942930
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A130561 n : ℚ) / (A179972 n : ℚ)

end

end A035206.P13769550556063942930

/-! ## A035206.P12522706244250420276

`A049009(n)/A036038(A233583(n+1))`
-/

namespace A035206.P12522706244250420276
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A049009 n : ℚ) / (A036038 (A233583 (n + 1)).toNat : ℚ)

end

end A035206.P12522706244250420276

/-! ## A035206.P13066030263546531049

`A049009(n)/A318762(A185974(n))`
-/

namespace A035206.P13066030263546531049
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A049009 n : ℚ) / (A318762 (A185974 n).toNat : ℚ)

end

end A035206.P13066030263546531049

/-! ## A035206.P5279957952549662988

`A008480(A185974(n))*A098546(n)`
-/

namespace A035206.P5279957952549662988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008480 (A185974 n).toNat * A098546 n

end

end A035206.P5279957952549662988

/-! ## A035206.P12907847151117568882

`A048996(eq[2*A036043(n), A036042(n)])`
-/

namespace A035206.P12907847151117568882
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A036043 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036042 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048996 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A035206.P12907847151117568882

/-!
# A035207: Coefficients in expansion of Dirichlet series Product_p (1 - (Kronecker(m,p) + 1)*p^(-s) + Kronecker(m,p)*p^(-2s))^(-1) for m = 25.

The programs for A035207, the canonical program `A035207.P10094144340329401523` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A035207 has offset 1).

The definition of A035207 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A035207.P9731678159032944235

`A000005(n+1)/val(5*(n+1), 5)`
-/

namespace A035207.P9731678159032944235
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000005 (n + 1) : ℚ) / (SequenceMachineLib.valuation (5 * (n + 1)) 5 : ℚ)

end

end A035207.P9731678159032944235

namespace A035207

/-- `A000005(n+1)/val(5*(n+1), 5)` -/
def P9731678159032944235.Spec : Prop :=
  ∀ n, P9731678159032944235.a n = (A035207 (n + 1) : ℚ)

end A035207

/-! ## A035207.P10094144340329401523

`A000005(5*(n+1))-A000005(n+1)`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A035207

/-- `A000005(5*(n+1))-A000005(n+1)` -/
def P10094144340329401523.Spec : Prop :=
  ∀ n, P10094144340329401523.a n = A035207 (n + 1)

theorem P10094144340329401523.correct : P10094144340329401523.Spec := by
  intro n
  simp only [A035207, Nat.add_sub_cancel]

end A035207

/-! ## A035207.P10727660904330880989

`∑{d}[n+1, (#^4)%5]`
-/

namespace A035207.P10727660904330880989
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), d ^ 4 % 5

end

end A035207.P10727660904330880989

namespace A035207

/-- `∑{d}[n+1, (#^4)%5]` -/
def P10727660904330880989.Spec : Prop :=
  ∀ n, (P10727660904330880989.a n : ℤ) = A035207 (n + 1)

end A035207

/-! ## A035207.P13320553840957527460

`∑{d}[1+n, A011558(#)]`
-/

namespace A035207.P13320553840957527460
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A011558 d

end

end A035207.P13320553840957527460

namespace A035207

/-- `∑{d}[1+n, A011558(#)]` -/
def P13320553840957527460.Spec : Prop :=
  ∀ n, P13320553840957527460.a n = A035207 (n + 1)

end A035207

/-! ## A035207.P2382280572007684722

`Δ[A006218(n)]/(val(n+1, 5)+1)`
-/

namespace A035207.P2382280572007684722
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006218 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) / (SequenceMachineLib.valuation (n + 1) 5 + 1 : ℚ)

end

end A035207.P2382280572007684722

namespace A035207

/-- `Δ[A006218(n)]/(val(n+1, 5)+1)` -/
def P2382280572007684722.Spec : Prop :=
  ∀ n, P2382280572007684722.a n = (A035207 (n + 1) : ℚ)

end A035207

/-! ## A035207.P7037795045334005276

`A000005(A132739(n+1))`
-/

namespace A035207.P7037795045334005276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A132739 (n + 1)).toNat

end

end A035207.P7037795045334005276

namespace A035207

/-- `A000005(A132739(n+1))` -/
def P7037795045334005276.Spec : Prop :=
  ∀ n, P7037795045334005276.a n = A035207 (n + 1)

end A035207

/-! ## A035207.P14331063604526745270

`A372785(n+1)-A000005(n+1)`
-/

namespace A035207.P14331063604526745270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372785 (n + 1) - A000005 (n + 1)

end

end A035207.P14331063604526745270

namespace A035207

/-- `A372785(n+1)-A000005(n+1)` -/
def P14331063604526745270.Spec : Prop :=
  ∀ n, P14331063604526745270.a n = A035207 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14331063604526745270.correct : P14331063604526745270.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A035207] [A035207.P14331063604526745270.a, A035207.P10094144340329401523.a] [A000005, A000005.P16091521709108585461.a, A372785, A372785.P1137355158066766240.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a]

end A035207

/-! ## A035207.P12675609177381543399

`A000005(n+1)/A055457(n+1)`
-/

namespace A035207.P12675609177381543399
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000005 (n + 1) : ℚ) / (A055457 (n + 1) : ℚ)

end

end A035207.P12675609177381543399

namespace A035207

/-- `A000005(n+1)/A055457(n+1)` -/
def P12675609177381543399.Spec : Prop :=
  ∀ n, P12675609177381543399.a n = (A035207 (n + 1) : ℚ)

end A035207

/-! ## A035207.P6134999993076756636

`A038040(n+1)/A364223(n+1)`
-/

namespace A035207.P6134999993076756636
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A038040 (n + 1) : ℚ) / (A364223 (n + 1) : ℚ)

end

end A035207.P6134999993076756636

namespace A035207

/-- `A038040(n+1)/A364223(n+1)` -/
def P6134999993076756636.Spec : Prop :=
  ∀ n, P6134999993076756636.a n = (A035207 (n + 1) : ℚ)

end A035207

/-! ## A035207.P2764972263538470154

`∑{d}[A132739(n+1), #/A132739(#)]`
-/

namespace A035207.P2764972263538470154
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132739 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, (d : ℚ) / (A132739 d : ℚ)

end

end A035207.P2764972263538470154

namespace A035207

/-- `∑{d}[A132739(n+1), #/A132739(#)]` -/
def P2764972263538470154.Spec : Prop :=
  ∀ n, P2764972263538470154.a n = (A035207 (n + 1) : ℚ)

end A035207

/-! ## A035207.P8879406082832176901

`A000005(n+1)/(A112765(n+1)+1)`
-/

namespace A035207.P8879406082832176901
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000005 (n + 1) : ℚ) / (A112765 (n + 1) + 1 : ℚ)

end

end A035207.P8879406082832176901

namespace A035207

/-- `A000005(n+1)/(A112765(n+1)+1)` -/
def P8879406082832176901.Spec : Prop :=
  ∀ n, P8879406082832176901.a n = (A035207 (n + 1) : ℚ)

end A035207

/-! ## A035207.P6402169953521741408

`∑{d}[n+1, A072078(#)*A162289((n+1)/#)]`
-/

namespace A035207.P6402169953521741408
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A072078 d * A162289 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A035207.P6402169953521741408

namespace A035207

/-- `∑{d}[n+1, A072078(#)*A162289((n+1)/#)]` -/
def P6402169953521741408.Spec : Prop :=
  ∀ n, P6402169953521741408.a n = A035207 (n + 1)

end A035207

/-! ## A035207.P17611746633740439996

`∑{d}[n+1, A034444(#)*A214293((n+1)/#)]`
-/

namespace A035207.P17611746633740439996
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A034444 d * A214293 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A035207.P17611746633740439996

namespace A035207

/-- `∑{d}[n+1, A034444(#)*A214293((n+1)/#)]` -/
def P17611746633740439996.Spec : Prop :=
  ∀ n, P17611746633740439996.a n = A035207 (n + 1)

end A035207

/-! ## A035207.P16784027389372520225

`∑{d}[n+1, A063453(#)*A226333((n+1)/#)]`
-/

namespace A035207.P16784027389372520225
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A063453 d * A226333 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A035207.P16784027389372520225

namespace A035207

/-- `∑{d}[n+1, A063453(#)*A226333((n+1)/#)]` -/
def P16784027389372520225.Spec : Prop :=
  ∀ n, P16784027389372520225.a n = A035207 (n + 1)

end A035207

/-! ## A035207.P1234361910186197282

`∑{d}[n+1, A023900(#)*A285896((n+1)/#)]`
-/

namespace A035207.P1234361910186197282
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A023900 d * A285896 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A035207.P1234361910186197282

namespace A035207

/-- `∑{d}[n+1, A023900(#)*A285896((n+1)/#)]` -/
def P1234361910186197282.Spec : Prop :=
  ∀ n, P1234361910186197282.a n = A035207 (n + 1)

end A035207

/-! ## A035207.P17790396249186164020

`∑{d}[n+1, A053694(#-1)*A374366((n+1)/#)]`
-/

namespace A035207.P17790396249186164020
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A053694 (d - 1) * A374366 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A035207.P17790396249186164020

namespace A035207

/-- `∑{d}[n+1, A053694(#-1)*A374366((n+1)/#)]` -/
def P17790396249186164020.Spec : Prop :=
  ∀ n, P17790396249186164020.a n = A035207 (n + 1)

end A035207

/-! ## A035207.P17341287076254022442

`gcd(A000005(2*(2*n+1)+n+3), A000005(n+1))`
-/

namespace A035207.P17341287076254022442
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000005 (2 * (2 * n + 1) + (n + 3))) (A000005 (n + 1))

end

end A035207.P17341287076254022442

namespace A035207

/-- `gcd(A000005(2*(2*n+1)+n+3), A000005(n+1))` -/
def P17341287076254022442.Spec : Prop :=
  ∀ n, (P17341287076254022442.a n : ℤ) = A035207 (n + 1)

end A035207

/-! ## A035207.P16531834009674517985

`A001227(n+1)+A372785(n+1)-A099777(n+1)`
-/

namespace A035207.P16531834009674517985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001227 (n + 1) + (A372785 (n + 1) - A099777 (n + 1))

end

end A035207.P16531834009674517985

namespace A035207

/-- `A001227(n+1)+A372785(n+1)-A099777(n+1)` -/
def P16531834009674517985.Spec : Prop :=
  ∀ n, P16531834009674517985.a n = A035207 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16531834009674517985.correct : P16531834009674517985.Spec := by
  intro n
  simp only [A035207, Nat.add_sub_cancel, A035207.P16531834009674517985.a, A035207.P10094144340329401523.a, A000005, A000005.P16091521709108585461.a, A001227, A001227.P17291574635237243988.f1, A001227.P17291574635237243988.a, A099777, A099777.P11792433152824821401.a, A372785, A372785.P1137355158066766240.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A035207

/-! ## A035207.P4885810577859313015

`A000005(n+1)*A072078(n+1)/A355583(n+1)`
-/

namespace A035207.P4885810577859313015
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000005 (n + 1) * A072078 (n + 1) : ℚ) / (A355583 (n + 1) : ℚ)

end

end A035207.P4885810577859313015

namespace A035207

/-- `A000005(n+1)*A072078(n+1)/A355583(n+1)` -/
def P4885810577859313015.Spec : Prop :=
  ∀ n, P4885810577859313015.a n = (A035207 (n + 1) : ℚ)

end A035207

/-! ## A035207.P6053513311000364144

`∑{d}[n+1, abs(A080891(#))]`
-/

namespace A035207.P6053513311000364144
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), |A080891 d|

end

end A035207.P6053513311000364144

namespace A035207

/-- `∑{d}[n+1, abs(A080891(#))]` -/
def P6053513311000364144.Spec : Prop :=
  ∀ n, P6053513311000364144.a n = A035207 (n + 1)

end A035207

/-!
# A035208: Coefficients in expansion of Dirichlet series Product_p (1-(Kronecker(m,p)+1)*p^(-s)+Kronecker(m,p)*p^(-2s))^(-1) for m = 26.

The programs for A035208, there is no canonical definition to state claims against.
-/

/-! ## A035208.P11727096380149120457

`A285724(A051000(n+1))%4`
-/

namespace A035208.P11727096380149120457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A285724 (A051000 (n + 1)).toNat) 4

end

end A035208.P11727096380149120457

/-! ## A035208.P14590239789740454634

`A168214(∑{d}[n+1, #*#%2])%3`
-/

namespace A035208.P14590239789740454634
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A168214 (∑ d ∈ Nat.divisors (f1 n), d * (d % 2))) 3

end

end A035208.P14590239789740454634

/-! ## A035208.P14149605045411947685

`A168214(A000593(n+1))%3`
-/

namespace A035208.P14149605045411947685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A168214 (A000593 (n + 1)).toNat) 3

end

end A035208.P14149605045411947685

/-! ## A035208.P3452549542641132616

`A306950(A192066(n+1))%3`
-/

namespace A035208.P3452549542641132616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A306950 (A192066 (n + 1)).toNat) 3

end

end A035208.P3452549542641132616

/-! ## A035208.P7803328280676407880

`gcd(A035144(A020473(n+1)), A035144(n+1))`
-/

namespace A035208.P7803328280676407880
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A035144 (A020473 (n + 1)).toNat) (A035144 (n + 1))

end

end A035208.P7803328280676407880

/-!
# A035209: From a Dirichlet series.

The programs for A035209, there is no canonical definition to state claims against.
-/

/-! ## A035209.P6135906639360111972

`∪[A216408(n+1), A356531(n+1)]`
-/

namespace A035209.P6135906639360111972
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216408 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356531 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A035209.P6135906639360111972

/-!
# A035210: Coefficients in expansion of Dirichlet series Product_p (1-(Kronecker(m,p)+1)*p^(-s)+Kronecker(m,p)*p^(-2s))^(-1) for m = 28.

The programs for A035210, the canonical program `A035210.P3312619667933355221` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A035210 has offset 1).

The definition of A035210 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A035210.P3312619667933355221

`∑{d}[1+n, A390615(#)]`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A035210

/-- `∑{d}[1+n, A390615(#)]` -/
def P3312619667933355221.Spec : Prop :=
  ∀ n, P3312619667933355221.a n = A035210 (n + 1)

theorem P3312619667933355221.correct : P3312619667933355221.Spec := by
  intro n
  simp only [A035210, Nat.add_sub_cancel]

end A035210

/-! ## A035210.P5518013098322979203

`A035189((n+1)/2^val(n+1, 2))`
-/

namespace A035210.P5518013098322979203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035189 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℚ))).toNat

end

end A035210.P5518013098322979203

namespace A035210

/-- `A035189((n+1)/2^val(n+1, 2))` -/
def P5518013098322979203.Spec : Prop :=
  ∀ n, P5518013098322979203.a n = A035210 (n + 1)

end A035210

/-! ## A035210.P13237901812642071536

`A035189(n+1)/Δ[A005187(n)]`
-/

namespace A035210.P13237901812642071536
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005187 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A035189 (n + 1) : ℚ) / (f1 (n + 1) - f1 n : ℚ)

end

end A035210.P13237901812642071536

namespace A035210

/-- `A035189(n+1)/Δ[A005187(n)]` -/
def P13237901812642071536.Spec : Prop :=
  ∀ n, P13237901812642071536.a n = (A035210 (n + 1) : ℚ)

end A035210

/-! ## A035210.P2258892436043871898

`A035189(n+1)/A001511(n+1)`
-/

namespace A035210.P2258892436043871898
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A035189 (n + 1) : ℚ) / (A001511 (n + 1) : ℚ)

end

end A035210.P2258892436043871898

namespace A035210

/-- `A035189(n+1)/A001511(n+1)` -/
def P2258892436043871898.Spec : Prop :=
  ∀ n, P2258892436043871898.a n = (A035210 (n + 1) : ℚ)

end A035210

/-! ## A035210.P12760472036906763534

`A035189(n+1)/(A007814(n+1)+1)`
-/

namespace A035210.P12760472036906763534
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A035189 (n + 1) : ℚ) / (A007814 (n + 1) + 1 : ℚ)

end

end A035210.P12760472036906763534

namespace A035210

/-- `A035189(n+1)/(A007814(n+1)+1)` -/
def P12760472036906763534.Spec : Prop :=
  ∀ n, P12760472036906763534.a n = (A035210 (n + 1) : ℚ)

end A035210

/-! ## A035210.P13419590041674995969

`∑{d}[n+1, A035189(#)*A154955((n+1)/#)]`
-/

namespace A035210.P13419590041674995969
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A035189 d * A154955 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A035210.P13419590041674995969

namespace A035210

/-- `∑{d}[n+1, A035189(#)*A154955((n+1)/#)]` -/
def P13419590041674995969.Spec : Prop :=
  ∀ n, P13419590041674995969.a n = A035210 (n + 1)

end A035210

/-! ## A035210.P18163897443520496190

`∑{d}[n+1, A059841(#-1)*A089509((n+1)/#)]`
-/

namespace A035210.P18163897443520496190
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A059841 (d - 1) * A089509 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A035210.P18163897443520496190

namespace A035210

/-- `∑{d}[n+1, A059841(#-1)*A089509((n+1)/#)]` -/
def P18163897443520496190.Spec : Prop :=
  ∀ n, P18163897443520496190.a n = A035210 (n + 1)

end A035210

/-! ## A035210.P16395020810289074669

`A035189(2*(n+1))-A035189(n+1)`
-/

namespace A035210.P16395020810289074669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035189 (2 * (n + 1)) - A035189 (n + 1)

end

end A035210.P16395020810289074669

namespace A035210

/-- `A035189(2*(n+1))-A035189(n+1)` -/
def P16395020810289074669.Spec : Prop :=
  ∀ n, P16395020810289074669.a n = A035210 (n + 1)

end A035210

/-!
# A035211: Coefficients in expansion of Dirichlet series Product_p (1-(Kronecker(m,p)+1)*p^(-s)+Kronecker(m,p)*p^(-2s))^(-1) for m = 29.

The programs for A035211, the canonical program `A035211.P5155710519321875222` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A035211 has offset 1).

The definition of A035211 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A035211.P5155710519321875222

`∑{d}[n+1, A011587(#)]`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A035211

/-- `∑{d}[n+1, A011587(#)]` -/
def P5155710519321875222.Spec : Prop :=
  ∀ n, P5155710519321875222.a n = A035211 (n + 1)

theorem P5155710519321875222.correct : P5155710519321875222.Spec := by
  intro n
  simp only [A035211, Nat.add_sub_cancel]

end A035211

/-! ## A035211.P10108737311813050665

`A352558(n+1)-A035171(A279625(n))`
-/

namespace A035211.P10108737311813050665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352558 (n + 1) - A035171 (A279625 n).toNat

end

end A035211.P10108737311813050665

namespace A035211

/-- `A352558(n+1)-A035171(A279625(n))` -/
def P10108737311813050665.Spec : Prop :=
  ∀ n, P10108737311813050665.a n = A035211 (n + 1)

end A035211

/-! ## A035211.P13438708670907220553

`and(∏{e}[n+1, #+1], A211557(A352558(n+1)!))`
-/

namespace A035211.P13438708670907220553
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land ((∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1) : ℕ) : ℤ) (A211557 (Nat.factorial (A352558 (n + 1)).toNat))

end

end A035211.P13438708670907220553

namespace A035211

/-- `and(∏{e}[n+1, #+1], A211557(A352558(n+1)!))` -/
def P13438708670907220553.Spec : Prop :=
  ∀ n, P13438708670907220553.a n = A035211 (n + 1)

end A035211

/-! ## A035211.P17220249589473974837

`and(A000005(n+1), A333769(A182181(n+1)))`
-/

namespace A035211.P17220249589473974837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A000005 (n + 1)) (A333769 (A182181 (n + 1)).toNat)

end

end A035211.P17220249589473974837

namespace A035211

/-- `and(A000005(n+1), A333769(A182181(n+1)))` -/
def P17220249589473974837.Spec : Prop :=
  ∀ n, P17220249589473974837.a n = A035211 (n + 1)

end A035211

/-! ## A035211.P2078461490755009207

`and(A000002(A319056(n+2)), A000005(n+1))`
-/

namespace A035211.P2078461490755009207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A000002 (A319056 (n + 2)).toNat) (A000005 (n + 1))

end

end A035211.P2078461490755009207

namespace A035211

/-- `and(A000002(A319056(n+2)), A000005(n+1))` -/
def P2078461490755009207.Spec : Prop :=
  ∀ n, P2078461490755009207.a n = A035211 (n + 1)

end A035211

/-!
# A035212: Coefficients in expansion of Dirichlet series Product_p (1-(Kronecker(m,p)+1)*p^(-s)+Kronecker(m,p)*p^(-2s))^(-1) for m = 30.

The programs for A035212, there is no canonical definition to state claims against.
-/

/-! ## A035212.P8086886450776055223

`A087787(A323695(A122777(n+1)²))`
-/

namespace A035212.P8086886450776055223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087787 (A323695 (A122777 (n + 1) ^ 2).toNat).toNat

end

end A035212.P8086886450776055223

/-! ## A035212.P4559926919521805654

`A143582(A214685(n+1))%3`
-/

namespace A035212.P4559926919521805654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A143582 (A214685 (n + 1)).toNat) 3

end

end A035212.P4559926919521805654

/-! ## A035212.P16439176282735851538

`A139063(A006530(2*(n+1)))%3`
-/

namespace A035212.P16439176282735851538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A139063 (A006530 (2 * (n + 1))).toNat) 3

end

end A035212.P16439176282735851538

/-! ## A035212.P6685613231278915400

`C(2, A057021(A355532(3*(n+1))))`
-/

namespace A035212.P6685613231278915400
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (A057021 (A355532 (3 * (n + 1))).toNat).toNat

end

end A035212.P6685613231278915400

/-! ## A035212.P2790707999940508666

`and(A159004(n+1), A366643(n+1))`
-/

namespace A035212.P2790707999940508666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A159004 (n + 1)) (A366643 (n + 1))

end

end A035212.P2790707999940508666

/-!
# A035213: Coefficients in expansion of Dirichlet series Product_p (1-(Kronecker(m,p)+1)*p^(-s)+Kronecker(m,p)*p^(-2s))^(-1) for m = 31.

The programs for A035213, there is no canonical definition to state claims against.
-/

/-! ## A035213.P1211685880118231988

`lcm(A000005(A257538(n+1)), A035146(n+1))`
-/

namespace A035213.P1211685880118231988
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A000005 (A257538 (n + 1)).toNat) (A035146 (n + 1))

end

end A035213.P1211685880118231988

/-! ## A035213.P17551718712176836631

`and(∏{e}[n+1, #+1], A074714(A006530(n+1)))`
-/

namespace A035213.P17551718712176836631
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land ((∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1) : ℕ) : ℤ) (A074714 (A006530 (n + 1)).toNat)

end

end A035213.P17551718712176836631

/-! ## A035213.P905244956637311765

`A000005(n+1)^A351906(A007732(n+1))`
-/

namespace A035213.P905244956637311765
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000005 (n + 1) : ℚ) ^ (A351906 (A007732 (n + 1)).toNat : ℤ)

end

end A035213.P905244956637311765

/-! ## A035213.P2127577337645354088

`A145679(A306693(n+1)+1)^n*A000005(n+1)`
-/

namespace A035213.P2127577337645354088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145679 (A306693 (n + 1) + 1).toNat ^ n * A000005 (n + 1)

end

end A035213.P2127577337645354088

/-! ## A035213.P6589342490947124434

`A000005(n+1)*A373851(A002843(n))`
-/

namespace A035213.P6589342490947124434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1) * A373851 (A002843 n).toNat

end

end A035213.P6589342490947124434

/-!
# A035214: 2 followed by a run of n 1's.

The programs for A035214, the canonical program `A035214.P16301326444238280714` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A035214 has offset 0).

The definition of A035214 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A035214.P4200713985070033183

`floor((3-cos(π*sqrt(8*n+1)))/2)`
-/

namespace A035214.P4200713985070033183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(3 - Real.cos (Real.pi * Real.sqrt (8 * n + 1 : ℝ))) / 2⌋

end

end A035214.P4200713985070033183

namespace A035214

/-- `floor((3-cos(π*sqrt(8*n+1)))/2)` -/
def P4200713985070033183.Spec : Prop :=
  ∀ n, P4200713985070033183.a n = A035214 n

end A035214

/-! ## A035214.P16301326444238280714

`A010054(n)+1`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A035214

/-- `A010054(n)+1` -/
def P16301326444238280714.Spec : Prop :=
  ∀ n, P16301326444238280714.a n = A035214 n

theorem P16301326444238280714.correct : P16301326444238280714.Spec := by
  intro n
  simp only [A035214]

end A035214

/-! ## A035214.P5580346189365829669

`T(n-1,k)!` with `a(0)=2`
-/

namespace A035214.P5580346189365829669
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  Nat.factorial (SequenceMachineLib.triUp a n)

end

end A035214.P5580346189365829669

namespace A035214

/-- `T(n-1,k)!` -/
def P5580346189365829669.Spec : Prop :=
  ∀ n, (P5580346189365829669.a n : ℤ) = A035214 n

end A035214

/-! ## A035214.P2087373099548356704

`T(n-2,k)!` with `a(0)=2, a(1)=2`
-/

namespace A035214.P2087373099548356704
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 2] fun n a =>
  Nat.factorial (SequenceMachineLib.triUp2 a n)

end

end A035214.P2087373099548356704

namespace A035214

/-- `T(n-2,k)!` -/
def P2087373099548356704.Spec : Prop :=
  ∀ n, (P2087373099548356704.a n : ℤ) = A035214 n

end A035214

/-! ## A035214.P3075568747415849248

`1+char[∑[n]]`
-/

namespace A035214.P3075568747415849248
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + (if ∃ j, f1 j = n then 1 else 0)

end

end A035214.P3075568747415849248

namespace A035214

/-- `1+char[∑[n]]` -/
def P3075568747415849248.Spec : Prop :=
  ∀ n, (P3075568747415849248.a n : ℤ) = A035214 n

end A035214

/-! ## A035214.P1235668657582889482

`ceil(cosh(char[∑[n]]))`
-/

namespace A035214.P1235668657582889482
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.cosh ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℝ)⌉

end

end A035214.P1235668657582889482

namespace A035214

/-- `ceil(cosh(char[∑[n]]))` -/
def P1235668657582889482.Spec : Prop :=
  ∀ n, P1235668657582889482.a n = A035214 n

end A035214

/-! ## A035214.P14145090517302073391

`round(cosh(char[∑[n]]))`
-/

namespace A035214.P14145090517302073391
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.cosh ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℝ))

end

end A035214.P14145090517302073391

namespace A035214

/-- `round(cosh(char[∑[n]]))` -/
def P14145090517302073391.Spec : Prop :=
  ∀ n, P14145090517302073391.a n = A035214 n

end A035214

/-! ## A035214.P8366259352270558889

`(2*char[∑[n]])!`
-/

namespace A035214.P8366259352270558889
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (2 * (if ∃ j, f1 j = n then 1 else 0))

end

end A035214.P8366259352270558889

namespace A035214

/-- `(2*char[∑[n]])!` -/
def P8366259352270558889.Spec : Prop :=
  ∀ n, (P8366259352270558889.a n : ℤ) = A035214 n

end A035214

/-! ## A035214.P1056605848623941567

`dr(or(10, char[∑[n]]))`
-/

namespace A035214.P1056605848623941567
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (Nat.lor 10 (if ∃ j, f1 j = n then 1 else 0) : ℤ)

end

end A035214.P1056605848623941567

namespace A035214

/-- `dr(or(10, char[∑[n]]))` -/
def P1056605848623941567.Spec : Prop :=
  ∀ n, (P1056605848623941567.a n : ℤ) = A035214 n

end A035214

/-! ## A035214.P14464313229138743783

`dr(xor(10, char[∑[n]]))`
-/

namespace A035214.P14464313229138743783
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (Nat.xor 10 (if ∃ j, f1 j = n then 1 else 0) : ℤ)

end

end A035214.P14464313229138743783

namespace A035214

/-- `dr(xor(10, char[∑[n]]))` -/
def P14464313229138743783.Spec : Prop :=
  ∀ n, (P14464313229138743783.a n : ℤ) = A035214 n

end A035214

/-! ## A035214.P13145783380902655626

`floor(exp(sin(char[∑[n]])))`
-/

namespace A035214.P13145783380902655626
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.exp (Real.sin ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℝ))⌋

end

end A035214.P13145783380902655626

namespace A035214

/-- `floor(exp(sin(char[∑[n]])))` -/
def P13145783380902655626.Spec : Prop :=
  ∀ n, P13145783380902655626.a n = A035214 n

end A035214

/-! ## A035214.P9793621773609138993

`floor(cosh(char[∑[n]])²)`
-/

namespace A035214.P9793621773609138993
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.cosh ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℝ) ^ 2⌋

end

end A035214.P9793621773609138993

namespace A035214

/-- `floor(cosh(char[∑[n]])²)` -/
def P9793621773609138993.Spec : Prop :=
  ∀ n, P9793621773609138993.a n = A035214 n

end A035214

/-! ## A035214.P4682848623797627232

`round(exp(sin(char[∑[n]])))`
-/

namespace A035214.P4682848623797627232
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.exp (Real.sin ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℝ)))

end

end A035214.P4682848623797627232

namespace A035214

/-- `round(exp(sin(char[∑[n]])))` -/
def P4682848623797627232.Spec : Prop :=
  ∀ n, P4682848623797627232.a n = A035214 n

end A035214

/-! ## A035214.P7763402090850319138

`floor(exp(atan(char[∑[n]])))`
-/

namespace A035214.P7763402090850319138
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.exp (Real.arctan ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℝ))⌋

end

end A035214.P7763402090850319138

namespace A035214

/-- `floor(exp(atan(char[∑[n]])))` -/
def P7763402090850319138.Spec : Prop :=
  ∀ n, P7763402090850319138.a n = A035214 n

end A035214

/-! ## A035214.P9732080984442753382

`round(exp(atan(char[∑[n]])))`
-/

namespace A035214.P9732080984442753382
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.exp (Real.arctan ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℝ)))

end

end A035214.P9732080984442753382

namespace A035214

/-- `round(exp(atan(char[∑[n]])))` -/
def P9732080984442753382.Spec : Prop :=
  ∀ n, P9732080984442753382.a n = A035214 n

end A035214

/-! ## A035214.P17912367344303760685

`floor(exp(tanh(char[∑[n]])))`
-/

namespace A035214.P17912367344303760685
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.exp (Real.tanh ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℝ))⌋

end

end A035214.P17912367344303760685

namespace A035214

/-- `floor(exp(tanh(char[∑[n]])))` -/
def P17912367344303760685.Spec : Prop :=
  ∀ n, P17912367344303760685.a n = A035214 n

end A035214

/-! ## A035214.P8694032330381967800

`round(exp(tanh(char[∑[n]])))`
-/

namespace A035214.P8694032330381967800
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.exp (Real.tanh ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℝ)))

end

end A035214.P8694032330381967800

namespace A035214

/-- `round(exp(tanh(char[∑[n]])))` -/
def P8694032330381967800.Spec : Prop :=
  ∀ n, P8694032330381967800.a n = A035214 n

end A035214

/-! ## A035214.P8164105015900384855

`ceil(acot(char[comp[∑[n]]]))`
-/

namespace A035214.P8164105015900384855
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
  ⌈SequenceMachineLib.acot ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℝ)⌉

end

end A035214.P8164105015900384855

namespace A035214

/-- `ceil(acot(char[comp[∑[n]]]))` -/
def P8164105015900384855.Spec : Prop :=
  ∀ n, P8164105015900384855.a n = A035214 n

end A035214

/-! ## A035214.P9245815862349200256

`round(acot(char[comp[∑[n]]]))`
-/

namespace A035214.P9245815862349200256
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
  SequenceMachineLib.roundAway (SequenceMachineLib.acot ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℝ))

end

end A035214.P9245815862349200256

namespace A035214

/-- `round(acot(char[comp[∑[n]]]))` -/
def P9245815862349200256.Spec : Prop :=
  ∀ n, P9245815862349200256.a n = A035214 n

end A035214

/-! ## A035214.P10671558717819376113

`floor(cosh(tan(char[∑[n]])))`
-/

namespace A035214.P10671558717819376113
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.cosh (Real.tan ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℝ))⌋

end

end A035214.P10671558717819376113

namespace A035214

/-- `floor(cosh(tan(char[∑[n]])))` -/
def P10671558717819376113.Spec : Prop :=
  ∀ n, P10671558717819376113.a n = A035214 n

end A035214

/-!
# A035215: Coefficients in expansion of Dirichlet series Product_p (1-(Kronecker(m,p)+1)*p^(-s)+Kronecker(m,p)*p^(-2s))^(-1) for m = 33.

The programs for A035215, the canonical program `A035215.P1944185472548381713` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A035215 has offset 1).

The definition of A035215 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A035215.P1944185472548381713

`∑{d}[1+n, A391502(#)]`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A035215

/-- `∑{d}[1+n, A391502(#)]` -/
def P1944185472548381713.Spec : Prop :=
  ∀ n, P1944185472548381713.a n = A035215 (n + 1)

theorem P1944185472548381713.correct : P1944185472548381713.Spec := by
  intro n
  simp only [A035215, Nat.add_sub_cancel]

end A035215

/-! ## A035215.P8141365788772642534

`A035157(n+1)*A136522(A002778(n+1))`
-/

namespace A035215.P8141365788772642534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035157 (n + 1) * A136522 (A002778 (n + 1)).toNat

end

end A035215.P8141365788772642534

namespace A035215

/-- `A035157(n+1)*A136522(A002778(n+1))` -/
def P8141365788772642534.Spec : Prop :=
  ∀ n, P8141365788772642534.a n = A035215 (n + 1)

end A035215

/-! ## A035215.P145177442431343690

`A035157(n+1)*A267525(A104014(n+1))`
-/

namespace A035215.P145177442431343690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035157 (n + 1) * A267525 (A104014 (n + 1)).toNat

end

end A035215.P145177442431343690

namespace A035215

/-- `A035157(n+1)*A267525(A104014(n+1))` -/
def P145177442431343690.Spec : Prop :=
  ∀ n, P145177442431343690.a n = A035215 (n + 1)

end A035215

/-! ## A035215.P12894666858582222998

`and(A035157(n+1), A349294(2*n+1))`
-/

namespace A035215.P12894666858582222998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A035157 (n + 1)) (A349294 (2 * n + 1))

end

end A035215.P12894666858582222998

namespace A035215

/-- `and(A035157(n+1), A349294(2*n+1))` -/
def P12894666858582222998.Spec : Prop :=
  ∀ n, P12894666858582222998.a n = A035215 (n + 1)

end A035215

/-! ## A035215.P3322059895829593623

`A035157(n+1)%A242104(A287001(n+1))`
-/

namespace A035215.P3322059895829593623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A035157 (n + 1)) (A242104 (A287001 (n + 1)).toNat)

end

end A035215.P3322059895829593623

namespace A035215

/-- `A035157(n+1)%A242104(A287001(n+1))` -/
def P3322059895829593623.Spec : Prop :=
  ∀ n, P3322059895829593623.a n = A035215 (n + 1)

end A035215

/-!
# A035216: Coefficients in expansion of Dirichlet series Product_p (1-(Kronecker(m,p)+1)*p^(-s)+Kronecker(m,p)*p^(-2s))^(-1) for m = 34.

The programs for A035216, there is no canonical definition to state claims against.
-/

/-! ## A035216.P14046244883489231097

`A175337(A228128(A107235(n)))+A035146(n+1)`
-/

namespace A035216.P14046244883489231097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175337 (A228128 (A107235 n).toNat).toNat + A035146 (n + 1)

end

end A035216.P14046244883489231097

/-! ## A035216.P8153887760819322420

`A083893(A185341(n+1))+A035146(n+1)`
-/

namespace A035216.P8153887760819322420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083893 (A185341 (n + 1)).toNat + A035146 (n + 1)

end

end A035216.P8153887760819322420

/-! ## A035216.P18311403504360953195

`A035221(A072087(n+1))`
-/

namespace A035216.P18311403504360953195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035221 (A072087 (n + 1)).toNat

end

end A035216.P18311403504360953195

/-! ## A035216.P10108726874394255167

`A035156(A166675(n+1))`
-/

namespace A035216.P10108726874394255167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035156 (A166675 (n + 1)).toNat

end

end A035216.P10108726874394255167

/-!
# A035217: Coefficients in expansion of Dirichlet series Product_p (1-(Kronecker(m,p)+1)*p^(-s)+Kronecker(m,p)*p^(-2s))^(-1) for m = 35.

The programs for A035217, there is no canonical definition to state claims against.
-/

/-! ## A035217.P7792692746095641794

`C(floor(n^(1/3)), A318458(n+1)+A234434(3*(n+2)))`
-/

namespace A035217.P7792692746095641794
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ⌊(n : ℝ) ^ ((1 : ℚ) / 3 : ℝ)⌋.toNat (A318458 (n + 1) + A234434 (3 * (n + 2))).toNat

end

end A035217.P7792692746095641794

/-! ## A035217.P2169663159244264515

`A001221(gcd(A002530(n), A078769(n)))`
-/

namespace A035217.P2169663159244264515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (Int.gcd (A002530 n) (A078769 n))

end

end A035217.P2169663159244264515

/-! ## A035217.P17559984697291769841

`A119270(A275490(n+2))%A040198(n)`
-/

namespace A035217.P17559984697291769841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A119270 (A275490 (n + 2)).toNat) (A040198 n)

end

end A035217.P17559984697291769841

/-! ## A035217.P8418119914030527113

`(A001511(A000048(n))+A000096(n))%3`
-/

namespace A035217.P8418119914030527113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001511 (A000048 n).toNat + A000096 n) 3

end

end A035217.P8418119914030527113

/-! ## A035217.P999141948646173957

`and(A136868(A323748(n+2)), A138107(n))`
-/

namespace A035217.P999141948646173957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A136868 (A323748 (n + 2)).toNat) (A138107 n)

end

end A035217.P999141948646173957

/-!
# A035218: Coefficients in expansion of Dirichlet series Product_p (1-(Kronecker(m,p)+1)*p^(-s)+Kronecker(m,p)*p^(-2s))^(-1) for m = 36.

The programs for A035218, the canonical program `A035218.P251444375763395184` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A035218 has offset 1).

The definition of A035218 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A035218.P14197947234963299366

`A279060(n+1)+A319995(n+1)`
-/

namespace A035218.P14197947234963299366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279060 (n + 1) + A319995 (n + 1)

end

end A035218.P14197947234963299366

namespace A035218

/-- `A279060(n+1)+A319995(n+1)` -/
def P14197947234963299366.Spec : Prop :=
  ∀ n, P14197947234963299366.a n = A035218 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14197947234963299366.correct : P14197947234963299366.Spec := by
  intro n
  simp only [A035218, Nat.add_sub_cancel, A035218.P14197947234963299366.a, A035218.P251444375763395184.f1, A035218.P251444375763395184.a, A232991, A232991.P9120970127003175138.a, A279060, A279060.P16013489652105091246.f1, A279060.P16013489652105091246.a, A319995, A319995.P426129462257340288.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A035218

/-! ## A035218.P7910380862743370989

`∑{d}[n+1, #²%3]/(val(n+1, 2)+1)`
-/

namespace A035218.P7910380862743370989
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n), d ^ 2 % 3 : ℕ) : ℚ) / (SequenceMachineLib.valuation (n + 1) 2 + 1 : ℚ)

end

end A035218.P7910380862743370989

namespace A035218

/-- `∑{d}[n+1, #²%3]/(val(n+1, 2)+1)` -/
def P7910380862743370989.Spec : Prop :=
  ∀ n, P7910380862743370989.a n = (A035218 (n + 1) : ℚ)

end A035218

/-! ## A035218.P16840446831758015931

`∑{d}[(n+1)/(2^val(n+1, 2)*3^val(n+1, 3)), #%2]`
-/

namespace A035218.P16840446831758015931
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (2 ^ SequenceMachineLib.valuation (n + 1) 2 * 3 ^ SequenceMachineLib.valuation (n + 1) 3 : ℚ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (SequenceMachineLib.roundAway (f1 n)).natAbs, d % 2

end

end A035218.P16840446831758015931

namespace A035218

/-- `∑{d}[(n+1)/(2^val(n+1, 2)*3^val(n+1, 3)), #%2]` -/
def P16840446831758015931.Spec : Prop :=
  ∀ n, (P16840446831758015931.a n : ℤ) = A035218 (n + 1)

end A035218

/-! ## A035218.P10106937684458133624

`∏{e}[n+1, #+1]/log2((2^(1+val(n+1, 2)))^(1+val(n+1, 3)))`
-/

namespace A035218.P10106937684458133624
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1) : ℕ) : ℝ) / Real.logb 2 ((2 ^ (1 + SequenceMachineLib.valuation (n + 1) 2)) ^ (1 + SequenceMachineLib.valuation (n + 1) 3) : ℝ)

end

end A035218.P10106937684458133624

namespace A035218

/-- `∏{e}[n+1, #+1]/log2((2^(1+val(n+1, 2)))^(1+val(n+1, 3)))` -/
def P10106937684458133624.Spec : Prop :=
  ∀ n, P10106937684458133624.a n = (A035218 (n + 1) : ℝ)

end A035218

/-! ## A035218.P4255779639662018457

`A320015(2*(n+1))`
-/

namespace A035218.P4255779639662018457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320015 (2 * (n + 1))

end

end A035218.P4255779639662018457

namespace A035218

/-- `A320015(2*(n+1))` -/
def P4255779639662018457.Spec : Prop :=
  ∀ n, P4255779639662018457.a n = A035218 (n + 1)

end A035218

/-! ## A035218.P17843570124499809456

`∑{d}[n+1, A354354(#)]`
-/

namespace A035218.P17843570124499809456
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A354354 d

end

end A035218.P17843570124499809456

namespace A035218

/-- `∑{d}[n+1, A354354(#)]` -/
def P17843570124499809456.Spec : Prop :=
  ∀ n, P17843570124499809456.a n = A035218 (n + 1)

end A035218

/-! ## A035218.P251444375763395184

`∑{d}[n+1, A232991(#-1)]`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A035218

/-- `∑{d}[n+1, A232991(#-1)]` -/
def P251444375763395184.Spec : Prop :=
  ∀ n, P251444375763395184.a n = A035218 (n + 1)

theorem P251444375763395184.correct : P251444375763395184.Spec := by
  intro n
  simp only [A035218, Nat.add_sub_cancel]

end A035218

/-! ## A035218.P9365452153533226266

`∑{d}[A064989(n+1), and(1, #)]`
-/

namespace A035218.P9365452153533226266
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064989 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, Nat.land 1 d

end

end A035218.P9365452153533226266

namespace A035218

/-- `∑{d}[A064989(n+1), and(1, #)]` -/
def P9365452153533226266.Spec : Prop :=
  ∀ n, (P9365452153533226266.a n : ℤ) = A035218 (n + 1)

end A035218

/-! ## A035218.P6993400481208836047

`A035191((n+1)/2^val(n+1, 2))`
-/

namespace A035218.P6993400481208836047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035191 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℚ))).toNat

end

end A035218.P6993400481208836047

namespace A035218

/-- `A035191((n+1)/2^val(n+1, 2))` -/
def P6993400481208836047.Spec : Prop :=
  ∀ n, P6993400481208836047.a n = A035218 (n + 1)

end A035218

/-! ## A035218.P4023419795072127043

`A001227((n+1)/3^val(n+1, 3))`
-/

namespace A035218.P4023419795072127043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001227 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (3 ^ SequenceMachineLib.valuation (n + 1) 3 : ℚ))).toNat

end

end A035218.P4023419795072127043

namespace A035218

/-- `A001227((n+1)/3^val(n+1, 3))` -/
def P4023419795072127043.Spec : Prop :=
  ∀ n, P4023419795072127043.a n = A035218 (n + 1)

end A035218

/-! ## A035218.P11748177106418426465

`A320107((n+1)/and(n+1, -(n+1)))`
-/

namespace A035218.P11748177106418426465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320107 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (Int.land (n + 1 : ℤ) (-(n + 1 : ℤ)) : ℚ))).toNat

end

end A035218.P11748177106418426465

namespace A035218

/-- `A320107((n+1)/and(n+1, -(n+1)))` -/
def P11748177106418426465.Spec : Prop :=
  ∀ n, P11748177106418426465.a n = A035218 (n + 1)

end A035218

/-! ## A035218.P5424429222103272668

`A000005(gcd((n+1)/3^val(n+1, 3), (n+1)/2^val(n+1, 2)))`
-/

namespace A035218.P5424429222103272668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (Int.gcd (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (3 ^ SequenceMachineLib.valuation (n + 1) 3 : ℚ))) (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℚ))))

end

end A035218.P5424429222103272668

namespace A035218

/-- `A000005(gcd((n+1)/3^val(n+1, 3), (n+1)/2^val(n+1, 2)))` -/
def P5424429222103272668.Spec : Prop :=
  ∀ n, P5424429222103272668.a n = A035218 (n + 1)

end A035218

/-! ## A035218.P14881694148069114586

`A366441(A126760(n+1))`
-/

namespace A035218.P14881694148069114586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366441 (A126760 (n + 1)).toNat

end

end A035218.P14881694148069114586

namespace A035218

/-- `A366441(A126760(n+1))` -/
def P14881694148069114586.Spec : Prop :=
  ∀ n, P14881694148069114586.a n = A035218 (n + 1)

end A035218

/-! ## A035218.P14394989328393418176

`A320015(n+1)+A232991(n)`
-/

namespace A035218.P14394989328393418176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320015 (n + 1) + A232991 n

end

end A035218.P14394989328393418176

namespace A035218

/-- `A320015(n+1)+A232991(n)` -/
def P14394989328393418176.Spec : Prop :=
  ∀ n, P14394989328393418176.a n = A035218 (n + 1)

end A035218

/-! ## A035218.P14378966098447584298

`A354354(n+1)+A320015(n+1)`
-/

namespace A035218.P14378966098447584298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354354 (n + 1) + A320015 (n + 1)

end

end A035218.P14378966098447584298

namespace A035218

/-- `A354354(n+1)+A320015(n+1)` -/
def P14378966098447584298.Spec : Prop :=
  ∀ n, P14378966098447584298.a n = A035218 (n + 1)

end A035218

/-! ## A035218.P4361903453578628020

`A035191(n+1)/A001511(n+1)`
-/

namespace A035218.P4361903453578628020
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A035191 (n + 1) : ℚ) / (A001511 (n + 1) : ℚ)

end

end A035218.P4361903453578628020

namespace A035218

/-- `A035191(n+1)/A001511(n+1)` -/
def P4361903453578628020.Spec : Prop :=
  ∀ n, P4361903453578628020.a n = (A035218 (n + 1) : ℚ)

end A035218

/-! ## A035218.P1170193898078932795

`A001227(n+1)/A051064(n+1)`
-/

namespace A035218.P1170193898078932795
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001227 (n + 1) : ℚ) / (A051064 (n + 1) : ℚ)

end

end A035218.P1170193898078932795

namespace A035218

/-- `A001227(n+1)/A051064(n+1)` -/
def P1170193898078932795.Spec : Prop :=
  ∀ n, P1170193898078932795.a n = (A035218 (n + 1) : ℚ)

end A035218

/-! ## A035218.P10718217492678304639

`A000005(n+1)/A072078(n+1)`
-/

namespace A035218.P10718217492678304639
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000005 (n + 1) : ℚ) / (A072078 (n + 1) : ℚ)

end

end A035218.P10718217492678304639

namespace A035218

/-- `A000005(n+1)/A072078(n+1)` -/
def P10718217492678304639.Spec : Prop :=
  ∀ n, P10718217492678304639.a n = (A035218 (n + 1) : ℚ)

end A035218

/-! ## A035218.P6139779264393988199

`A245579(n+1)/A364222(n+1)`
-/

namespace A035218.P6139779264393988199
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A245579 (n + 1) : ℚ) / (A364222 (n + 1) : ℚ)

end

end A035218.P6139779264393988199

namespace A035218

/-- `A245579(n+1)/A364222(n+1)` -/
def P6139779264393988199.Spec : Prop :=
  ∀ n, P6139779264393988199.a n = (A035218 (n + 1) : ℚ)

end A035218

/-! ## A035218.P6531933510102259906

`A365210(n+1)/A382488(n+1)`
-/

namespace A035218.P6531933510102259906
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A365210 (n + 1) : ℚ) / (A382488 (n + 1) : ℚ)

end

end A035218.P6531933510102259906

namespace A035218

/-- `A365210(n+1)/A382488(n+1)` -/
def P6531933510102259906.Spec : Prop :=
  ∀ n, P6531933510102259906.a n = (A035218 (n + 1) : ℚ)

end A035218

/-!
# A035219: Coefficients in expansion of Dirichlet series Product_p (1-(Kronecker(m,p)+1)*p^(-s)+Kronecker(m,p)*p^(-2s))^(-1) for m = 37.

The programs for A035219, there is no canonical definition to state claims against.
-/

/-! ## A035219.P16050116331703196556

`∑{d}[1+n, A011589(#)]`
-/

namespace A035219.P16050116331703196556
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A011589 d

end

end A035219.P16050116331703196556

/-! ## A035219.P12741377697380182850

`A327785(Δ[A000292(n+36)]+n+1)`
-/

namespace A035219.P12741377697380182850
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000292 (n + 36)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327785 (f1 (n + 1) - f1 n + (n : ℤ) + 1).toNat

end

end A035219.P12741377697380182850

/-! ## A035219.P9080625083576153140

`A338690(lcm(A123352(n), A332818(n+1)))`
-/

namespace A035219.P9080625083576153140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338690 (Int.lcm (A123352 n) (A332818 (n + 1)))

end

end A035219.P9080625083576153140

/-! ## A035219.P13267101941302129200

`A035171(A257538(n+1))`
-/

namespace A035219.P13267101941302129200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035171 (A257538 (n + 1)).toNat

end

end A035219.P13267101941302129200

/-! ## A035219.P8631109141107004134

`and(A113652(A332818(n+1)), A329559(3*n+1))`
-/

namespace A035219.P8631109141107004134
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A113652 (A332818 (n + 1)).toNat) (A329559 (3 * n + 1))

end

end A035219.P8631109141107004134

/-!
# A035220: Coefficients in expansion of Dirichlet series Product_p (1-(Kronecker(m,p)+1)*p^(-s)+Kronecker(m,p)*p^(-2s))^(-1) for m = 38.

The programs for A035220, there is no canonical definition to state claims against.
-/

/-! ## A035220.P1372650982320664

`A035147(A162742(n+1)%A139539(n+4))`
-/

namespace A035220.P1372650982320664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035147 (Int.tmod (A162742 (n + 1)) (A139539 (n + 4))).toNat

end

end A035220.P1372650982320664

/-! ## A035220.P699806979264034323

`A292323(and(A292377(2*(n+1)), A292538(n+2)))`
-/

namespace A035220.P699806979264034323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292323 (Int.land (A292377 (2 * (n + 1))) (A292538 (n + 2))).toNat

end

end A035220.P699806979264034323

/-! ## A035220.P3656648708077619827

`A292323(A292377(n+1)%A139539(2*n+1))`
-/

namespace A035220.P3656648708077619827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292323 (Int.tmod (A292377 (n + 1)) (A139539 (2 * n + 1))).toNat

end

end A035220.P3656648708077619827

/-!
# A035221: Coefficients in expansion of Dirichlet series Product_p (1-(Kronecker(m,p)+1)*p^(-s)+Kronecker(m,p)*p^(-2s))^(-1) for m = 39.

The programs for A035221, there is no canonical definition to state claims against.
-/

/-! ## A035221.P13842993869417581138

`A192006(A297002(n+1)^A215561(n))`
-/

namespace A035221.P13842993869417581138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192006 (SequenceMachineLib.roundAway ((A297002 (n + 1) : ℚ) ^ (A215561 n : ℤ))).toNat

end

end A035221.P13842993869417581138

/-! ## A035221.P11914116790262754806

`A035189(A355732(n+1))`
-/

namespace A035221.P11914116790262754806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035189 (A355732 (n + 1)).toNat

end

end A035221.P11914116790262754806

/-! ## A035221.P11367470079199837785

`A035181(3*A325709(n+1))`
-/

namespace A035221.P11367470079199837785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035181 (3 * A325709 (n + 1)).toNat

end

end A035221.P11367470079199837785

/-! ## A035221.P10461773156478046180

`A332288(3*(n+1))*A363622(A362258(2*n+3))`
-/

namespace A035221.P10461773156478046180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332288 (3 * (n + 1)) * A363622 (A362258 (2 * n + 3)).toNat

end

end A035221.P10461773156478046180

/-!
# A035222: Number of squares that appear as substrings in n.

The programs for A035222, there is no canonical definition to state claims against.
-/

/-! ## A035222.P4373273888487025899

`A216577(A008554(n+1))+A059995(n)`
-/

namespace A035222.P4373273888487025899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216577 (A008554 (n + 1)).toNat + A059995 n

end

end A035222.P4373273888487025899

/-! ## A035222.P4244140735469653002

`A000120(A317641(n)+A059995(n)^A003052(n+1))`
-/

namespace A035222.P4244140735469653002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (SequenceMachineLib.roundAway ((A317641 n : ℚ) + (A059995 n : ℚ) ^ (A003052 (n + 1) : ℤ))).toNat

end

end A035222.P4244140735469653002

/-! ## A035222.P12641952962804323746

`∑{digits}[n, 10^#]%9-A010059(A174915(3*n+4))`
-/

namespace A035222.P12641952962804323746
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => 10 ^ x).sum % 9 : ℕ) : ℤ) - A010059 (A174915 (3 * n + 4)).toNat

end

end A035222.P12641952962804323746

/-! ## A035222.P5900415397589919782

`A062893(C(A062890(n), A062869(n+1)²)+n)`
-/

namespace A035222.P5900415397589919782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062893 (Nat.choose (A062890 n).toNat (A062869 (n + 1) ^ 2).toNat + n)

end

end A035222.P5900415397589919782

/-! ## A035222.P4138510253612292558

`A216577(n)+A090173(3^floor(n/2))`
-/

namespace A035222.P4138510253612292558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216577 n + A090173 (SequenceMachineLib.roundAway ((3 : ℚ) ^ (⌊(n : ℚ) / 2⌋ : ℤ))).toNat

end

end A035222.P4138510253612292558

/-!
# A035223: Coefficients in expansion of Dirichlet series Product_p (1-(Kronecker(m,p)+1)*p^(-s)+Kronecker(m,p)*p^(-2s))^(-1) for m = 41.

The programs for A035223, there is no canonical definition to state claims against.
-/

/-! ## A035223.P6295386181843161368

`∑{d}[1+n, A011590(#)]`
-/

namespace A035223.P6295386181843161368
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A011590 d

end

end A035223.P6295386181843161368

/-! ## A035223.P18147010694367880938

`A035171(A324900(n+1))`
-/

namespace A035223.P18147010694367880938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035171 (A324900 (n + 1)).toNat

end

end A035223.P18147010694367880938

/-! ## A035223.P11813899941644887394

`A035151(n+1)*A035155(A113175(n+1))`
-/

namespace A035223.P11813899941644887394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035151 (n + 1) * A035155 (A113175 (n + 1)).toNat

end

end A035223.P11813899941644887394

/-! ## A035223.P12271598051768779272

`A035170(A113176(n+1))*A035184(n+1)`
-/

namespace A035223.P12271598051768779272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035170 (A113176 (n + 1)).toNat * A035184 (n + 1)

end

end A035223.P12271598051768779272

/-! ## A035223.P2758330302026159053

`A035159(n+1)*A144612(A051000(n+1))`
-/

namespace A035223.P2758330302026159053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035159 (n + 1) * A144612 (A051000 (n + 1)).toNat

end

end A035223.P2758330302026159053

/-!
# A035224: Coefficients in expansion of Dirichlet series Product_p (1-(Kronecker(m,p)+1)*p^(-s) + Kronecker(m,p)*p^(-2s))^(-1) for m = 42.

The programs for A035224, there is no canonical definition to state claims against.
-/

/-! ## A035224.P3112489310375615840

`A328870(2*A065330(n+1))%3`
-/

namespace A035224.P3112489310375615840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A328870 (2 * A065330 (n + 1)).toNat) 3

end

end A035224.P3112489310375615840

/-! ## A035224.P1814999447688192330

`A067471(A065330(n+1))%7`
-/

namespace A035224.P1814999447688192330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A067471 (A065330 (n + 1)).toNat) 7

end

end A035224.P1814999447688192330

/-! ## A035224.P15659605858039403544

`A067471(A140215(n+1))%7`
-/

namespace A035224.P15659605858039403544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A067471 (A140215 (n + 1)).toNat) 7

end

end A035224.P15659605858039403544

/-! ## A035224.P3863390623312689477

`A129680(or(17, A252735(n+1)!))`
-/

namespace A035224.P3863390623312689477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129680 (Nat.lor 17 (Nat.factorial (A252735 (n + 1)).toNat))

end

end A035224.P3863390623312689477

/-! ## A035224.P3212841942673963140

`A209302(A006530(n+1)^3)%3`
-/

namespace A035224.P3212841942673963140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A209302 (A006530 (n + 1) ^ 3).toNat) 3

end

end A035224.P3212841942673963140

/-!
# A035225: Coefficients in expansion of Dirichlet series Product_p (1-(Kronecker(m,p)+1)*p^(-s) + Kronecker(m,p)*p^(-2s))^(-1) for m = 43.

The programs for A035225, there is no canonical definition to state claims against.
-/

/-! ## A035225.P11069071821150617421

`A035193(A297002(n+1))*A168046(A124496(n+1))`
-/

namespace A035225.P11069071821150617421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035193 (A297002 (n + 1)).toNat * A168046 (A124496 (n + 1)).toNat

end

end A035225.P11069071821150617421

/-! ## A035225.P7881964358982442435

`A035193(A297002(n+1))*A132138(A034461(n+1)!)`
-/

namespace A035225.P7881964358982442435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035193 (A297002 (n + 1)).toNat * A132138 (Nat.factorial (A034461 (n + 1)).toNat)

end

end A035225.P7881964358982442435

/-! ## A035225.P16708613813387398285

`A035193(A297002(n+1)%A095811(n+1))`
-/

namespace A035225.P16708613813387398285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035193 (Int.tmod (A297002 (n + 1)) (A095811 (n + 1))).toNat

end

end A035225.P16708613813387398285

/-! ## A035225.P12750075901529030779

`A035179(A325709(n+1))`
-/

namespace A035225.P12750075901529030779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035179 (A325709 (n + 1)).toNat

end

end A035225.P12750075901529030779

/-!
# A035226: Coefficients in expansion of Dirichlet series Product_p (1-(Kronecker(m,p)+1)*p^(-s) + Kronecker(m,p)*p^(-2s))^(-1) for m = 44.

The programs for A035226, there is no canonical definition to state claims against.
-/

/-! ## A035226.P3974850058568781733

`A035193(A000265(1+n))`
-/

namespace A035226.P3974850058568781733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035193 (A000265 (1 + n)).toNat

end

end A035226.P3974850058568781733

/-! ## A035226.P1475659837655804617

`∑{d}[n+1, A019590(#)*A035193((n+1)/#)]`
-/

namespace A035226.P1475659837655804617
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A019590 d * A035193 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A035226.P1475659837655804617

/-! ## A035226.P14902838769392136716

`A035193(2*(n+1))+A035193(n+1)`
-/

namespace A035226.P14902838769392136716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035193 (2 * (n + 1)) + A035193 (n + 1)

end

end A035226.P14902838769392136716

/-! ## A035226.P457638596431500572

`A318370(A335422(n+1))`
-/

namespace A035226.P457638596431500572
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318370 (A335422 (n + 1)).toNat

end

end A035226.P457638596431500572

/-! ## A035226.P6492095475767676498

`A071412(A122155(A089977(A030101(n+1))))`
-/

namespace A035226.P6492095475767676498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071412 (A122155 (A089977 (A030101 (n + 1)).toNat).toNat).toNat

end

end A035226.P6492095475767676498

/-!
# A035227: Coefficients in expansion of Dirichlet series Product_p (1-(Kronecker(m,p)+1)*p^(-s)+Kronecker(m,p)*p^(-2s))^(-1) for m = 45.

The programs for A035227, the canonical program `A035227.P640464248439587958` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A035227 has offset 1).

The definition of A035227 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A035227.P238725771928322337

`A035187((n+1)/3^val(n+1, 3))`
-/

namespace A035227.P238725771928322337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035187 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (3 ^ SequenceMachineLib.valuation (n + 1) 3 : ℚ))).toNat

end

end A035227.P238725771928322337

namespace A035227

/-- `A035187((n+1)/3^val(n+1, 3))` -/
def P238725771928322337.Spec : Prop :=
  ∀ n, P238725771928322337.a n = A035227 (n + 1)

end A035227

/-! ## A035227.P640464248439587958

`∑{d}[n+1, A035187(#)*A154272((n+1)/#)]`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A035227

/-- `∑{d}[n+1, A035187(#)*A154272((n+1)/#)]` -/
def P640464248439587958.Spec : Prop :=
  ∀ n, P640464248439587958.a n = A035227 (n + 1)

theorem P640464248439587958.correct : P640464248439587958.Spec := by
  intro n
  simp only [A035227, Nat.add_sub_cancel]

end A035227

/-! ## A035227.P2458479710180244540

`∑{d}[n+1, A087781(#)*A145377((n+1)/#)]`
-/

namespace A035227.P2458479710180244540
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A087781 d * A145377 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A035227.P2458479710180244540

namespace A035227

/-- `∑{d}[n+1, A087781(#)*A145377((n+1)/#)]` -/
def P2458479710180244540.Spec : Prop :=
  ∀ n, P2458479710180244540.a n = A035227 (n + 1)

end A035227

/-! ## A035227.P12642271637189538697

`A035202(A357872(n+1))`
-/

namespace A035227.P12642271637189538697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035202 (A357872 (n + 1)).toNat

end

end A035227.P12642271637189538697

namespace A035227

/-- `A035202(A357872(n+1))` -/
def P12642271637189538697.Spec : Prop :=
  ∀ n, P12642271637189538697.a n = A035227 (n + 1)

end A035227

/-! ## A035227.P12025402412127888869

`A035187(3*(n+1))+A035187(n+1)`
-/

namespace A035227.P12025402412127888869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035187 (3 * (n + 1)) + A035187 (n + 1)

end

end A035227.P12025402412127888869

namespace A035227

/-- `A035187(3*(n+1))+A035187(n+1)` -/
def P12025402412127888869.Spec : Prop :=
  ∀ n, P12025402412127888869.a n = A035227 (n + 1)

end A035227

/-! ## A035227.P12669201247953889211

`A035202(A064614(n+1))`
-/

namespace A035227.P12669201247953889211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035202 (A064614 (n + 1)).toNat

end

end A035227.P12669201247953889211

namespace A035227

/-- `A035202(A064614(n+1))` -/
def P12669201247953889211.Spec : Prop :=
  ∀ n, P12669201247953889211.a n = A035227 (n + 1)

end A035227

/-!
# A035228: Coefficients in expansion of Dirichlet series Product_p (1-(Kronecker(m,p)+1)*p^(-s)+Kronecker(m,p)*p^(-2s))^(-1) for m = 46.

The programs for A035228, there is no canonical definition to state claims against.
-/

/-! ## A035228.P10460192677091753002

`C(A175242(n+1), A074206(A204984(n+1)))`
-/

namespace A035228.P10460192677091753002
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A175242 (n + 1)).toNat (A074206 (A204984 (n + 1)).toNat).toNat

end

end A035228.P10460192677091753002

/-! ## A035228.P16165867954831237970

`A384230(lcm(4, n+1))`
-/

namespace A035228.P16165867954831237970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384230 (Nat.lcm 4 (n + 1))

end

end A035228.P16165867954831237970

/-! ## A035228.P6864914681356878985

`A384230(4*(n+1))`
-/

namespace A035228.P6864914681356878985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384230 (4 * (n + 1))

end

end A035228.P6864914681356878985

/-! ## A035228.P4272712598559767473

`A035202(A166706(n+1))`
-/

namespace A035228.P4272712598559767473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035202 (A166706 (n + 1)).toNat

end

end A035228.P4272712598559767473

/-! ## A035228.P2584669212665305232

`A035215(A166655(n+1))`
-/

namespace A035228.P2584669212665305232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035215 (A166655 (n + 1)).toNat

end

end A035228.P2584669212665305232

/-!
# A035229: Coefficients in expansion of Dirichlet series Product_p (1-(Kronecker(m,p)+1)*p^(-s) + Kronecker(m,p)*p^(-2s))^(-1) for m = 47.

The programs for A035229, there is no canonical definition to state claims against.
-/

/-! ## A035229.P5080806976856665425

`and(∏{e}[n+1, #+1], A038712(A306360(n+1)))`
-/

namespace A035229.P5080806976856665425
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land ((∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1) : ℕ) : ℤ) (A038712 (A306360 (n + 1)).toNat)

end

end A035229.P5080806976856665425

/-! ## A035229.P474493548451248218

`and(∏{e}[n+1, #+1], A034961(A085957(n+5)))`
-/

namespace A035229.P474493548451248218
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land ((∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1) : ℕ) : ℤ) (A034961 (A085957 (n + 5)).toNat)

end

end A035229.P474493548451248218

/-! ## A035229.P10108200358220191871

`and(A000005(n+1), A102732(A236914(n+1)))`
-/

namespace A035229.P10108200358220191871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A000005 (n + 1)) (A102732 (A236914 (n + 1)).toNat)

end

end A035229.P10108200358220191871

/-! ## A035229.P14066656286001250141

`and(A000005(n+1), A038712(A306360(n+1)))`
-/

namespace A035229.P14066656286001250141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A000005 (n + 1)) (A038712 (A306360 (n + 1)).toNat)

end

end A035229.P14066656286001250141

/-! ## A035229.P9677485972136235969

`and(A001511(A306360(n+1)), A084302(n+1))`
-/

namespace A035229.P9677485972136235969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A001511 (A306360 (n + 1)).toNat) (A084302 (n + 1))

end

end A035229.P9677485972136235969

/-!
# A035230: Fourier coefficients of T_0.

The programs for A035230, there is no canonical definition to state claims against.
-/

/-! ## A035230.P6686441869476369724

`(1-n)*A289063(n)`
-/

namespace A035230.P6686441869476369724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - (n : ℤ)) * A289063 n

end

end A035230.P6686441869476369724

/-!
# A035231: Indices of the nonzero terms in expansion of Dirichlet series Product_p (1-(Kronecker(m,p)+1)*p^(-s)+Kronecker(m,p)*p^(-2s))^(-1) for m= -46.

The programs for A035231, there is no canonical definition to state claims against.
-/

/-! ## A035231.P15140200490345093301

`lt[0, A035144(n+1)]+1`
-/

namespace A035231.P15140200490345093301
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035144 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A035231.P15140200490345093301

/-! ## A035231.P12745469561055926653

`lt[1, lcm(a(A035144(n))-1, n)]` with `a(0)=1, a(1)=3`
-/

namespace A035231.P12745469561055926653
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n f2 =>
  Int.lcm ((f2 (A035144 n).toNat : ℤ) - 1) (n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A035231.P12745469561055926653

/-! ## A035231.P2119836887011792783

`eq[1, A000009(a(A035144(n)))]` with `a(0)=3, a(1)=1`
-/

namespace A035231.P2119836887011792783
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [3, 1] fun n f2 =>
  A000009 (f2 (A035144 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035231.P2119836887011792783

/-! ## A035231.P15400900091873750976

`eq[1, A000010(a(A035144(n)))]` with `a(0)=3, a(1)=1`
-/

namespace A035231.P15400900091873750976
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [3, 1] fun n f2 =>
  A000010 (f2 (A035144 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035231.P15400900091873750976

/-! ## A035231.P9674171747787331681

`eq[1, A000045(a(A035144(n)))]` with `a(0)=3, a(1)=1`
-/

namespace A035231.P9674171747787331681
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [3, 1] fun n f2 =>
  A000045 (f2 (A035144 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035231.P9674171747787331681

/-! ## A035231.P5215536696509094719

`eq[1, A000119(a(A035144(n)))]` with `a(0)=3, a(1)=1`
-/

namespace A035231.P5215536696509094719
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [3, 1] fun n f2 =>
  A000119 (f2 (A035144 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035231.P5215536696509094719

/-! ## A035231.P18331687871432765924

`eq[1, A000120(a(A035144(n)))]` with `a(0)=3, a(1)=1`
-/

namespace A035231.P18331687871432765924
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [3, 1] fun n f2 =>
  A000120 (f2 (A035144 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035231.P18331687871432765924

/-! ## A035231.P5369963324321433081

`eq[1, A001176(a(A035144(n)))]` with `a(0)=3, a(1)=1`
-/

namespace A035231.P5369963324321433081
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [3, 1] fun n f2 =>
  A001176 (f2 (A035144 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035231.P5369963324321433081

/-! ## A035231.P8799306294679491777

`eq[1, A002260(a(A035144(n)))]` with `a(0)=3, a(1)=1`
-/

namespace A035231.P8799306294679491777
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [3, 1] fun n f2 =>
  A002260 (f2 (A035144 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035231.P8799306294679491777

/-! ## A035231.P383924197076470900

`eq[1, A002325(a(A035144(n)))]` with `a(0)=3, a(1)=1`
-/

namespace A035231.P383924197076470900
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [3, 1] fun n f2 =>
  A002325 (f2 (A035144 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035231.P383924197076470900

/-! ## A035231.P12849894687636854439

`eq[1, A007318(a(A035144(n)))]` with `a(0)=4, a(1)=1`
-/

namespace A035231.P12849894687636854439
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [4, 1] fun n f2 =>
  A007318 (f2 (A035144 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035231.P12849894687636854439

/-! ## A035231.P7065360394235165423

`eq[1, A014963(a(A035144(n)))!]` with `a(0)=3, a(1)=1`
-/

namespace A035231.P7065360394235165423
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.rec [3, 1] fun n f2 =>
  Nat.factorial (A014963 (f2 (A035144 n).toNat)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A035231.P7065360394235165423

/-!
# A035232: Number of substrings of n which are primes (counted with multiplicity).

The programs for A035232, there is no canonical definition to state claims against.
-/

/-! ## A035232.P16596831776079140334

`A001055(A194436(2*(n+1)))*A039995(n+1)`
-/

namespace A035232.P16596831776079140334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001055 (A194436 (2 * (n + 1))).toNat * A039995 (n + 1)

end

end A035232.P16596831776079140334

/-! ## A035232.P11626059392379391631

`A039997(n+1)+val(A268236(2*(n+2))+1, 2)`
-/

namespace A035232.P11626059392379391631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039997 (n + 1) + (SequenceMachineLib.valuation (A268236 (2 * (n + 2)) + 1).toNat 2 : ℤ)

end

end A035232.P11626059392379391631

/-! ## A035232.P3970050924663185705

`A039997(n+1)+A025469(A108392(n))`
-/

namespace A035232.P3970050924663185705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039997 (n + 1) + A025469 (A108392 n).toNat

end

end A035232.P3970050924663185705

/-! ## A035232.P8509620497567229826

`A039997(n+1)*A375736(A166527(2*n+1))`
-/

namespace A035232.P8509620497567229826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039997 (n + 1) * A375736 (A166527 (2 * n + 1)).toNat

end

end A035232.P8509620497567229826

/-! ## A035232.P17549263709410597850

`A193095(A269303(n+1)+A000010(n+3))+A039997(n+1)`
-/

namespace A035232.P17549263709410597850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193095 (A269303 (n + 1) + A000010 (n + 3)).toNat + A039997 (n + 1)

end

end A035232.P17549263709410597850

/-!
# A035233: Indices of the nonzero terms in expansion of Dirichlet series Product_p (1-(Kronecker(m,p)+1)*p^(-s)+Kronecker(m,p)*p^(-2s))^(-1) for m= -43.

The programs for A035233, there is no canonical definition to state claims against.
-/

/-! ## A035233.P487893476516160797

`lt[1, A138811(n)]`
-/

namespace A035233.P487893476516160797
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138811 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A035233.P487893476516160797

/-! ## A035233.P222454869488148382

`eq[0, A010815(A138811(n)²)]`
-/

namespace A035233.P222454869488148382
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010815 (A138811 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035233.P222454869488148382

/-! ## A035233.P1873603706356495626

`eq[0, A121373(A138811(n)²)]`
-/

namespace A035233.P1873603706356495626
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121373 (A138811 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035233.P1873603706356495626

/-! ## A035233.P16660649425028393408

`eq[2, A040001(A138811(n)²)]`
-/

namespace A035233.P16660649425028393408
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040001 (A138811 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035233.P16660649425028393408

/-! ## A035233.P16432656312854438037

`eq[2, A134451(A138811(n)²)]`
-/

namespace A035233.P16432656312854438037
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134451 (A138811 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035233.P16432656312854438037

/-! ## A035233.P4965077368344918163

`eq[3, A261922(A138811(n)²)]`
-/

namespace A035233.P4965077368344918163
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261922 (A138811 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035233.P4965077368344918163

/-! ## A035233.P1178964854788556523

`eq[10, A010130(A138811(n)²)]`
-/

namespace A035233.P1178964854788556523
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010130 (A138811 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035233.P1178964854788556523

/-! ## A035233.P7125864056793525217

`eq[1, A054868(A054868(n)*A138811(n))]`
-/

namespace A035233.P7125864056793525217
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054868 (A054868 n * A138811 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035233.P7125864056793525217

/-! ## A035233.P17771526118288734628

`eq[2, A040001(A040001(n)*A138811(n))]`
-/

namespace A035233.P17771526118288734628
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040001 (A040001 n * A138811 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035233.P17771526118288734628

/-! ## A035233.P567439529406253409

`eq[A134451(2*n), A134451(A138811(n))]`
-/

namespace A035233.P567439529406253409
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134451 (2 * n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134451 (A138811 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A035233.P567439529406253409

/-! ## A035233.P4407980814278046984

`eq[A000007(n), A000007(A138811(n))]`
-/

namespace A035233.P4407980814278046984
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 (A138811 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A035233.P4407980814278046984

/-! ## A035233.P8064900235950948566

`lt[1, A033755(4*n)]`
-/

namespace A035233.P8064900235950948566
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033755 (4 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A035233.P8064900235950948566

/-! ## A035233.P15317181173690347309

`eq[2, A040001(n*A138811(n))]`
-/

namespace A035233.P15317181173690347309
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040001 ((n : ℤ) * A138811 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035233.P15317181173690347309

/-! ## A035233.P7790266025450972338

`eq[2, A134451(n*A138811(n))]`
-/

namespace A035233.P7790266025450972338
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134451 ((n : ℤ) * A138811 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035233.P7790266025450972338

/-! ## A035233.P17639645629360475165

`eq[2, A020639(A138811(n)!)]`
-/

namespace A035233.P17639645629360475165
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (Nat.factorial (A138811 n).toNat)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035233.P17639645629360475165

/-!
# A035234: Indices of the nonzero terms in expansion of Dirichlet series Product_p (1-(Kronecker(m,p)+1)*p^(-s)+Kronecker(m,p)*p^(-2s))^(-1) for m= -37.

The programs for A035234, there is no canonical definition to state claims against.
-/

/-! ## A035234.P14925911449042890909

`lt[0, A035153(n+1)]+1`
-/

namespace A035234.P14925911449042890909
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035153 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A035234.P14925911449042890909

/-! ## A035234.P14712681449797507848

`lt[acot(n), A035153(A028310(n))]`
-/

namespace A035234.P14712681449797507848
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.acot (n : ℝ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035153 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℝ)) n

end

end A035234.P14712681449797507848

/-! ## A035234.P14876106931430622237

`lt[1, A004277(n)*A035153(A028310(n))]`
-/

namespace A035234.P14876106931430622237
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 n * A035153 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A035234.P14876106931430622237

/-! ## A035234.P12524478931545524608

`lt[1, A035153(A028310(n))*A278222(n)]`
-/

namespace A035234.P12524478931545524608
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035153 (A028310 n).toNat * A278222 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A035234.P12524478931545524608

/-! ## A035234.P2100534873270084191

`lt[A053186(n), A053186(A216765(3*n+2))]`
-/

namespace A035234.P2100534873270084191
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053186 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053186 (A216765 (3 * n + 2)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A035234.P2100534873270084191

/-!
# A035235: Indices of the nonzero terms in expansion of Dirichlet series Product_p (1-(Kronecker(m,p)+1)*p^(-s)+Kronecker(m,p)*p^(-2s))^(-1) for m= -31.

The programs for A035235, there is no canonical definition to state claims against.
-/

/-! ## A035235.P1378787036300420307

`lt[1, A035159(n+1)+1]+1`
-/

namespace A035235.P1378787036300420307
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035159 (n + 1) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A035235.P1378787036300420307

/-! ## A035235.P4638885024659296065

`lt[A000038(A035159(n+1)), 1]+1`
-/

namespace A035235.P4638885024659296065
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 (A035159 (n + 1)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A035235.P4638885024659296065

/-! ## A035235.P4595773691015684938

`lt[A000038(n), A035159(A028310(n))]`
-/

namespace A035235.P4595773691015684938
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035159 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A035235.P4595773691015684938

/-! ## A035235.P11880925478119464036

`lt[1, A035159(A004277(n))]`
-/

namespace A035235.P11880925478119464036
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035159 (A004277 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A035235.P11880925478119464036

/-! ## A035235.P1358919133629971384

`lt[1, A035159(A028310(2*n))]`
-/

namespace A035235.P1358919133629971384
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035159 (A028310 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A035235.P1358919133629971384

/-! ## A035235.P10913992449292700938

`lt[1, A035159(A028310(n)+n)]`
-/

namespace A035235.P10913992449292700938
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035159 (A028310 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A035235.P10913992449292700938

/-! ## A035235.P1194133950261008228

`lt[1, A123063(2*n)]`
-/

namespace A035235.P1194133950261008228
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123063 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A035235.P1194133950261008228

/-! ## A035235.P7272506280707821205

`lt[A057979(n), A123063(n)]/2`
-/

namespace A035235.P7272506280707821205
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057979 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123063 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j < f2 j) n : ℚ) / 2

end

end A035235.P7272506280707821205

/-! ## A035235.P1982510060578666564

`eq[2, A130130(A123063(2*n)²)]`
-/

namespace A035235.P1982510060578666564
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130130 (A123063 (2 * n) ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035235.P1982510060578666564

/-! ## A035235.P8044344879921958774

`A001281(lt[A057979(n), A123063(n)])`
-/

namespace A035235.P8044344879921958774
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057979 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123063 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A035235.P8044344879921958774

/-! ## A035235.P15035084215803206741

`A078898(lt[A057979(n), A123063(n)])`
-/

namespace A035235.P15035084215803206741
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057979 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123063 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078898 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A035235.P15035084215803206741

/-! ## A035235.P1499263469208160100

`A142150(lt[A057979(n), A123063(n)])`
-/

namespace A035235.P1499263469208160100
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057979 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123063 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142150 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A035235.P1499263469208160100

/-! ## A035235.P5504128467854502343

`A057979(lt[A057979(n), A123063(n)]+1)`
-/

namespace A035235.P5504128467854502343
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057979 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123063 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057979 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1)

end

end A035235.P5504128467854502343

/-! ## A035235.P18439497247915908457

`eq[A000038(A123063(2*n)), A000038(n)]`
-/

namespace A035235.P18439497247915908457
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 (A123063 (2 * n)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A035235.P18439497247915908457

/-! ## A035235.P1072426709701058528

`eq[A130130(A123063(2*n)), A130130(2*n)]`
-/

namespace A035235.P1072426709701058528
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130130 (A123063 (2 * n)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130130 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A035235.P1072426709701058528

/-! ## A035235.P13388503782310573578

`lt[1, A033743(16*n)]`
-/

namespace A035235.P13388503782310573578
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033743 (16 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A035235.P13388503782310573578

/-!
# A035236: Indices of the nonzero terms in expansion of Dirichlet series Product_p (1-(Kronecker(m,p)+1)*p^(-s)+Kronecker(m,p)*p^(-2s))^(-1) for m= -29.

The programs for A035236, there is no canonical definition to state claims against.
-/

/-! ## A035236.P3221301020780379520

`lt[1, 1-floor(-a(A035161(n)))]` with `a(0)=0, a(1)=3`

`floor` is left out, it is the identity on integers.
-/

namespace A035236.P3221301020780379520
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 3] fun n f2 =>
  1 - (-f2 (A035161 n).toNat)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A035236.P3221301020780379520

/-! ## A035236.P10104271327287930585

`eq[1, A000010(a(A035161(n)))]` with `a(0)=3, a(1)=1`
-/

namespace A035236.P10104271327287930585
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [3, 1] fun n f2 =>
  A000010 (f2 (A035161 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035236.P10104271327287930585

/-! ## A035236.P5392470589963506155

`eq[1, A000045(a(A035161(n)))]` with `a(0)=3, a(1)=1`
-/

namespace A035236.P5392470589963506155
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [3, 1] fun n f2 =>
  A000045 (f2 (A035161 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035236.P5392470589963506155

/-! ## A035236.P9290216723318248104

`eq[1, A000081(a(A035161(n)))]` with `a(0)=3, a(1)=1`
-/

namespace A035236.P9290216723318248104
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [3, 1] fun n f2 =>
  A000081 (f2 (A035161 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035236.P9290216723318248104

/-! ## A035236.P11283139091373982721

`eq[1, A000120(a(A035161(n)))]` with `a(0)=3, a(1)=1`
-/

namespace A035236.P11283139091373982721
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [3, 1] fun n f2 =>
  A000120 (f2 (A035161 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035236.P11283139091373982721

/-! ## A035236.P3118118837749738199

`eq[1, A007318(a(A035161(n)))]` with `a(0)=4, a(1)=1`
-/

namespace A035236.P3118118837749738199
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [4, 1] fun n f2 =>
  A007318 (f2 (A035161 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035236.P3118118837749738199

/-!
# A035239: Smallest number that contains the numbers from 1 to n as substrings.

The programs for A035239, there is no canonical definition to state claims against.
-/

/-! ## A035239.P9456581205207332408

`A344183(A055649(n)+1)`
-/

namespace A035239.P9456581205207332408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344183 (A055649 n + 1).toNat

end

end A035239.P9456581205207332408

/-!
# A035240: Indices of nonzero terms in expansion of Dirichlet series Product_p (1-(Kronecker(m,p)+1)*p^(-s)+Kronecker(m,p)*p^(-2s))^(-1) for m= -23 (A035167).

The programs for A035240, the canonical program `A035240.P6335358893965922617` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A035240 has offset 1).

The definition of A035240 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3018 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A035240.P6335358893965922617

`lt[0, A035167(1+n)]+1`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A035240

/-- `lt[0, A035167(1+n)]+1` -/
def P6335358893965922617.Spec : Prop :=
  ∀ n, (P6335358893965922617.a n : ℤ) = A035240 (n + 1)

theorem P6335358893965922617.correct : P6335358893965922617.Spec := by
  intro n
  simp only [A035240, Nat.add_sub_cancel]

end A035240

/-! ## A035240.P5743474807950837225

`lt[1, A028930(n)+A028930(A028959(n))]`
-/

namespace A035240.P5743474807950837225
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028930 n + A028930 (A028959 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A035240.P5743474807950837225

namespace A035240

/-- `lt[1, A028930(n)+A028930(A028959(n))]` -/
def P5743474807950837225.Spec : Prop :=
  ∀ n, (P5743474807950837225.a n : ℤ) = A035240 (n + 1)

end A035240

/-! ## A035240.P4848728344331089974

`lt[1, A028930(2*n)]`
-/

namespace A035240.P4848728344331089974
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028930 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A035240.P4848728344331089974

namespace A035240

/-- `lt[1, A028930(2*n)]` -/
def P4848728344331089974.Spec : Prop :=
  ∀ n, (P4848728344331089974.a n : ℤ) = A035240 (n + 1)

end A035240

/-! ## A035240.P17646405975031820764

`eq[2, A158478(A028930(2*n)²)]`
-/

namespace A035240.P17646405975031820764
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158478 (A028930 (2 * n) ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035240.P17646405975031820764

namespace A035240

/-- `eq[2, A158478(A028930(2*n)²)]` -/
def P17646405975031820764.Spec : Prop :=
  ∀ n, (P17646405975031820764.a n : ℤ) = A035240 (n + 1)

end A035240

/-! ## A035240.P841515913047700361

`eq[A000007(A028930(2*n)), A000007(n)]`
-/

namespace A035240.P841515913047700361
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 (A028930 (2 * n)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A035240.P841515913047700361

namespace A035240

/-- `eq[A000007(A028930(2*n)), A000007(n)]` -/
def P841515913047700361.Spec : Prop :=
  ∀ n, (P841515913047700361.a n : ℤ) = A035240 (n + 1)

end A035240

/-! ## A035240.P15291799470123913735

`eq[A040002(A028930(2*n)), A040002(n)]`
-/

namespace A035240.P15291799470123913735
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040002 (A028930 (2 * n)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040002 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A035240.P15291799470123913735

namespace A035240

/-- `eq[A040002(A028930(2*n)), A040002(n)]` -/
def P15291799470123913735.Spec : Prop :=
  ∀ n, (P15291799470123913735.a n : ℤ) = A035240 (n + 1)

end A035240

/-! ## A035240.P9008579414442505414

`eq[A057427(A028930(2*n)), A057427(n)]`
-/

namespace A035240.P9008579414442505414
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 (A028930 (2 * n)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A035240.P9008579414442505414

namespace A035240

/-- `eq[A057427(A028930(2*n)), A057427(n)]` -/
def P9008579414442505414.Spec : Prop :=
  ∀ n, (P9008579414442505414.a n : ℤ) = A035240 (n + 1)

end A035240

/-! ## A035240.P11402252382008485474

`eq[A158478(A028930(n)), A158478(n)]/2`
-/

namespace A035240.P11402252382008485474
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158478 (A028930 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158478 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j = f2 j) n : ℚ) / 2

end

end A035240.P11402252382008485474

namespace A035240

/-- `eq[A158478(A028930(n)), A158478(n)]/2` -/
def P11402252382008485474.Spec : Prop :=
  ∀ n, P11402252382008485474.a n = (A035240 (n + 1) : ℚ)

end A035240

/-! ## A035240.P12498553354491507496

`eq[A158478(A028930(2*n)), A158478(2*n)]`
-/

namespace A035240.P12498553354491507496
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158478 (A028930 (2 * n)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158478 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A035240.P12498553354491507496

namespace A035240

/-- `eq[A158478(A028930(2*n)), A158478(2*n)]` -/
def P12498553354491507496.Spec : Prop :=
  ∀ n, (P12498553354491507496.a n : ℤ) = A035240 (n + 1)

end A035240

/-! ## A035240.P7503532872218042852

`lt[1, A035167(A008486(n))]`
-/

namespace A035240.P7503532872218042852
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035167 (A008486 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A035240.P7503532872218042852

namespace A035240

/-- `lt[1, A035167(A008486(n))]` -/
def P7503532872218042852.Spec : Prop :=
  ∀ n, (P7503532872218042852.a n : ℤ) = A035240 (n + 1)

end A035240

/-! ## A035240.P3256646513446774900

`eq[2, A158478(A028930(3*n))]`
-/

namespace A035240.P3256646513446774900
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158478 (A028930 (3 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035240.P3256646513446774900

namespace A035240

/-- `eq[2, A158478(A028930(3*n))]` -/
def P3256646513446774900.Spec : Prop :=
  ∀ n, (P3256646513446774900.a n : ℤ) = A035240 (n + 1)

end A035240

/-! ## A035240.P8034312033134340731

`lt[1, A035167(A008574(n))]`
-/

namespace A035240.P8034312033134340731
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035167 (A008574 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A035240.P8034312033134340731

namespace A035240

/-- `lt[1, A035167(A008574(n))]` -/
def P8034312033134340731.Spec : Prop :=
  ∀ n, (P8034312033134340731.a n : ℤ) = A035240 (n + 1)

end A035240

/-! ## A035240.P984110528175996397

`lt[1, A028959(4*n)]`
-/

namespace A035240.P984110528175996397
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028959 (4 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A035240.P984110528175996397

namespace A035240

/-- `lt[1, A028959(4*n)]` -/
def P984110528175996397.Spec : Prop :=
  ∀ n, (P984110528175996397.a n : ℤ) = A035240 (n + 1)

end A035240

/-! ## A035240.P7518123937821096380

`eq[1, A019426(A028961(8*n))]`
-/

namespace A035240.P7518123937821096380
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019426 (A028961 (8 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035240.P7518123937821096380

namespace A035240

/-- `eq[1, A019426(A028961(8*n))]` -/
def P7518123937821096380.Spec : Prop :=
  ∀ n, (P7518123937821096380.a n : ℤ) = A035240 (n + 1)

end A035240

/-!
# A035241: Indices of the nonzero terms in expansion of Dirichlet series Product_p (1-(Kronecker(m,p)+1)*p^(-s)+Kronecker(m,p)*p^(-2s))^(-1) for m= -22.

The programs for A035241, there is no canonical definition to state claims against.
-/

/-! ## A035241.P1448960003272259874

`lt[0, n*A255647(n)*n]`
-/

namespace A035241.P1448960003272259874
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A255647 n * (n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A035241.P1448960003272259874

/-! ## A035241.P7706256082168451055

`lt[1, (5+T(n-1,k-1))*A035168(n)]` with `a(0)=1`
-/

namespace A035241.P7706256082168451055
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f2 =>
  (5 + SequenceMachineLib.triUpLeft f2 n) * A035168 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A035241.P7706256082168451055

/-! ## A035241.P16017819545983180872

`lt[1, A255647(n)*A286374(n)]`
-/

namespace A035241.P16017819545983180872
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255647 n * A286374 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A035241.P16017819545983180872

/-! ## A035241.P12423588835328688835

`lt[2, A080037(n)*A255647(n)]`
-/

namespace A035241.P12423588835328688835
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080037 n * A255647 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A035241.P12423588835328688835

/-! ## A035241.P3910238687802750878

`eq[0, A000038(n)^A255647(n)]`
-/

namespace A035241.P3910238687802750878
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000038 n : ℚ) ^ (A255647 n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℚ) = f2 j) n

end

end A035241.P3910238687802750878

/-! ## A035241.P914961027792920956

`lt[A118917(n), n*A255647(n)]`
-/

namespace A035241.P914961027792920956
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118917 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A255647 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A035241.P914961027792920956

/-! ## A035241.P7320145946740108410

`eq[1, A000010(a(A035168(n)))]` with `a(0)=3, a(1)=1`
-/

namespace A035241.P7320145946740108410
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [3, 1] fun n f2 =>
  A000010 (f2 (A035168 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035241.P7320145946740108410

/-! ## A035241.P13897006888917227966

`eq[1, A000045(a(A035168(n)))]` with `a(0)=3, a(1)=1`
-/

namespace A035241.P13897006888917227966
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [3, 1] fun n f2 =>
  A000045 (f2 (A035168 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035241.P13897006888917227966

/-! ## A035241.P4442872445272014705

`eq[1, A005374(a(A035168(n)))]` with `a(0)=3, a(1)=1`
-/

namespace A035241.P4442872445272014705
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [3, 1] fun n f2 =>
  A005374 (f2 (A035168 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035241.P4442872445272014705

/-! ## A035241.P6000169576910003847

`eq[1, A265441(a(A035168(n)))]` with `a(0)=3, a(1)=1`
-/

namespace A035241.P6000169576910003847
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [3, 1] fun n f2 =>
  A265441 (f2 (A035168 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035241.P6000169576910003847

/-! ## A035241.P3374015624361580889

`eq[1, A000009(a(A035168(n)))]` with `a(0)=4, a(1)=1`
-/

namespace A035241.P3374015624361580889
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [4, 1] fun n f2 =>
  A000009 (f2 (A035168 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035241.P3374015624361580889

/-! ## A035241.P17982741177385001015

`eq[1, A000194(a(A035168(n)))]` with `a(0)=4, a(1)=1`
-/

namespace A035241.P17982741177385001015
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [4, 1] fun n f2 =>
  A000194 (f2 (A035168 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035241.P17982741177385001015

/-! ## A035241.P171686939679957073

`eq[1, A001498(a(A035168(n)))]` with `a(0)=4, a(1)=1`
-/

namespace A035241.P171686939679957073
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [4, 1] fun n f2 =>
  A001498 (f2 (A035168 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035241.P171686939679957073

/-! ## A035241.P7684415713007090585

`eq[1, A007318(a(A035168(n)))]` with `a(0)=4, a(1)=1`
-/

namespace A035241.P7684415713007090585
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [4, 1] fun n f2 =>
  A007318 (f2 (A035168 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035241.P7684415713007090585

/-! ## A035241.P15332388220261141813

`eq[1, A026769(a(A035168(n)))]` with `a(0)=4, a(1)=1`
-/

namespace A035241.P15332388220261141813
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [4, 1] fun n f2 =>
  A026769 (f2 (A035168 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035241.P15332388220261141813

/-! ## A035241.P2549525120811524456

`eq[1, A072504(a(A035168(n)))]` with `a(0)=4, a(1)=1`
-/

namespace A035241.P2549525120811524456
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [4, 1] fun n f2 =>
  A072504 (f2 (A035168 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035241.P2549525120811524456

/-! ## A035241.P11771992517364261187

`eq[1, A080426(a(A035168(n))²)]` with `a(0)=4, a(1)=1`
-/

namespace A035241.P11771992517364261187
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [4, 1] fun n f2 =>
  A080426 (f2 (A035168 n).toNat ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035241.P11771992517364261187

/-! ## A035241.P3665759577531688926

`eq[1, A172353(a(A035168(n))²)]` with `a(0)=4, a(1)=1`
-/

namespace A035241.P3665759577531688926
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [4, 1] fun n f2 =>
  A172353 (f2 (A035168 n).toNat ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035241.P3665759577531688926

/-! ## A035241.P6241182024937520532

`lt[A000007(n), A255647(n)]`
-/

namespace A035241.P6241182024937520532
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255647 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A035241.P6241182024937520532

/-!
# A035242: Indices of the nonzero terms in expansion of Dirichlet series Product_p (1-(Kronecker(m,p)+1)*p^(-s)+Kronecker(m,p)*p^(-2s))^(-1) for m= -21.

The programs for A035242, there is no canonical definition to state claims against.
-/

/-! ## A035242.P929383057389845961

`lt[0, A035169(n+1)]+1`
-/

namespace A035242.P929383057389845961
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035169 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A035242.P929383057389845961

/-! ## A035242.P16044367124119257464

`record[A302792(A322847(n+1))]`
-/

namespace A035242.P16044367124119257464
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302792 (A322847 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A035242.P16044367124119257464

/-! ## A035242.P15956886734142485462

`∩[A036554(n+1), A322847(n+1)]/2`
-/

namespace A035242.P15956886734142485462
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036554 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322847 (n + 1)

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℚ) / 2

end

end A035242.P15956886734142485462

/-! ## A035242.P9068584617544287338

`A122906(record[A131469(A059555(n+1))])`
-/

namespace A035242.P9068584617544287338
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131469 (A059555 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122906 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A035242.P9068584617544287338

/-! ## A035242.P14841952016083940520

`eq[A004016(A334031(n)), A334040(n+1)]`
-/

namespace A035242.P14841952016083940520
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004016 (A334031 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334040 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A035242.P14841952016083940520

/-!
# A035243: Positive numbers of the form x^2+xy+5y^2 (discriminant -19).

The programs for A035243, the canonical program `A035243.P15569401479664078446` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A035243 has offset 1).

The definition of A035243 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2198 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A035243.P1339175322849305524

`lt[1, A028641(n)]`
-/

namespace A035243.P1339175322849305524
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028641 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A035243.P1339175322849305524

namespace A035243

/-- `lt[1, A028641(n)]` -/
def P1339175322849305524.Spec : Prop :=
  ∀ n, (P1339175322849305524.a n : ℤ) = A035243 (n + 1)

end A035243

/-! ## A035243.P15569401479664078446

`lt[0, A035171(n+1)]+1`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A035243

/-- `lt[0, A035171(n+1)]+1` -/
def P15569401479664078446.Spec : Prop :=
  ∀ n, (P15569401479664078446.a n : ℤ) = A035243 (n + 1)

theorem P15569401479664078446.correct : P15569401479664078446.Spec := by
  intro n
  simp only [A035243, Nat.add_sub_cancel]

end A035243

/-! ## A035243.P647595514814170982

`lt[0, A352567(1+n)]+1`
-/

namespace A035243.P647595514814170982
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352567 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A035243.P647595514814170982

namespace A035243

/-- `lt[0, A352567(1+n)]+1` -/
def P647595514814170982.Spec : Prop :=
  ∀ n, (P647595514814170982.a n : ℤ) = A035243 (n + 1)

end A035243

/-! ## A035243.P6143608510291132031

`eq[1, A019433(A028641(n)²)]`
-/

namespace A035243.P6143608510291132031
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019433 (A028641 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035243.P6143608510291132031

namespace A035243

/-- `eq[1, A019433(A028641(n)²)]` -/
def P6143608510291132031.Spec : Prop :=
  ∀ n, (P6143608510291132031.a n : ℤ) = A035243 (n + 1)

end A035243

/-! ## A035243.P18007231219742790504

`eq[2, A002448(A028641(n)²)]`
-/

namespace A035243.P18007231219742790504
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002448 (A028641 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035243.P18007231219742790504

namespace A035243

/-- `eq[2, A002448(A028641(n)²)]` -/
def P18007231219742790504.Spec : Prop :=
  ∀ n, (P18007231219742790504.a n : ℤ) = A035243 (n + 1)

end A035243

/-! ## A035243.P3855088032078359871

`eq[2, A040001(A028641(n)²)]`
-/

namespace A035243.P3855088032078359871
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040001 (A028641 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035243.P3855088032078359871

namespace A035243

/-- `eq[2, A040001(A028641(n)²)]` -/
def P3855088032078359871.Spec : Prop :=
  ∀ n, (P3855088032078359871.a n : ℤ) = A035243 (n + 1)

end A035243

/-! ## A035243.P12162871761349748565

`eq[2, A043529(A028641(n)²)]`
-/

namespace A035243.P12162871761349748565
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043529 (A028641 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035243.P12162871761349748565

namespace A035243

/-- `eq[2, A043529(A028641(n)²)]` -/
def P12162871761349748565.Spec : Prop :=
  ∀ n, (P12162871761349748565.a n : ℤ) = A035243 (n + 1)

end A035243

/-! ## A035243.P12115879418170024436

`eq[2, A040001(A028641(n)*A040001(n))]`
-/

namespace A035243.P12115879418170024436
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040001 (A028641 n * A040001 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035243.P12115879418170024436

namespace A035243

/-- `eq[2, A040001(A028641(n)*A040001(n))]` -/
def P12115879418170024436.Spec : Prop :=
  ∀ n, (P12115879418170024436.a n : ℤ) = A035243 (n + 1)

end A035243

/-! ## A035243.P12210458913682495021

`eq[2, A043529(A028641(n)*A043529(n))]`
-/

namespace A035243.P12210458913682495021
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043529 (A028641 n * A043529 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035243.P12210458913682495021

namespace A035243

/-- `eq[2, A043529(A028641(n)*A043529(n))]` -/
def P12210458913682495021.Spec : Prop :=
  ∀ n, (P12210458913682495021.a n : ℤ) = A035243 (n + 1)

end A035243

/-! ## A035243.P2343175214676650300

`eq[1, A019433(n*A028641(n))]`
-/

namespace A035243.P2343175214676650300
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019433 ((n : ℤ) * A028641 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035243.P2343175214676650300

namespace A035243

/-- `eq[1, A019433(n*A028641(n))]` -/
def P2343175214676650300.Spec : Prop :=
  ∀ n, (P2343175214676650300.a n : ℤ) = A035243 (n + 1)

end A035243

/-! ## A035243.P15912789790592335399

`eq[2, A040001(n*A028641(n))]`
-/

namespace A035243.P15912789790592335399
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040001 ((n : ℤ) * A028641 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035243.P15912789790592335399

namespace A035243

/-- `eq[2, A040001(n*A028641(n))]` -/
def P15912789790592335399.Spec : Prop :=
  ∀ n, (P15912789790592335399.a n : ℤ) = A035243 (n + 1)

end A035243

/-! ## A035243.P8717092724362158212

`eq[2, A043529(n*A028641(n))]`
-/

namespace A035243.P8717092724362158212
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043529 ((n : ℤ) * A028641 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035243.P8717092724362158212

namespace A035243

/-- `eq[2, A043529(n*A028641(n))]` -/
def P8717092724362158212.Spec : Prop :=
  ∀ n, (P8717092724362158212.a n : ℤ) = A035243 (n + 1)

end A035243

/-!
# A035244: Smallest number with exactly n prime substrings.

The programs for A035244, there is no canonical definition to state claims against.
-/

/-! ## A035244.P10544322010968867366

`A213321(n*a(A059592(n)-1))` with `a(0)=1`
-/

namespace A035244.P10544322010968867366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A213321 ((n : ℤ) * a (A059592 n - 1).toNat).toNat

end

end A035244.P10544322010968867366

/-! ## A035244.P3665697675310658040

`A213321(A318909(n+1))-A096740(n)`
-/

namespace A035244.P3665697675310658040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213321 (A318909 (n + 1)).toNat - A096740 n

end

end A035244.P3665697675310658040

/-! ## A035244.P1255534206186987017

`A213321(A318909(n+1))/A054977(n)`
-/

namespace A035244.P1255534206186987017
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A213321 (A318909 (n + 1)).toNat : ℚ) / (A054977 n : ℚ)

end

end A035244.P1255534206186987017

/-!
# A035245: Indices of the nonzero terms in expansion of Dirichlet series Product_p (1-(Kronecker(m,p)+1)*p^(-s)+Kronecker(m,p)*p^(-2s))^(-1) for m= -13.

The programs for A035245, there is no canonical definition to state claims against.
-/

/-! ## A035245.P13037991003056669879

`lt[1, 1+a(A035177(n))]` with `a(0)=0, a(1)=5`
-/

namespace A035245.P13037991003056669879
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 5] fun n f2 =>
  1 + f2 (A035177 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A035245.P13037991003056669879

/-! ## A035245.P18344614274216012037

`eq[0, A000212(a(A035177(n)))]` with `a(0)=2, a(1)=0`
-/

namespace A035245.P18344614274216012037
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2, 0] fun n f2 =>
  A000212 (f2 (A035177 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035245.P18344614274216012037

/-! ## A035245.P13499665510387210331

`eq[0, A000677(a(A035177(n)))]` with `a(0)=2, a(1)=0`
-/

namespace A035245.P13499665510387210331
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2, 0] fun n f2 =>
  A000677 (f2 (A035177 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035245.P13499665510387210331

/-! ## A035245.P4118770115797607257

`eq[0, A002262(a(A035177(n)))]` with `a(0)=2, a(1)=0`
-/

namespace A035245.P4118770115797607257
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2, 0] fun n f2 =>
  A002262 (f2 (A035177 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035245.P4118770115797607257

/-! ## A035245.P5779792937057015950

`eq[0, A003415(a(A035177(n)))]` with `a(0)=2, a(1)=0`
-/

namespace A035245.P5779792937057015950
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2, 0] fun n f2 =>
  A003415 (f2 (A035177 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035245.P5779792937057015950

/-! ## A035245.P2344778977011767580

`eq[0, A004526(a(A035177(n)))]` with `a(0)=2, a(1)=0`
-/

namespace A035245.P2344778977011767580
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2, 0] fun n f2 =>
  A004526 (f2 (A035177 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035245.P2344778977011767580

/-! ## A035245.P8734607496992038802

`eq[0, A008615(a(A035177(n)))]` with `a(0)=2, a(1)=0`
-/

namespace A035245.P8734607496992038802
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2, 0] fun n f2 =>
  A008615 (f2 (A035177 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035245.P8734607496992038802

/-!
# A035246: Indices of the nonzero terms in expansion of Dirichlet series Product_p (1-(Kronecker(m,p)+1)*p^(-s)+Kronecker(m,p)*p^(-2s))^(-1) for m= -12.

The programs for A035246, the canonical program `A035246.P14637985280883244222` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A035246 has offset 1).

The definition of A035246 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A035246.P14637985280883244222

`∪[2*A003136(n+2), A003136(n+2)]`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A035246

/-- `∪[2*A003136(n+2), A003136(n+2)]` -/
def P14637985280883244222.Spec : Prop :=
  ∀ n, (P14637985280883244222.a n : ℤ) = A035246 (n + 1)

theorem P14637985280883244222.correct : P14637985280883244222.Spec := by
  intro n
  simp only [A035246, Nat.add_sub_cancel]

end A035246

/-! ## A035246.P15217932054543208528

`lt[1, abs(A113447(n+1))+1]+1`
-/

namespace A035246.P15217932054543208528
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A113447 (n + 1)| + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A035246.P15217932054543208528

namespace A035246

/-- `lt[1, abs(A113447(n+1))+1]+1` -/
def P15217932054543208528.Spec : Prop :=
  ∀ n, (P15217932054543208528.a n : ℤ) = A035246 (n + 1)

end A035246

/-! ## A035246.P3360390532475631485

`lt[1, A004016(A166466(n+1)/3)]+1`
-/

namespace A035246.P3360390532475631485
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004016 (SequenceMachineLib.roundAway ((A166466 (n + 1) : ℚ) / 3)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A035246.P3360390532475631485

namespace A035246

/-- `lt[1, A004016(A166466(n+1)/3)]+1` -/
def P3360390532475631485.Spec : Prop :=
  ∀ n, (P3360390532475631485.a n : ℤ) = A035246 (n + 1)

end A035246

/-! ## A035246.P12252258496023197551

`lt[1, A107760(n)]`
-/

namespace A035246.P12252258496023197551
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107760 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A035246.P12252258496023197551

namespace A035246

/-- `lt[1, A107760(n)]` -/
def P12252258496023197551.Spec : Prop :=
  ∀ n, (P12252258496023197551.a n : ℤ) = A035246 (n + 1)

end A035246

/-! ## A035246.P16887917444614130715

`lt[1, A123330(n)]`
-/

namespace A035246.P16887917444614130715
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123330 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A035246.P16887917444614130715

namespace A035246

/-- `lt[1, A123330(n)]` -/
def P16887917444614130715.Spec : Prop :=
  ∀ n, (P16887917444614130715.a n : ℤ) = A035246 (n + 1)

end A035246

/-! ## A035246.P10041491333136580194

`lt[1, abs(A113660(n))]`
-/

namespace A035246.P10041491333136580194
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A113660 n|

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A035246.P10041491333136580194

namespace A035246

/-- `lt[1, abs(A113660(n))]` -/
def P10041491333136580194.Spec : Prop :=
  ∀ n, (P10041491333136580194.a n : ℤ) = A035246 (n + 1)

end A035246

/-! ## A035246.P5909259571819118127

`lt[1, abs(A113973(n))]`
-/

namespace A035246.P5909259571819118127
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A113973 n|

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A035246.P5909259571819118127

namespace A035246

/-- `lt[1, abs(A113973(n))]` -/
def P5909259571819118127.Spec : Prop :=
  ∀ n, (P5909259571819118127.a n : ℤ) = A035246 (n + 1)

end A035246

/-! ## A035246.P3789380872352622978

`lt[1, abs(A122859(n))]`
-/

namespace A035246.P3789380872352622978
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A122859 n|

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A035246.P3789380872352622978

namespace A035246

/-- `lt[1, abs(A122859(n))]` -/
def P3789380872352622978.Spec : Prop :=
  ∀ n, (P3789380872352622978.a n : ℤ) = A035246 (n + 1)

end A035246

/-! ## A035246.P6861100253891644286

`lt[1, abs(A132973(n))]`
-/

namespace A035246.P6861100253891644286
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A132973 n|

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A035246.P6861100253891644286

namespace A035246

/-- `lt[1, abs(A132973(n))]` -/
def P6861100253891644286.Spec : Prop :=
  ∀ n, (P6861100253891644286.a n : ℤ) = A035246 (n + 1)

end A035246

/-! ## A035246.P2340273586725617813

`lt[1, A193514(n)²]`
-/

namespace A035246.P2340273586725617813
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193514 n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A035246.P2340273586725617813

namespace A035246

/-- `lt[1, A193514(n)²]` -/
def P2340273586725617813.Spec : Prop :=
  ∀ n, (P2340273586725617813.a n : ℤ) = A035246 (n + 1)

end A035246

/-! ## A035246.P16372971840260045425

`lt[1, A000700(A122859(n)²)]`
-/

namespace A035246.P16372971840260045425
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000700 (A122859 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A035246.P16372971840260045425

namespace A035246

/-- `lt[1, A000700(A122859(n)²)]` -/
def P16372971840260045425.Spec : Prop :=
  ∀ n, (P16372971840260045425.a n : ℤ) = A035246 (n + 1)

end A035246

/-! ## A035246.P12038815187175676301

`eq[2, A113973(A113973(n)²)]`
-/

namespace A035246.P12038815187175676301
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113973 (A113973 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035246.P12038815187175676301

namespace A035246

/-- `eq[2, A113973(A113973(n)²)]` -/
def P12038815187175676301.Spec : Prop :=
  ∀ n, (P12038815187175676301.a n : ℤ) = A035246 (n + 1)

end A035246

/-! ## A035246.P9911440838676187365

`lt[1, A217219(n)+A193514(n)]`
-/

namespace A035246.P9911440838676187365
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217219 n + A193514 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A035246.P9911440838676187365

namespace A035246

/-- `lt[1, A217219(n)+A193514(n)]` -/
def P9911440838676187365.Spec : Prop :=
  ∀ n, (P9911440838676187365.a n : ℤ) = A035246 (n + 1)

end A035246

/-! ## A035246.P11960249009648903862

`lt[2, A113973(n)+A004016(n)]`
-/

namespace A035246.P11960249009648903862
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113973 n + A004016 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A035246.P11960249009648903862

namespace A035246

/-- `lt[2, A113973(n)+A004016(n)]` -/
def P11960249009648903862.Spec : Prop :=
  ∀ n, (P11960249009648903862.a n : ℤ) = A035246 (n + 1)

end A035246

/-! ## A035246.P5109509117085841624

`lt[n/A253582(A253626(n)), n]`
-/

namespace A035246.P5109509117085841624
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (A253582 (A253626 n).toNat : ℚ)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℚ)) n

end

end A035246.P5109509117085841624

namespace A035246

/-- `lt[n/A253582(A253626(n)), n]` -/
def P5109509117085841624.Spec : Prop :=
  ∀ n, (P5109509117085841624.a n : ℤ) = A035246 (n + 1)

end A035246

/-! ## A035246.P17783508005931683189

`lt[1, (A005928(n)-A253623(n))²]`
-/

namespace A035246.P17783508005931683189
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A005928 n - A253623 n) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A035246.P17783508005931683189

namespace A035246

/-- `lt[1, (A005928(n)-A253623(n))²]` -/
def P17783508005931683189.Spec : Prop :=
  ∀ n, (P17783508005931683189.a n : ℤ) = A035246 (n + 1)

end A035246

/-! ## A035246.P13644279701274281982

`lt[A000688(n+1), A122859(n)²²]`
-/

namespace A035246.P13644279701274281982
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000688 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A122859 n ^ 2) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A035246.P13644279701274281982

namespace A035246

/-- `lt[A000688(n+1), A122859(n)²²]` -/
def P13644279701274281982.Spec : Prop :=
  ∀ n, (P13644279701274281982.a n : ℤ) = A035246 (n + 1)

end A035246

/-! ## A035246.P15953616525105417572

`eq[A000007(n), A000007(A107760(n))]`
-/

namespace A035246.P15953616525105417572
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 (A107760 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A035246.P15953616525105417572

namespace A035246

/-- `eq[A000007(n), A000007(A107760(n))]` -/
def P15953616525105417572.Spec : Prop :=
  ∀ n, (P15953616525105417572.a n : ℤ) = A035246 (n + 1)

end A035246

/-! ## A035246.P9496440840795138635

`eq[A000038(n), A000038(A107760(n))]`
-/

namespace A035246.P9496440840795138635
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 (A107760 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A035246.P9496440840795138635

namespace A035246

/-- `eq[A000038(n), A000038(A107760(n))]` -/
def P9496440840795138635.Spec : Prop :=
  ∀ n, (P9496440840795138635.a n : ℤ) = A035246 (n + 1)

end A035246

/-! ## A035246.P11801774148700695925

`lt[1, A193514(3*n)]`
-/

namespace A035246.P11801774148700695925
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193514 (3 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A035246.P11801774148700695925

namespace A035246

/-- `lt[1, A193514(3*n)]` -/
def P11801774148700695925.Spec : Prop :=
  ∀ n, (P11801774148700695925.a n : ℤ) = A035246 (n + 1)

end A035246

/-!
# A035247: Indices of the nonzero terms in expansion of Dirichlet series Product_p (1-(Kronecker(m,p)+1)*p^(-s)+Kronecker(m,p)*p^(-2s))^(-1) for m= -11.

The programs for A035247, the canonical program `A035247.P10025815083580016986` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A035247 has offset 1).

The definition of A035247 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6594 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A035247.P10025815083580016986

`record[A028954(n+2)]`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A035247

/-- `record[A028954(n+2)]` -/
def P10025815083580016986.Spec : Prop :=
  ∀ n, P10025815083580016986.a n = A035247 (n + 1)

theorem P10025815083580016986.correct : P10025815083580016986.Spec := by
  intro n
  simp only [A035247, Nat.add_sub_cancel]

end A035247

/-! ## A035247.P1357919085866911511

`eq[2, gcd(22, A013973(n))]`
-/

namespace A035247.P1357919085866911511
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 22 (A013973 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A035247.P1357919085866911511

namespace A035247

/-- `eq[2, gcd(22, A013973(n))]` -/
def P1357919085866911511.Spec : Prop :=
  ∀ n, (P1357919085866911511.a n : ℤ) = A035247 (n + 1)

end A035247

/-! ## A035247.P1468938221453737789

`lt[0, A035179(1+n)]+1`
-/

namespace A035247.P1468938221453737789
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035179 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A035247.P1468938221453737789

namespace A035247

/-- `lt[0, A035179(1+n)]+1` -/
def P1468938221453737789.Spec : Prop :=
  ∀ n, (P1468938221453737789.a n : ℤ) = A035247 (n + 1)

end A035247

/-! ## A035247.P17741017036341738754

`lt[0, A352565(n+1)]+1`
-/

namespace A035247.P17741017036341738754
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352565 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A035247.P17741017036341738754

namespace A035247

/-- `lt[0, A352565(n+1)]+1` -/
def P17741017036341738754.Spec : Prop :=
  ∀ n, (P17741017036341738754.a n : ℤ) = A035247 (n + 1)

end A035247

/-! ## A035247.P17592875267771029116

`record[gcd(n+1, val(A001160(n+1), 11))]`
-/

namespace A035247.P17592875267771029116
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd (n + 1) (SequenceMachineLib.valuation (A001160 (n + 1)).toNat 11)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A035247.P17592875267771029116

namespace A035247

/-- `record[gcd(n+1, val(A001160(n+1), 11))]` -/
def P17592875267771029116.Spec : Prop :=
  ∀ n, (P17592875267771029116.a n : ℤ) = A035247 (n + 1)

end A035247

/-! ## A035247.P537631571910800839

`lt[1, A028609(n)]`
-/

namespace A035247.P537631571910800839
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028609 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A035247.P537631571910800839

namespace A035247

/-- `lt[1, A028609(n)]` -/
def P537631571910800839.Spec : Prop :=
  ∀ n, (P537631571910800839.a n : ℤ) = A035247 (n + 1)

end A035247

/-! ## A035247.P2766813622851849078

`eq[1, A019431(A028609(n)²)]`
-/

namespace A035247.P2766813622851849078
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019431 (A028609 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035247.P2766813622851849078

namespace A035247

/-- `eq[1, A019431(A028609(n)²)]` -/
def P2766813622851849078.Spec : Prop :=
  ∀ n, (P2766813622851849078.a n : ℤ) = A035247 (n + 1)

end A035247

/-! ## A035247.P12096881335534205142

`eq[1, A043545(A028609(n)²)]`
-/

namespace A035247.P12096881335534205142
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043545 (A028609 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035247.P12096881335534205142

namespace A035247

/-- `eq[1, A043545(A028609(n)²)]` -/
def P12096881335534205142.Spec : Prop :=
  ∀ n, (P12096881335534205142.a n : ℤ) = A035247 (n + 1)

end A035247

/-! ## A035247.P9631444769186122093

`eq[2, A271419(A028609(n)+2)]`
-/

namespace A035247.P9631444769186122093
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271419 (A028609 n + 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035247.P9631444769186122093

namespace A035247

/-- `eq[2, A271419(A028609(n)+2)]` -/
def P9631444769186122093.Spec : Prop :=
  ∀ n, (P9631444769186122093.a n : ℤ) = A035247 (n + 1)

end A035247

/-! ## A035247.P14631496199846862701

`eq[A000007(n), A000007(A028609(n))]`
-/

namespace A035247.P14631496199846862701
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 (A028609 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A035247.P14631496199846862701

namespace A035247

/-- `eq[A000007(n), A000007(A028609(n))]` -/
def P14631496199846862701.Spec : Prop :=
  ∀ n, (P14631496199846862701.a n : ℤ) = A035247 (n + 1)

end A035247

/-! ## A035247.P6323942705947755871

`eq[A000038(n), A000038(A028609(n))]`
-/

namespace A035247.P6323942705947755871
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 (A028609 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A035247.P6323942705947755871

namespace A035247

/-- `eq[A000038(n), A000038(A028609(n))]` -/
def P6323942705947755871.Spec : Prop :=
  ∀ n, (P6323942705947755871.a n : ℤ) = A035247 (n + 1)

end A035247

/-! ## A035247.P11928122421736107958

`eq[A019431(A028609(n)), A057427(n)]`
-/

namespace A035247.P11928122421736107958
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019431 (A028609 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A035247.P11928122421736107958

namespace A035247

/-- `eq[A019431(A028609(n)), A057427(n)]` -/
def P11928122421736107958.Spec : Prop :=
  ∀ n, (P11928122421736107958.a n : ℤ) = A035247 (n + 1)

end A035247

/-! ## A035247.P2955408858621504622

`lt[1, A028953(4*n)]`
-/

namespace A035247.P2955408858621504622
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028953 (4 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A035247.P2955408858621504622

namespace A035247

/-- `lt[1, A028953(4*n)]` -/
def P2955408858621504622.Spec : Prop :=
  ∀ n, (P2955408858621504622.a n : ℤ) = A035247 (n + 1)

end A035247

/-! ## A035247.P15008064079503128503

`lt[1, A033723(2*n)]/2`
-/

namespace A035247.P15008064079503128503
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033723 (2 * n)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n : ℚ) / 2

end

end A035247.P15008064079503128503

namespace A035247

/-- `lt[1, A033723(2*n)]/2` -/
def P15008064079503128503.Spec : Prop :=
  ∀ n, P15008064079503128503.a n = (A035247 (n + 1) : ℚ)

end A035247

/-! ## A035247.P10135120461214539001

`eq[1, A019431(n*A028609(n))]`
-/

namespace A035247.P10135120461214539001
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019431 ((n : ℤ) * A028609 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035247.P10135120461214539001

namespace A035247

/-- `eq[1, A019431(n*A028609(n))]` -/
def P10135120461214539001.Spec : Prop :=
  ∀ n, (P10135120461214539001.a n : ℤ) = A035247 (n + 1)

end A035247

/-! ## A035247.P16149987788773174884

`eq[1, A043545(n*A028609(n))]`
-/

namespace A035247.P16149987788773174884
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043545 ((n : ℤ) * A028609 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035247.P16149987788773174884

namespace A035247

/-- `eq[1, A043545(n*A028609(n))]` -/
def P16149987788773174884.Spec : Prop :=
  ∀ n, (P16149987788773174884.a n : ℤ) = A035247 (n + 1)

end A035247

/-! ## A035247.P469678794106350801

`eq[1, A057427(n*A028609(n))]`
-/

namespace A035247.P469678794106350801
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 ((n : ℤ) * A028609 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035247.P469678794106350801

namespace A035247

/-- `eq[1, A057427(n*A028609(n))]` -/
def P469678794106350801.Spec : Prop :=
  ∀ n, (P469678794106350801.a n : ℤ) = A035247 (n + 1)

end A035247

/-!
# A035248: Indices of nonzero terms in expansion of Dirichlet series Product_p (1-(Kronecker(m,p)+1)*p^(-s)+Kronecker(m,p)*p^(-2s))^(-1) for m= -7 (A035182).

The programs for A035248, there is no canonical definition to state claims against.
-/

/-! ## A035248.P9701766772561602399

`record[A028951(n+2)]`
-/

namespace A035248.P9701766772561602399
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028951 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A035248.P9701766772561602399

/-! ## A035248.P2497487219157401889

`lt[0, A035162(n+1)]+1`
-/

namespace A035248.P2497487219157401889
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035162 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A035248.P2497487219157401889

/-! ## A035248.P7265160589096235269

`lt[0, A035182(n+1)]+1`
-/

namespace A035248.P7265160589096235269
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035182 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A035248.P7265160589096235269

/-! ## A035248.P15823721333151193454

`lt[0, A352563(n+1)]+1`
-/

namespace A035248.P15823721333151193454
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352563 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A035248.P15823721333151193454

/-! ## A035248.P5085398968514776898

`lt[1, A002652(n)]`
-/

namespace A035248.P5085398968514776898
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002652 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A035248.P5085398968514776898

/-! ## A035248.P11615654359813464791

`eq[1, A019428(A002652(n)²)]`
-/

namespace A035248.P11615654359813464791
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019428 (A002652 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035248.P11615654359813464791

/-! ## A035248.P5857157338804554444

`eq[1, A019429(A002652(n)²)]`
-/

namespace A035248.P5857157338804554444
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019429 (A002652 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035248.P5857157338804554444

/-! ## A035248.P3552994075848418599

`eq[1, A043545(A002652(n)²)]`
-/

namespace A035248.P3552994075848418599
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043545 (A002652 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035248.P3552994075848418599

/-! ## A035248.P4433001783811656562

`eq[1, A208645(A002652(n)²)]`
-/

namespace A035248.P4433001783811656562
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208645 (A002652 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035248.P4433001783811656562

/-! ## A035248.P13566679581058689790

`eq[2, A002448(A002652(n)²)]`
-/

namespace A035248.P13566679581058689790
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002448 (A002652 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035248.P13566679581058689790

/-! ## A035248.P10987627982809716429

`eq[2, A107279(A002652(n)²)]`
-/

namespace A035248.P10987627982809716429
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107279 (A002652 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035248.P10987627982809716429

/-! ## A035248.P5706417704870540275

`eq[1, A208645(3*A002652(n))]`
-/

namespace A035248.P5706417704870540275
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208645 (3 * A002652 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035248.P5706417704870540275

/-! ## A035248.P2704589282468529029

`eq[A019428(A002652(n)), A019428(2*n)]`
-/

namespace A035248.P2704589282468529029
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019428 (A002652 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019428 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A035248.P2704589282468529029

/-! ## A035248.P7309819584279104909

`eq[A019429(A002652(n)), A019429(2*n)]`
-/

namespace A035248.P7309819584279104909
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019429 (A002652 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019429 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A035248.P7309819584279104909

/-! ## A035248.P3980977555721705653

`eq[A019428(A002652(n)), A019428(n)]/2`
-/

namespace A035248.P3980977555721705653
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019428 (A002652 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019428 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j = f2 j) n : ℚ) / 2

end

end A035248.P3980977555721705653

/-! ## A035248.P9494934061703331376

`eq[A019429(A002652(n)), A019429(n)]/2`
-/

namespace A035248.P9494934061703331376
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019429 (A002652 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019429 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j = f2 j) n : ℚ) / 2

end

end A035248.P9494934061703331376

/-! ## A035248.P7252065572093442728

`lt[1, A033719(4*n)]`
-/

namespace A035248.P7252065572093442728
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033719 (4 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A035248.P7252065572093442728

/-! ## A035248.P10741818633090127259

`record[A032742(A188112(n+2))]`
-/

namespace A035248.P10741818633090127259
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032742 (A188112 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A035248.P10741818633090127259

/-! ## A035248.P8283263976390404202

`eq[1, gcd(7, A002408(n))]`
-/

namespace A035248.P8283263976390404202
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 7 (A002408 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A035248.P8283263976390404202

/-! ## A035248.P7506006093422979636

`eq[1, A019428(n*A002652(n))]`
-/

namespace A035248.P7506006093422979636
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019428 ((n : ℤ) * A002652 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035248.P7506006093422979636

/-!
# A035249: Indices of the nonzero terms in expansion of Dirichlet series Product_p (1-(Kronecker(m,p)+1)*p^(-s)+Kronecker(m,p)*p^(-2s))^(-1) for m= -5.

The programs for A035249, the canonical program `A035249.P8631458770814496327` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A035249 has offset 1).

The definition of A035249 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2584 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A035249.P12052100842729124060

`lt[0, A035145(n+1)]+1`
-/

namespace A035249.P12052100842729124060
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035145 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A035249.P12052100842729124060

namespace A035249

/-- `lt[0, A035145(n+1)]+1` -/
def P12052100842729124060.Spec : Prop :=
  ∀ n, (P12052100842729124060.a n : ℤ) = A035249 (n + 1)

end A035249

/-! ## A035249.P8631458770814496327

`lt[0, A035183(1+n)]+1`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A035249

/-- `lt[0, A035183(1+n)]+1` -/
def P8631458770814496327.Spec : Prop :=
  ∀ n, (P8631458770814496327.a n : ℤ) = A035249 (n + 1)

theorem P8631458770814496327.correct : P8631458770814496327.Spec := by
  intro n
  simp only [A035249, Nat.add_sub_cancel]

end A035249

/-! ## A035249.P7635745633975419458

`lt[0, A035183(A000038(n)+n)]`
-/

namespace A035249.P7635745633975419458
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035183 (A000038 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A035249.P7635745633975419458

namespace A035249

/-- `lt[0, A035183(A000038(n)+n)]` -/
def P7635745633975419458.Spec : Prop :=
  ∀ n, (P7635745633975419458.a n : ℤ) = A035249 (n + 1)

end A035249

/-! ## A035249.P280975781495834693

`lt[0, A035183(abs(n-A000038(n)))]`
-/

namespace A035249.P280975781495834693
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035183 |(n : ℤ) - A000038 n|.toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A035249.P280975781495834693

namespace A035249

/-- `lt[0, A035183(abs(n-A000038(n)))]` -/
def P280975781495834693.Spec : Prop :=
  ∀ n, (P280975781495834693.a n : ℤ) = A035249 (n + 1)

end A035249

/-! ## A035249.P14856304074120048662

`lt[0, (lcm(A089045(n+1), A143323(n+1))/2)²]+1`
-/

namespace A035249.P14856304074120048662
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((Int.lcm (A089045 (n + 1)) (A143323 (n + 1)) : ℚ) / 2) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℚ) < f2 j) n + 1

end

end A035249.P14856304074120048662

namespace A035249

/-- `lt[0, (lcm(A089045(n+1), A143323(n+1))/2)²]+1` -/
def P14856304074120048662.Spec : Prop :=
  ∀ n, (P14856304074120048662.a n : ℤ) = A035249 (n + 1)

end A035249

/-!
# A035250: Number of primes between n and 2n (inclusive).

The programs for A035250, the canonical program `A035250.P3307557265857479001` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A035250 has offset 1).

The definition of A035250 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A035250.P18047483355836779050

`1-A307989(1+n)+n`
-/

namespace A035250.P18047483355836779050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A307989 (1 + n) + (n : ℤ)

end

end A035250.P18047483355836779050

namespace A035250

/-- `1-A307989(1+n)+n` -/
def P18047483355836779050.Spec : Prop :=
  ∀ n, P18047483355836779050.a n = A035250 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18047483355836779050.correct : P18047483355836779050.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A035250] [A035250.P18047483355836779050.a, A035250.P3307557265857479001.f1, A035250.P3307557265857479001.a] [A095117, A095117.P12920599782158258117.f2, A095117.P12920599782158258117.f1, A095117.P12920599782158258117.a, A101264, A101264.P9977125953316836564.a, A307989, A307989.P9420988974038816448.a, A010051, A010051.P2964579406648181973.f1, A010051.P2964579406648181973.a]

end A035250

/-! ## A035250.P4727990376131543888

`A056171(comp[2*(n+1)]+2)`
-/

namespace A035250.P4727990376131543888
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056171 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + 2)

end

end A035250.P4727990376131543888

namespace A035250

/-- `A056171(comp[2*(n+1)]+2)` -/
def P4727990376131543888.Spec : Prop :=
  ∀ n, P4727990376131543888.a n = A035250 (n + 1)

end A035250

/-! ## A035250.P7477498557227935875

`1-row(C(A075084(1+n), 2))+n`
-/

namespace A035250.P7477498557227935875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (SequenceMachineLib.triRow (Nat.choose (A075084 (1 + n)).toNat 2) : ℤ) + (n : ℤ)

end

end A035250.P7477498557227935875

namespace A035250

/-- `1-row(C(A075084(1+n), 2))+n` -/
def P7477498557227935875.Spec : Prop :=
  ∀ n, P7477498557227935875.a n = A035250 (n + 1)

end A035250

/-! ## A035250.P6503342549793553822

`A000720(2*(n+1))-∑[∑{p}[n, val(#, n)]]`
-/

namespace A035250.P6503342549793553822
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n), SequenceMachineLib.valuation p n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (2 * (n + 1)) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A035250.P6503342549793553822

namespace A035250

/-- `A000720(2*(n+1))-∑[∑{p}[n, val(#, n)]]` -/
def P6503342549793553822.Spec : Prop :=
  ∀ n, P6503342549793553822.a n = A035250 (n + 1)

end A035250

/-! ## A035250.P5729759500387795744

`A108954(n+1)+C(C(2, ∑{e}[n+1, #]), 2)`
-/

namespace A035250.P5729759500387795744
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108954 (n + 1) + (Nat.choose (Nat.choose 2 (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p)) 2 : ℤ)

end

end A035250.P5729759500387795744

namespace A035250

/-- `A108954(n+1)+C(C(2, ∑{e}[n+1, #]), 2)` -/
def P5729759500387795744.Spec : Prop :=
  ∀ n, P5729759500387795744.a n = A035250 (n + 1)

end A035250

/-! ## A035250.P3892905265738281956

`A056171(2*(n+1))+C(C(2, ∑{e}[n+1, #]), 2)`
-/

namespace A035250.P3892905265738281956
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056171 (2 * (n + 1)) + (Nat.choose (Nat.choose 2 (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p)) 2 : ℤ)

end

end A035250.P3892905265738281956

namespace A035250

/-- `A056171(2*(n+1))+C(C(2, ∑{e}[n+1, #]), 2)` -/
def P3892905265738281956.Spec : Prop :=
  ∀ n, P3892905265738281956.a n = A035250 (n + 1)

end A035250

/-! ## A035250.P17047498814680418747

`A028310(A056171(2*n+1))`
-/

namespace A035250.P17047498814680418747
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (A056171 (2 * n + 1)).toNat

end

end A035250.P17047498814680418747

namespace A035250

/-- `A028310(A056171(2*n+1))` -/
def P17047498814680418747.Spec : Prop :=
  ∀ n, P17047498814680418747.a n = A035250 (n + 1)

end A035250

/-! ## A035250.P7684827548573802786

`A008619(n)-A226983(n+1)`
-/

namespace A035250.P7684827548573802786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 n - A226983 (n + 1)

end

end A035250.P7684827548573802786

namespace A035250

/-- `A008619(n)-A226983(n+1)` -/
def P7684827548573802786.Spec : Prop :=
  ∀ n, P7684827548573802786.a n = A035250 (n + 1)

end A035250

/-! ## A035250.P11475573369484522752

`A099802(n+1)-A230980(n)`
-/

namespace A035250.P11475573369484522752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099802 (n + 1) - A230980 n

end

end A035250.P11475573369484522752

namespace A035250

/-- `A099802(n+1)-A230980(n)` -/
def P11475573369484522752.Spec : Prop :=
  ∀ n, P11475573369484522752.a n = A035250 (n + 1)

end A035250

/-! ## A035250.P3307557265857479001

`∑[A101264(n)+1]-A095117(n)`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A035250

/-- `∑[A101264(n)+1]-A095117(n)` -/
def P3307557265857479001.Spec : Prop :=
  ∀ n, P3307557265857479001.a n = A035250 (n + 1)

theorem P3307557265857479001.correct : P3307557265857479001.Spec := by
  intro n
  simp only [A035250, Nat.add_sub_cancel]

end A035250

/-! ## A035250.P10701895323436757819

`A108954(n+1)+A010051(n+1)`
-/

namespace A035250.P10701895323436757819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108954 (n + 1) + A010051 (n + 1)

end

end A035250.P10701895323436757819

namespace A035250

/-- `A108954(n+1)+A010051(n+1)` -/
def P10701895323436757819.Spec : Prop :=
  ∀ n, P10701895323436757819.a n = A035250 (n + 1)

end A035250

/-! ## A035250.P13915503138681739619

`A080339(n+1)+A060715(n+1)`
-/

namespace A035250.P13915503138681739619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080339 (n + 1) + A060715 (n + 1)

end

end A035250.P13915503138681739619

namespace A035250

/-- `A080339(n+1)+A060715(n+1)` -/
def P13915503138681739619.Spec : Prop :=
  ∀ n, P13915503138681739619.a n = A035250 (n + 1)

end A035250

/-! ## A035250.P15722444829527738680

`A065475(n+1)-A075084(n+1)`
-/

namespace A035250.P15722444829527738680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065475 (n + 1) - A075084 (n + 1)

end

end A035250.P15722444829527738680

namespace A035250

/-- `A065475(n+1)-A075084(n+1)` -/
def P15722444829527738680.Spec : Prop :=
  ∀ n, P15722444829527738680.a n = A035250 (n + 1)

end A035250

/-! ## A035250.P3811457617973955044

`A004526(n)+1-A226983(n+1)`
-/

namespace A035250.P3811457617973955044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 n + (1 - A226983 (n + 1))

end

end A035250.P3811457617973955044

namespace A035250

/-- `A004526(n)+1-A226983(n+1)` -/
def P3811457617973955044.Spec : Prop :=
  ∀ n, P3811457617973955044.a n = A035250 (n + 1)

end A035250

/-! ## A035250.P17144248209434113838

`A086936(n+1)-A210469(n+1)`
-/

namespace A035250.P17144248209434113838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086936 (n + 1) - A210469 (n + 1)

end

end A035250.P17144248209434113838

namespace A035250

/-- `A086936(n+1)-A210469(n+1)` -/
def P17144248209434113838.Spec : Prop :=
  ∀ n, P17144248209434113838.a n = A035250 (n + 1)

end A035250

/-! ## A035250.P10954296280183693701

`A014683(n+1)-A376759(n+1)`
-/

namespace A035250.P10954296280183693701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014683 (n + 1) - A376759 (n + 1)

end

end A035250.P10954296280183693701

namespace A035250

/-- `A014683(n+1)-A376759(n+1)` -/
def P10954296280183693701.Spec : Prop :=
  ∀ n, P10954296280183693701.a n = A035250 (n + 1)

end A035250

/-! ## A035250.P12564959224493025074

`A056171(2*n+1)+A000007(n)`
-/

namespace A035250.P12564959224493025074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056171 (2 * n + 1) + A000007 n

end

end A035250.P12564959224493025074

namespace A035250

/-- `A056171(2*n+1)+A000007(n)` -/
def P12564959224493025074.Spec : Prop :=
  ∀ n, P12564959224493025074.a n = A035250 (n + 1)

end A035250

/-! ## A035250.P13027202271674194020

`A000720(2*(n+1))-A230980(n)`
-/

namespace A035250.P13027202271674194020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (2 * (n + 1)) - A230980 n

end

end A035250.P13027202271674194020

namespace A035250

/-- `A000720(2*(n+1))-A230980(n)` -/
def P13027202271674194020.Spec : Prop :=
  ∀ n, P13027202271674194020.a n = A035250 (n + 1)

end A035250

/-! ## A035250.P1734951702157216094

`A056171(2*(n+1))+A010051(n+1)`
-/

namespace A035250.P1734951702157216094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056171 (2 * (n + 1)) + A010051 (n + 1)

end

end A035250.P1734951702157216094

namespace A035250

/-- `A056171(2*(n+1))+A010051(n+1)` -/
def P1734951702157216094.Spec : Prop :=
  ∀ n, P1734951702157216094.a n = A035250 (n + 1)

end A035250

/-! ## A035250.P8795590947570787856

`A099802(n+1)-∑[char[A000040(n+1)]]`
-/

namespace A035250.P8795590947570787856
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099802 (n + 1) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A035250.P8795590947570787856

namespace A035250

/-- `A099802(n+1)-∑[char[A000040(n+1)]]` -/
def P8795590947570787856.Spec : Prop :=
  ∀ n, P8795590947570787856.a n = A035250 (n + 1)

end A035250

/-!
# A035251: Positive numbers of the form x^2 - 2y^2 with integers x, y.

The programs for A035251, the canonical program `A035251.P7268071419077795163` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A035251 has offset 1).

The definition of A035251 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2446 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A035251.P6551779359911595449

`comp[A232531(1+n)-1]+1`
-/

namespace A035251.P6551779359911595449
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232531 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A035251.P6551779359911595449

namespace A035251

/-- `comp[A232531(1+n)-1]+1` -/
def P6551779359911595449.Spec : Prop :=
  ∀ n, (P6551779359911595449.a n : ℤ) = A035251 (n + 1)

end A035251

/-! ## A035251.P3645353264198351205

`lt[0, A035185(n+1)]+1`
-/

namespace A035251.P3645353264198351205
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035185 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A035251.P3645353264198351205

namespace A035251

/-- `lt[0, A035185(n+1)]+1` -/
def P3645353264198351205.Spec : Prop :=
  ∀ n, (P3645353264198351205.a n : ℤ) = A035251 (n + 1)

end A035251

/-! ## A035251.P3410926088023656695

`lt[0, A352551(n+1)]+1`
-/

namespace A035251.P3410926088023656695
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352551 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A035251.P3410926088023656695

namespace A035251

/-- `lt[0, A352551(n+1)]+1` -/
def P3410926088023656695.Spec : Prop :=
  ∀ n, (P3410926088023656695.a n : ℤ) = A035251 (n + 1)

end A035251

/-! ## A035251.P4046469631822101708

`lt[gcd(7, A259829(n+1)), 2]+1`
-/

namespace A035251.P4046469631822101708
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 7 (A259829 (n + 1))

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A035251.P4046469631822101708

namespace A035251

/-- `lt[gcd(7, A259829(n+1)), 2]+1` -/
def P4046469631822101708.Spec : Prop :=
  ∀ n, (P4046469631822101708.a n : ℤ) = A035251 (n + 1)

end A035251

/-! ## A035251.P7268071419077795163

`record[(n+1)%(A139608(n)^A035185(n+1))]`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A035251

/-- `record[(n+1)%(A139608(n)^A035185(n+1))]` -/
def P7268071419077795163.Spec : Prop :=
  ∀ n, P7268071419077795163.a n = A035251 (n + 1)

theorem P7268071419077795163.correct : P7268071419077795163.Spec := by
  intro n
  simp only [A035251, Nat.add_sub_cancel]

end A035251

/-! ## A035251.P15911504082706594091

`lt[A000007(n), A035185(A004277(n)-n)]`
-/

namespace A035251.P15911504082706594091
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035185 (A004277 n - (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A035251.P15911504082706594091

namespace A035251

/-- `lt[A000007(n), A035185(A004277(n)-n)]` -/
def P15911504082706594091.Spec : Prop :=
  ∀ n, (P15911504082706594091.a n : ℤ) = A035251 (n + 1)

end A035251

/-! ## A035251.P17221086560235101985

`lt[A000007(n), A035185(A004277(n))]`
-/

namespace A035251.P17221086560235101985
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035185 (A004277 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A035251.P17221086560235101985

namespace A035251

/-- `lt[A000007(n), A035185(A004277(n))]` -/
def P17221086560235101985.Spec : Prop :=
  ∀ n, (P17221086560235101985.a n : ℤ) = A035251 (n + 1)

end A035251

/-! ## A035251.P14124751305985675734

`eq[1, char[A082532(n+1)]]`
-/

namespace A035251.P14124751305985675734
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082532 (n + 1)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A035251.P14124751305985675734

namespace A035251

/-- `eq[1, char[A082532(n+1)]]` -/
def P14124751305985675734.Spec : Prop :=
  ∀ n, (P14124751305985675734.a n : ℤ) = A035251 (n + 1)

end A035251

/-! ## A035251.P7195689034306853377

`record[A054576(A242663(n+2))]`
-/

namespace A035251.P7195689034306853377
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054576 (A242663 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A035251.P7195689034306853377

namespace A035251

/-- `record[A054576(A242663(n+2))]` -/
def P7195689034306853377.Spec : Prop :=
  ∀ n, P7195689034306853377.a n = A035251 (n + 1)

end A035251

/-! ## A035251.P2442488162789463543

`record[A032742(A065033(A242663(n+1)))]`
-/

namespace A035251.P2442488162789463543
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032742 (A065033 (A242663 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A035251.P2442488162789463543

namespace A035251

/-- `record[A032742(A065033(A242663(n+1)))]` -/
def P2442488162789463543.Spec : Prop :=
  ∀ n, P2442488162789463543.a n = A035251 (n + 1)

end A035251

/-!
# A035252: Indices of the nonzero terms in expansion of Dirichlet series Product_p (1-(Kronecker(m,p)+1)*p^(-s)+Kronecker(m,p)*p^(-2s))^(-1) for m= 3.

The programs for A035252, the canonical program `A035252.P12593203429700503177` is in `Seq.B005.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A035252 has offset 1).

The definition of A035252 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2094 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A035252.P12593203429700503177

`lt[0, A035186(1+n)]+1`

The canonical program, it is in `Seq.B005.C000`.
-/

namespace A035252

/-- `lt[0, A035186(1+n)]+1` -/
def P12593203429700503177.Spec : Prop :=
  ∀ n, (P12593203429700503177.a n : ℤ) = A035252 (n + 1)

theorem P12593203429700503177.correct : P12593203429700503177.Spec := by
  intro n
  simp only [A035252, Nat.add_sub_cancel]

end A035252

/-! ## A035252.P2942093797895951789

`lt[0, A035186(A000038(n)+n)]`
-/

namespace A035252.P2942093797895951789
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035186 (A000038 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A035252.P2942093797895951789

namespace A035252

/-- `lt[0, A035186(A000038(n)+n)]` -/
def P2942093797895951789.Spec : Prop :=
  ∀ n, (P2942093797895951789.a n : ℤ) = A035252 (n + 1)

end A035252

/-! ## A035252.P9682688780692157927

`lt[1/2, ∑{d}[n, A091338(#)]]`
-/

namespace A035252.P9682688780692157927
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 2

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f3 n), A091338 d

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℚ)) n

end

end A035252.P9682688780692157927

namespace A035252

/-- `lt[1/2, ∑{d}[n, A091338(#)]]` -/
def P9682688780692157927.Spec : Prop :=
  ∀ n, (P9682688780692157927.a n : ℤ) = A035252 (n + 1)

end A035252

/-! ## A035252.P7457155293849585066

`lt[1, A085079(∑{d}[n, A091338(#)]+1)]`
-/

namespace A035252.P7457155293849585066
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085079 (∑ d ∈ Nat.divisors (f3 n), A091338 d + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A035252.P7457155293849585066

namespace A035252

/-- `lt[1, A085079(∑{d}[n, A091338(#)]+1)]` -/
def P7457155293849585066.Spec : Prop :=
  ∀ n, (P7457155293849585066.a n : ℤ) = A035252 (n + 1)

end A035252

/-! ## A035252.P15825436101309705297

`eq[1, A000040(∑{d}[n, A091338(#)]+1)%2]`
-/

namespace A035252.P15825436101309705297
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000040 (∑ d ∈ Nat.divisors (f3 n), A091338 d + 1).toNat) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035252.P15825436101309705297

namespace A035252

/-- `eq[1, A000040(∑{d}[n, A091338(#)]+1)%2]` -/
def P15825436101309705297.Spec : Prop :=
  ∀ n, (P15825436101309705297.a n : ℤ) = A035252 (n + 1)

end A035252

/-!
# A035253: Second differences are 2,2,1,2,1,1,2,1,1,1,2,1,1,1,1,2,1,1,1,1,1,2,.. (A035214).

The programs for A035253, the canonical program `A035253.P11915159649385761388` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A035253 has offset 0).

The definition of A035253 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A035253.P11915159649385761388

`A035254(n-1)+a(n-1)` with `a(0)=4`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A035253

/-- `A035254(n-1)+a(n-1)` -/
def P11915159649385761388.Spec : Prop :=
  ∀ n, P11915159649385761388.a n = A035253 n

theorem P11915159649385761388.correct : P11915159649385761388.Spec := by
  intro n
  simp only [A035253]

end A035253

/-! ## A035253.P10321928027275673812

`comp[A000124(n+1)]+a(n-1)-4` with `a(0)=4`
-/

namespace A035253.P10321928027275673812
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000124 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [4] fun n a =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℤ) + (a (n - 1) - 4)

end

end A035253.P10321928027275673812

namespace A035253

/-- `comp[A000124(n+1)]+a(n-1)-4` -/
def P10321928027275673812.Spec : Prop :=
  ∀ n, P10321928027275673812.a n = A035253 n

end A035253

/-!
# A035254: First differences of A035253.

The programs for A035254, the canonical program `A035254.P2200993960505381021` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A035254 has offset 0).

The definition of A035254 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A035254.P10020018710182816214

`comp[∑[1+n]]-3`
-/

namespace A035254.P10020018710182816214
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - 3

end

end A035254.P10020018710182816214

namespace A035254

/-- `comp[∑[1+n]]-3` -/
def P10020018710182816214.Spec : Prop :=
  ∀ n, P10020018710182816214.a n = A035254 n

end A035254

/-! ## A035254.P5197791227744408965

`comp[a(n-1)+n]-3` with `a(0)=1, a(1)=1`
-/

namespace A035254.P5197791227744408965
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  f1 (n - 1) + n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - 3

end

end A035254.P5197791227744408965

namespace A035254

/-- `comp[a(n-1)+n]-3` -/
def P5197791227744408965.Spec : Prop :=
  ∀ n, P5197791227744408965.a n = A035254 n

end A035254

/-! ## A035254.P13656036094319016335

`xor(2-comp[C(n+2, 2)], -1)`
-/

namespace A035254.P13656036094319016335
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 2) 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (2 - (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ)) (-1)

end

end A035254.P13656036094319016335

namespace A035254

/-- `xor(2-comp[C(n+2, 2)], -1)` -/
def P13656036094319016335.Spec : Prop :=
  ∀ n, P13656036094319016335.a n = A035254 n

end A035254

/-! ## A035254.P853114352131294689

`xor(xor(comp[∑[n+1]], -1)+3, -1)`
-/

namespace A035254.P853114352131294689
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (Int.xor (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) (-1) + 3) (-1)

end

end A035254.P853114352131294689

namespace A035254

/-- `xor(xor(comp[∑[n+1]], -1)+3, -1)` -/
def P853114352131294689.Spec : Prop :=
  ∀ n, P853114352131294689.a n = A035254 n

end A035254

/-! ## A035254.P7454189358507918102

`round(sqrt(2*n)+gcd(n, 2*n)-3)`
-/

namespace A035254.P7454189358507918102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (2 * n : ℝ) + ((Nat.gcd n (2 * n) : ℤ) - 3 : ℝ))

end

end A035254.P7454189358507918102

namespace A035254

/-- `round(sqrt(2*n)+gcd(n, 2*n)-3)` -/
def P7454189358507918102.Spec : Prop :=
  ∀ n, P7454189358507918102.a n = A035254 n

end A035254

/-! ## A035254.P2134181807015992534

`-xor(round(sqrt(2*n))+n-4, -1)`
-/

namespace A035254.P2134181807015992534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.xor (SequenceMachineLib.roundAway (Real.sqrt (2 * n : ℝ)) + ((n : ℤ) - 4)) (-1)

end

end A035254.P2134181807015992534

namespace A035254

/-- `-xor(round(sqrt(2*n))+n-4, -1)` -/
def P2134181807015992534.Spec : Prop :=
  ∀ n, P2134181807015992534.a n = A035254 n

end A035254

/-! ## A035254.P2200993960505381021

`record[n-(A127648(n)+2)]`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A035254

/-- `record[n-(A127648(n)+2)]` -/
def P2200993960505381021.Spec : Prop :=
  ∀ n, P2200993960505381021.a n = A035254 n

theorem P2200993960505381021.correct : P2200993960505381021.Spec := by
  intro n
  simp only [A035254]

end A035254

/-! ## A035254.P2682058901117457227

`record[n-(A131431(n)+2)]`
-/

namespace A035254.P2682058901117457227
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (A131431 n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A035254.P2682058901117457227

namespace A035254

/-- `record[n-(A131431(n)+2)]` -/
def P2682058901117457227.Spec : Prop :=
  ∀ n, P2682058901117457227.a n = A035254 n

end A035254

/-! ## A035254.P12880689947440745901

`record[n-(A174712(n)+2)]`
-/

namespace A035254.P12880689947440745901
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (A174712 n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A035254.P12880689947440745901

namespace A035254

/-- `record[n-(A174712(n)+2)]` -/
def P12880689947440745901.Spec : Prop :=
  ∀ n, P12880689947440745901.a n = A035254 n

end A035254

/-! ## A035254.P8454555912698295041

`ceil(log2(∑[A007318(n)])+n-3)`
-/

namespace A035254.P8454555912698295041
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℝ) + ((n : ℤ) - 3 : ℝ)⌉

end

end A035254.P8454555912698295041

namespace A035254

/-- `ceil(log2(∑[A007318(n)])+n-3)` -/
def P8454555912698295041.Spec : Prop :=
  ∀ n, P8454555912698295041.a n = A035254 n

end A035254

/-! ## A035254.P11092496302894038915

`Δ[A035253(n)]`
-/

namespace A035254.P11092496302894038915
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035253 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A035254.P11092496302894038915

namespace A035254

/-- `Δ[A035253(n)]` -/
def P11092496302894038915.Spec : Prop :=
  ∀ n, P11092496302894038915.a n = A035254 n

end A035254

/-! ## A035254.P17734162922362445637

`record[n-(A131427(n)+2)]`
-/

namespace A035254.P17734162922362445637
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (A131427 n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A035254.P17734162922362445637

namespace A035254

/-- `record[n-(A131427(n)+2)]` -/
def P17734162922362445637.Spec : Prop :=
  ∀ n, P17734162922362445637.a n = A035254 n

end A035254

/-! ## A035254.P9882327186579094542

`record[A066181(n+1)-4]`
-/

namespace A035254.P9882327186579094542
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066181 (n + 1) - 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A035254.P9882327186579094542

namespace A035254

/-- `record[A066181(n+1)-4]` -/
def P9882327186579094542.Spec : Prop :=
  ∀ n, P9882327186579094542.a n = A035254 n

end A035254

/-! ## A035254.P3898659667034039562

`record[n-(A130123(n)+2)]`
-/

namespace A035254.P3898659667034039562
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (A130123 n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A035254.P3898659667034039562

namespace A035254

/-- `record[n-(A130123(n)+2)]` -/
def P3898659667034039562.Spec : Prop :=
  ∀ n, P3898659667034039562.a n = A035254 n

end A035254

/-! ## A035254.P1319330923487271263

`record[n-(A134309(n)+2)]`
-/

namespace A035254.P1319330923487271263
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (A134309 n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A035254.P1319330923487271263

namespace A035254

/-- `record[n-(A134309(n)+2)]` -/
def P1319330923487271263.Spec : Prop :=
  ∀ n, P1319330923487271263.a n = A035254 n

end A035254

/-! ## A035254.P15308300659371848344

`record[n-(A134402(n)+2)]`
-/

namespace A035254.P15308300659371848344
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (A134402 n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A035254.P15308300659371848344

namespace A035254

/-- `record[n-(A134402(n)+2)]` -/
def P15308300659371848344.Spec : Prop :=
  ∀ n, P15308300659371848344.a n = A035254 n

end A035254

/-! ## A035254.P14878143846577858483

`record[n-(A136521(n)+2)]`
-/

namespace A035254.P14878143846577858483
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (A136521 n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A035254.P14878143846577858483

namespace A035254

/-- `record[n-(A136521(n)+2)]` -/
def P14878143846577858483.Spec : Prop :=
  ∀ n, P14878143846577858483.a n = A035254 n

end A035254

/-! ## A035254.P5389473361011878369

`record[n-(A127773(n+1)+2)]`
-/

namespace A035254.P5389473361011878369
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (A127773 (n + 1) + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A035254.P5389473361011878369

namespace A035254

/-- `record[n-(A127773(n+1)+2)]` -/
def P5389473361011878369.Spec : Prop :=
  ∀ n, P5389473361011878369.a n = A035254 n

end A035254

/-! ## A035254.P18090900594686811228

`record[n-(A127775(n+1)+2)]`
-/

namespace A035254.P18090900594686811228
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (A127775 (n + 1) + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A035254.P18090900594686811228

namespace A035254

/-- `record[n-(A127775(n+1)+2)]` -/
def P18090900594686811228.Spec : Prop :=
  ∀ n, P18090900594686811228.a n = A035254 n

end A035254

/-! ## A035254.P10694571044595558980

`record[n-(A131436(n+1)+2)]`
-/

namespace A035254.P10694571044595558980
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (A131436 (n + 1) + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A035254.P10694571044595558980

namespace A035254

/-- `record[n-(A131436(n+1)+2)]` -/
def P10694571044595558980.Spec : Prop :=
  ∀ n, P10694571044595558980.a n = A035254 n

end A035254

/-!
# A035255: Indices of the nonzero terms in expansion of Dirichlet series Product_p (1-(Kronecker(m,p)+1)*p^(-s)+Kronecker(m,p)*p^(-2s))^(-1) for m= 11.

The programs for A035255, there is no canonical definition to state claims against.
-/

/-! ## A035255.P2711056185154653264

`lt[0, A035193(n+1)]+1`
-/

namespace A035255.P2711056185154653264
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035193 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A035255.P2711056185154653264

/-! ## A035255.P8417926256646176050

`record[(n+1)*A178334(A035193(n+2))]+1`
-/

namespace A035255.P8417926256646176050
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A178334 (A035193 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + 1

end

end A035255.P8417926256646176050

/-! ## A035255.P6363292127282492305

`record[A000027(n+1)*A178334(A035193(n+1))]`
-/

namespace A035255.P6363292127282492305
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (n + 1) * A178334 (A035193 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A035255.P6363292127282492305

/-! ## A035255.P14468727063801740721

`record[(A005408(n)-n)*A178334(A035193(n+1))]`
-/

namespace A035255.P14468727063801740721
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A005408 n - (n : ℤ)) * A178334 (A035193 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A035255.P14468727063801740721

/-! ## A035255.P9476827647851429519

`lt[A000007(n), A035193(A028310(n))]`
-/

namespace A035255.P9476827647851429519
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035193 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A035255.P9476827647851429519

/-! ## A035255.P17674844673063836703

`record[A008619(2*n)*A178334(A035193(n+1))]`
-/

namespace A035255.P17674844673063836703
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (2 * n) * A178334 (A035193 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A035255.P17674844673063836703

/-!
# A035256: Positive integers of the form x^2+3xy-y^2.

The programs for A035256, the canonical program `A035256.P18313884839867375401` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A035256 has offset 1).

The definition of A035256 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2036 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A035256.P18313884839867375401

`lt[0, ∑{d}[n+1, #^6]%13]+1`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A035256

/-- `lt[0, ∑{d}[n+1, #^6]%13]+1` -/
def P18313884839867375401.Spec : Prop :=
  ∀ n, (P18313884839867375401.a n : ℤ) = A035256 (n + 1)

theorem P18313884839867375401.correct : P18313884839867375401.Spec := by
  intro n
  simp only [A035256, Nat.add_sub_cancel]

end A035256

/-! ## A035256.P18308966379338780503

`lt[0, A035195(1+n)]+1`
-/

namespace A035256.P18308966379338780503
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035195 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A035256.P18308966379338780503

namespace A035256

/-- `lt[0, A035195(1+n)]+1` -/
def P18308966379338780503.Spec : Prop :=
  ∀ n, (P18308966379338780503.a n : ℤ) = A035256 (n + 1)

end A035256

/-! ## A035256.P14106224429814113672

`lt[0, A352553(n+1)]+1`
-/

namespace A035256.P14106224429814113672
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352553 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A035256.P14106224429814113672

namespace A035256

/-- `lt[0, A352553(n+1)]+1` -/
def P14106224429814113672.Spec : Prop :=
  ∀ n, (P14106224429814113672.a n : ℤ) = A035256 (n + 1)

end A035256

/-! ## A035256.P636691851141225505

`lt[A000038(n), A035195(A028310(n))]`
-/

namespace A035256.P636691851141225505
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035195 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A035256.P636691851141225505

namespace A035256

/-- `lt[A000038(n), A035195(A028310(n))]` -/
def P636691851141225505.Spec : Prop :=
  ∀ n, (P636691851141225505.a n : ℤ) = A035256 (n + 1)

end A035256

/-! ## A035256.P15988165891502837371

`lt[A000007(n), A035195(A028310(n))]`
-/

namespace A035256.P15988165891502837371
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035195 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A035256.P15988165891502837371

namespace A035256

/-- `lt[A000007(n), A035195(A028310(n))]` -/
def P15988165891502837371.Spec : Prop :=
  ∀ n, (P15988165891502837371.a n : ℤ) = A035256 (n + 1)

end A035256

/-! ## A035256.P7484558590841384934

`comp[xor(n+1, -A035195(n+1))-1]+1`
-/

namespace A035256.P7484558590841384934
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n + 1 : ℤ) (-A035195 (n + 1)) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A035256.P7484558590841384934

namespace A035256

/-- `comp[xor(n+1, -A035195(n+1))-1]+1` -/
def P7484558590841384934.Spec : Prop :=
  ∀ n, (P7484558590841384934.a n : ℤ) = A035256 (n + 1)

end A035256

/-! ## A035256.P13411998714298958697

`lt[1, A035195(A008574(n)-n)]`
-/

namespace A035256.P13411998714298958697
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035195 (A008574 n - (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A035256.P13411998714298958697

namespace A035256

/-- `lt[1, A035195(A008574(n)-n)]` -/
def P13411998714298958697.Spec : Prop :=
  ∀ n, (P13411998714298958697.a n : ℤ) = A035256 (n + 1)

end A035256

/-! ## A035256.P7386050447143121604

`lt[A000038(n), A035195(A008574(n))]`
-/

namespace A035256.P7386050447143121604
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035195 (A008574 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A035256.P7386050447143121604

namespace A035256

/-- `lt[A000038(n), A035195(A008574(n))]` -/
def P7386050447143121604.Spec : Prop :=
  ∀ n, (P7386050447143121604.a n : ℤ) = A035256 (n + 1)

end A035256

/-! ## A035256.P17116258325537072994

`lt[1, A035195(A008574(3*n))]`
-/

namespace A035256.P17116258325537072994
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035195 (A008574 (3 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A035256.P17116258325537072994

namespace A035256

/-- `lt[1, A035195(A008574(3*n))]` -/
def P17116258325537072994.Spec : Prop :=
  ∀ n, (P17116258325537072994.a n : ℤ) = A035256 (n + 1)

end A035256

/-!
# A035257: Indices of the nonzero terms in expansion of Dirichlet series Product_p (1-(Kronecker(m,p)+1)*p^(-s)+Kronecker(m,p)*p^(-2s))^(-1) for m= 14.

The programs for A035257, there is no canonical definition to state claims against.
-/

/-! ## A035257.P4998960131132797792

`lt[0, A035196(1+n)]+1`
-/

namespace A035257.P4998960131132797792
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035196 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A035257.P4998960131132797792

/-! ## A035257.P13881297123924144060

`lt[1, A035196(A008706(n))]`
-/

namespace A035257.P13881297123924144060
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035196 (A008706 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A035257.P13881297123924144060

/-! ## A035257.P8195178294424809933

`eq[A000007(n), A254377(A158666(n))]`
-/

namespace A035257.P8195178294424809933
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254377 (A158666 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A035257.P8195178294424809933

/-! ## A035257.P11015855659771652772

`eq[A000038(n), A254377(A158666(n))]`
-/

namespace A035257.P11015855659771652772
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254377 (A158666 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A035257.P11015855659771652772

/-! ## A035257.P16447663149868601870

`eq[A000005(n²+1)%2, A254377(A158666(n))]`
-/

namespace A035257.P16447663149868601870
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000005 (n ^ 2 + 1)) 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254377 (A158666 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A035257.P16447663149868601870

/-!
# A035258: Positive integers of the form 2x^2+xy-2y^2 (discriminant 17).

The programs for A035258, the canonical program `A035258.P2797036612857823571` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A035258 has offset 1).

The definition of A035258 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2281 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A035258.P2797036612857823571

`lt[0, A035199(n+1)]+1`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A035258

/-- `lt[0, A035199(n+1)]+1` -/
def P2797036612857823571.Spec : Prop :=
  ∀ n, (P2797036612857823571.a n : ℤ) = A035258 (n + 1)

theorem P2797036612857823571.correct : P2797036612857823571.Spec := by
  intro n
  simp only [A035258, Nat.add_sub_cancel]

end A035258

/-! ## A035258.P4858288323517995274

`lt[0, A352554(n+1)]+1`
-/

namespace A035258.P4858288323517995274
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352554 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A035258.P4858288323517995274

namespace A035258

/-- `lt[0, A352554(n+1)]+1` -/
def P4858288323517995274.Spec : Prop :=
  ∀ n, (P4858288323517995274.a n : ℤ) = A035258 (n + 1)

end A035258

/-! ## A035258.P3339120477075060677

`lt[A000038(n), A035199(A028310(n))]`
-/

namespace A035258.P3339120477075060677
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035199 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A035258.P3339120477075060677

namespace A035258

/-- `lt[A000038(n), A035199(A028310(n))]` -/
def P3339120477075060677.Spec : Prop :=
  ∀ n, (P3339120477075060677.a n : ℤ) = A035258 (n + 1)

end A035258

/-! ## A035258.P16510115437206943296

`lt[1, A035199(A004277(n))]`
-/

namespace A035258.P16510115437206943296
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035199 (A004277 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A035258.P16510115437206943296

namespace A035258

/-- `lt[1, A035199(A004277(n))]` -/
def P16510115437206943296.Spec : Prop :=
  ∀ n, (P16510115437206943296.a n : ℤ) = A035258 (n + 1)

end A035258

/-! ## A035258.P1515970887639737178

`lt[1, A035199(A028310(2*n))]`
-/

namespace A035258.P1515970887639737178
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035199 (A028310 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A035258.P1515970887639737178

namespace A035258

/-- `lt[1, A035199(A028310(2*n))]` -/
def P1515970887639737178.Spec : Prop :=
  ∀ n, (P1515970887639737178.a n : ℤ) = A035258 (n + 1)

end A035258

/-! ## A035258.P17250656996402975258

`lt[1, A035199(A028310(n)+n)]`
-/

namespace A035258.P17250656996402975258
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035199 (A028310 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A035258.P17250656996402975258

namespace A035258

/-- `lt[1, A035199(A028310(n)+n)]` -/
def P17250656996402975258.Spec : Prop :=
  ∀ n, (P17250656996402975258.a n : ℤ) = A035258 (n + 1)

end A035258

/-! ## A035258.P3554217831971741923

`lt[1, A035199(A008574(n))]`
-/

namespace A035258.P3554217831971741923
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035199 (A008574 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A035258.P3554217831971741923

namespace A035258

/-- `lt[1, A035199(A008574(n))]` -/
def P3554217831971741923.Spec : Prop :=
  ∀ n, (P3554217831971741923.a n : ℤ) = A035258 (n + 1)

end A035258

/-! ## A035258.P1885850530045486822

`lt[2, A035199(A130824(n)+2)]`
-/

namespace A035258.P1885850530045486822
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035199 (A130824 n + 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A035258.P1885850530045486822

namespace A035258

/-- `lt[2, A035199(A130824(n)+2)]` -/
def P1885850530045486822.Spec : Prop :=
  ∀ n, (P1885850530045486822.a n : ℤ) = A035258 (n + 1)

end A035258

/-!
# A035259: Indices of the nonzero terms in expansion of Dirichlet series Product_p (1-(Kronecker(m,p)+1)*p^(-s)+Kronecker(m,p)*p^(-2s))^(-1) for m= 20.

The programs for A035259, the canonical program `A035259.P362125442738094677` is in `Seq.B005.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A035259 has offset 1).

The definition of A035259 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2785 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A035259.P362125442738094677

`lt[0, A035202(n+1)]+1`

The canonical program, it is in `Seq.B005.C000`.
-/

namespace A035259

/-- `lt[0, A035202(n+1)]+1` -/
def P362125442738094677.Spec : Prop :=
  ∀ n, (P362125442738094677.a n : ℤ) = A035259 (n + 1)

theorem P362125442738094677.correct : P362125442738094677.Spec := by
  intro n
  simp only [A035259, Nat.add_sub_cancel]

end A035259

/-! ## A035259.P7936711048261761134

`lt[1, exp(a(A035202(n)))]` with `a(0)=-4, a(1)=2, a(2)=4`
-/

namespace A035259.P7936711048261761134
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℝ := SequenceMachineLib.rec [-4, 2, 4] fun n f2 =>
  Real.exp (f2 (A035202 n).toNat)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℝ) < f2 j) n

end

end A035259.P7936711048261761134

namespace A035259

/-- `lt[1, exp(a(A035202(n)))]` -/
def P7936711048261761134.Spec : Prop :=
  ∀ n, (P7936711048261761134.a n : ℤ) = A035259 (n + 1)

end A035259

/-! ## A035259.P10018129994970340351

`eq[1, A000010(a(A035202(n)))]` with `a(0)=3, a(1)=1`
-/

namespace A035259.P10018129994970340351
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [3, 1] fun n f2 =>
  A000010 (f2 (A035202 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035259.P10018129994970340351

namespace A035259

/-- `eq[1, A000010(a(A035202(n)))]` -/
def P10018129994970340351.Spec : Prop :=
  ∀ n, (P10018129994970340351.a n : ℤ) = A035259 (n + 1)

end A035259

/-! ## A035259.P1868838500140312303

`eq[1, A007318(a(A035202(n)))]` with `a(0)=4, a(1)=1`
-/

namespace A035259.P1868838500140312303
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [4, 1] fun n f2 =>
  A007318 (f2 (A035202 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035259.P1868838500140312303

namespace A035259

/-- `eq[1, A007318(a(A035202(n)))]` -/
def P1868838500140312303.Spec : Prop :=
  ∀ n, (P1868838500140312303.a n : ℤ) = A035259 (n + 1)

end A035259

/-! ## A035259.P1978375399088157885

`eq[1, A047969(a(A035202(n)))]` with `a(0)=4, a(1)=1`
-/

namespace A035259.P1978375399088157885
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [4, 1] fun n f2 =>
  A047969 (f2 (A035202 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035259.P1978375399088157885

namespace A035259

/-- `eq[1, A047969(a(A035202(n)))]` -/
def P1978375399088157885.Spec : Prop :=
  ∀ n, (P1978375399088157885.a n : ℤ) = A035259 (n + 1)

end A035259

/-! ## A035259.P8206766396119633256

`eq[1, A085056(a(A035202(n)))]` with `a(0)=4, a(1)=1`
-/

namespace A035259.P8206766396119633256
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [4, 1] fun n f2 =>
  A085056 (f2 (A035202 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035259.P8206766396119633256

namespace A035259

/-- `eq[1, A085056(a(A035202(n)))]` -/
def P8206766396119633256.Spec : Prop :=
  ∀ n, (P8206766396119633256.a n : ℤ) = A035259 (n + 1)

end A035259

/-! ## A035259.P15166037048096967167

`eq[1, A110654(a(A035202(n)))]` with `a(0)=4, a(1)=1`
-/

namespace A035259.P15166037048096967167
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [4, 1] fun n f2 =>
  A110654 (f2 (A035202 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035259.P15166037048096967167

namespace A035259

/-- `eq[1, A110654(a(A035202(n)))]` -/
def P15166037048096967167.Spec : Prop :=
  ∀ n, (P15166037048096967167.a n : ℤ) = A035259 (n + 1)

end A035259

/-! ## A035259.P5496131352282546051

`eq[1, A014802(a(A035202(n))²)]` with `a(0)=4, a(1)=1`
-/

namespace A035259.P5496131352282546051
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [4, 1] fun n f2 =>
  A014802 (f2 (A035202 n).toNat ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035259.P5496131352282546051

namespace A035259

/-- `eq[1, A014802(a(A035202(n))²)]` -/
def P5496131352282546051.Spec : Prop :=
  ∀ n, (P5496131352282546051.a n : ℤ) = A035259 (n + 1)

end A035259

/-! ## A035259.P16342434673388516144

`eq[1, A055642(a(A035202(n))²)]` with `a(0)=4, a(1)=1`
-/

namespace A035259.P16342434673388516144
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [4, 1] fun n f2 =>
  A055642 (f2 (A035202 n).toNat ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035259.P16342434673388516144

namespace A035259

/-- `eq[1, A055642(a(A035202(n))²)]` -/
def P16342434673388516144.Spec : Prop :=
  ∀ n, (P16342434673388516144.a n : ℤ) = A035259 (n + 1)

end A035259

/-! ## A035259.P11241667664122431090

`eq[1, A000045(a(A035202(n))²)]` with `a(0)=4, a(1)=1`
-/

namespace A035259.P11241667664122431090
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [4, 1] fun n f2 =>
  A000045 (f2 (A035202 n).toNat ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035259.P11241667664122431090

namespace A035259

/-- `eq[1, A000045(a(A035202(n))²)]` -/
def P11241667664122431090.Spec : Prop :=
  ∀ n, (P11241667664122431090.a n : ℤ) = A035259 (n + 1)

end A035259

/-!
# A035260: Indices of the nonzero terms in expansion of Dirichlet series Product_p (1-(Kronecker(m,p)+1)*p^(-s)+Kronecker(m,p)*p^(-2s))^(-1) for m= 21.

The programs for A035260, the canonical program `A035260.P8230170079242942838` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A035260 has offset 1).

The definition of A035260 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2615 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A035260.P8230170079242942838

`lt[0, A035203(n+1)]+1`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A035260

/-- `lt[0, A035203(n+1)]+1` -/
def P8230170079242942838.Spec : Prop :=
  ∀ n, (P8230170079242942838.a n : ℤ) = A035260 (n + 1)

theorem P8230170079242942838.correct : P8230170079242942838.Spec := by
  intro n
  simp only [A035260, Nat.add_sub_cancel]

end A035260

/-! ## A035260.P17086969249888681049

`lt[0, A352555(n+1)]+1`
-/

namespace A035260.P17086969249888681049
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352555 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A035260.P17086969249888681049

namespace A035260

/-- `lt[0, A352555(n+1)]+1` -/
def P17086969249888681049.Spec : Prop :=
  ∀ n, (P17086969249888681049.a n : ℤ) = A035260 (n + 1)

end A035260

/-! ## A035260.P1417248791556372332

`eq[1, A000006(a(A035203(n)))]` with `a(0)=3, a(1)=1`
-/

namespace A035260.P1417248791556372332
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [3, 1] fun n f2 =>
  A000006 (f2 (A035203 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035260.P1417248791556372332

namespace A035260

/-- `eq[1, A000006(a(A035203(n)))]` -/
def P1417248791556372332.Spec : Prop :=
  ∀ n, (P1417248791556372332.a n : ℤ) = A035260 (n + 1)

end A035260

/-! ## A035260.P183924217712252195

`eq[1, A000009(a(A035203(n)))]` with `a(0)=3, a(1)=1`
-/

namespace A035260.P183924217712252195
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [3, 1] fun n f2 =>
  A000009 (f2 (A035203 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035260.P183924217712252195

namespace A035260

/-- `eq[1, A000009(a(A035203(n)))]` -/
def P183924217712252195.Spec : Prop :=
  ∀ n, (P183924217712252195.a n : ℤ) = A035260 (n + 1)

end A035260

/-! ## A035260.P9401685848915552274

`eq[1, A000010(a(A035203(n)))]` with `a(0)=3, a(1)=1`
-/

namespace A035260.P9401685848915552274
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [3, 1] fun n f2 =>
  A000010 (f2 (A035203 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035260.P9401685848915552274

namespace A035260

/-- `eq[1, A000010(a(A035203(n)))]` -/
def P9401685848915552274.Spec : Prop :=
  ∀ n, (P9401685848915552274.a n : ℤ) = A035260 (n + 1)

end A035260

/-! ## A035260.P7796399176584237993

`eq[1, A000045(a(A035203(n)))]` with `a(0)=3, a(1)=1`
-/

namespace A035260.P7796399176584237993
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [3, 1] fun n f2 =>
  A000045 (f2 (A035203 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035260.P7796399176584237993

namespace A035260

/-- `eq[1, A000045(a(A035203(n)))]` -/
def P7796399176584237993.Spec : Prop :=
  ∀ n, (P7796399176584237993.a n : ℤ) = A035260 (n + 1)

end A035260

/-! ## A035260.P10373111732812014812

`eq[1, A007318(a(A035203(n)))]` with `a(0)=4, a(1)=1`
-/

namespace A035260.P10373111732812014812
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [4, 1] fun n f2 =>
  A007318 (f2 (A035203 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035260.P10373111732812014812

namespace A035260

/-- `eq[1, A007318(a(A035203(n)))]` -/
def P10373111732812014812.Spec : Prop :=
  ∀ n, (P10373111732812014812.a n : ℤ) = A035260 (n + 1)

end A035260

/-! ## A035260.P2486240776348674561

`lt[1, A035203(A008706(n))]`
-/

namespace A035260.P2486240776348674561
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035203 (A008706 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A035260.P2486240776348674561

namespace A035260

/-- `lt[1, A035203(A008706(n))]` -/
def P2486240776348674561.Spec : Prop :=
  ∀ n, (P2486240776348674561.a n : ℤ) = A035260 (n + 1)

end A035260

/-!
# A035261: Indices of the nonzero terms in expansion of Dirichlet series Product_p (1-(Kronecker(m,p)+1)*p^(-s)+Kronecker(m,p)*p^(-2s))^(-1) for m= 23.

The programs for A035261, there is no canonical definition to state claims against.
-/

/-! ## A035261.P16557920896895403897

`lt[0, A035205(1+n)]+1`
-/

namespace A035261.P16557920896895403897
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035205 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A035261.P16557920896895403897

/-! ## A035261.P1868786516908422557

`eq[0, ceil(A035205(n+1)/A146081(n))-1]+1`
-/

namespace A035261.P1868786516908422557
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A035205 (n + 1) : ℚ) / (A146081 n : ℚ)⌉ - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A035261.P1868786516908422557

/-! ## A035261.P9985643438289247433

`eq[0, ceil(A035205(n+1)/A000040(n+1))-1]+1`
-/

namespace A035261.P9985643438289247433
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A035205 (n + 1) : ℚ) / (A000040 (n + 1) : ℚ)⌉ - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A035261.P9985643438289247433

/-! ## A035261.P112359921910375341

`eq[0, ceil(A035205(n+1)/A003990(n+1))-1]+1`
-/

namespace A035261.P112359921910375341
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A035205 (n + 1) : ℚ) / (A003990 (n + 1) : ℚ)⌉ - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A035261.P112359921910375341

/-! ## A035261.P3153334168249267472

`lt[1, A035205(A022144(n))]`
-/

namespace A035261.P3153334168249267472
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035205 (A022144 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A035261.P3153334168249267472

/-!
# A035262: Indices of the nonzero terms in expansion of Dirichlet series Product_p (1-(Kronecker(m,p)+1)*p^(-s)+Kronecker(m,p)*p^(-2s))^(-1) for m= 26.

The programs for A035262, there is no canonical definition to state claims against.
-/

/-! ## A035262.P4575347404944548568

`lt[0, A035208(1+n)]+1`
-/

namespace A035262.P4575347404944548568
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035208 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A035262.P4575347404944548568

/-! ## A035262.P17447924514222858962

`eq[0, A000038(A035208(n+1)²)]+1`
-/

namespace A035262.P17447924514222858962
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 (A035208 (n + 1) ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A035262.P17447924514222858962

/-! ## A035262.P4759248477720440671

`eq[1, A331591(A035208(1+n)+1)]+1`
-/

namespace A035262.P4759248477720440671
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331591 (A035208 (1 + n) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A035262.P4759248477720440671

/-! ## A035262.P15800913240715796100

`lt[A023241(∑[log2(gcd(2, n))]), A170772(2*n)]`
-/

namespace A035262.P15800913240715796100
noncomputable section

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (Nat.gcd 2 n : ℝ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023241 (SequenceMachineLib.roundAway (∑ j ∈ Finset.range (n + 1), f2 j)).toNat

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A170772 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f3 j) n

end

end A035262.P15800913240715796100

/-! ## A035262.P11026951408864264109

`eq[1, A294018(A332815(n))]`
-/

namespace A035262.P11026951408864264109
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294018 (A332815 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A035262.P11026951408864264109

/-!
# A035263: Trajectory of 1 under the morphism 0 -> 11, 1 -> 10; parity of 2-adic valuation of 2n: a(n) = A000035(A001511(n)).

The programs for A035263, the canonical program `A035263.P6825362395192920526` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A035263 has offset 1).

The definition of A035263 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000035(A001511(n+1))` (program `A035263.P6825362395192920526`, by `A035263.P6825362395192920526.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A035263.P6388373621150412888

`1-val(n+1, 2)%2`
-/

namespace A035263.P6388373621150412888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((SequenceMachineLib.valuation (n + 1) 2 % 2 : ℕ) : ℤ)

end

end A035263.P6388373621150412888

namespace A035263

/-- `1-val(n+1, 2)%2` -/
def P6388373621150412888.Spec : Prop :=
  ∀ n, P6388373621150412888.a n = A035263 (n + 1)

end A035263

/-! ## A035263.P17543126991454235598

`abs(a(n-1)-a(floor((n+1)/2)-1))` with `a(0)=1`
-/

namespace A035263.P17543126991454235598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  |a (n - 1) - a (⌊(n + 1 : ℚ) / 2⌋ - 1).toNat|

end

end A035263.P17543126991454235598

namespace A035263

/-- `abs(a(n-1)-a(floor((n+1)/2)-1))` -/
def P17543126991454235598.Spec : Prop :=
  ∀ n, P17543126991454235598.a n = A035263 (n + 1)

end A035263

/-! ## A035263.P5401425862659816912

`a(n-1)-(-1)^(n+1)*a(floor((n+1)/2)-1)` with `a(0)=1`
-/

namespace A035263.P5401425862659816912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) - (-1) ^ (n + 1) * a (⌊(n + 1 : ℚ) / 2⌋ - 1).toNat

end

end A035263.P5401425862659816912

namespace A035263

/-- `a(n-1)-(-1)^(n+1)*a(floor((n+1)/2)-1)` -/
def P5401425862659816912.Spec : Prop :=
  ∀ n, P5401425862659816912.a n = A035263 (n + 1)

end A035263

/-! ## A035263.P13972597620537632110

`1-A096268(n)`
-/

namespace A035263.P13972597620537632110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A096268 n

end

end A035263.P13972597620537632110

namespace A035263

/-- `1-A096268(n)` -/
def P13972597620537632110.Spec : Prop :=
  ∀ n, P13972597620537632110.a n = A035263 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13972597620537632110.correct : P13972597620537632110.Spec := by
  intro n
  simp only [A035263, Nat.add_sub_cancel, A035263.P13972597620537632110.a, A035263.P6825362395192920526.a, A000035, A000035.P2023072528413494694.a, A001511, A001511.P17146462531039486101.a, A096268, A096268.P10327595005272142114.a, A006519, A006519.P10435570611646570274.a, A171977, A171977.P14092944863121073856.a, A038712, A038712.P3404197303190209645.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A035263

/-! ## A035263.P7842390129649882371

`2-A056832(n+1)`
-/

namespace A035263.P7842390129649882371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A056832 (n + 1)

end

end A035263.P7842390129649882371

namespace A035263

/-- `2-A056832(n+1)` -/
def P7842390129649882371.Spec : Prop :=
  ∀ n, P7842390129649882371.a n = A035263 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7842390129649882371.correct : P7842390129649882371.Spec := by
  intro n
  simp only [A035263, Nat.add_sub_cancel, A035263.P7842390129649882371.a, A035263.P6825362395192920526.a, A000035, A000035.P2023072528413494694.a, A001511, A001511.P17146462531039486101.a, A056832, A056832.P3449662837231089589.a, A006519, A006519.P10435570611646570274.a, A171977, A171977.P14092944863121073856.a, A038712, A038712.P3404197303190209645.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A035263

/-! ## A035263.P12770907829057380757

`A038712(n+1)%3`
-/

namespace A035263.P12770907829057380757
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A038712 (n + 1)) 3

end

end A035263.P12770907829057380757

namespace A035263

/-- `A038712(n+1)%3` -/
def P12770907829057380757.Spec : Prop :=
  ∀ n, P12770907829057380757.a n = A035263 (n + 1)

end A035263

/-! ## A035263.P3584560004974032630

`(5-A089608(n+1))/4`
-/

namespace A035263.P3584560004974032630
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (5 - A089608 (n + 1) : ℚ) / 4

end

end A035263.P3584560004974032630

namespace A035263

/-- `(5-A089608(n+1))/4` -/
def P3584560004974032630.Spec : Prop :=
  ∀ n, P3584560004974032630.a n = (A035263 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P3584560004974032630.correct : P3584560004974032630.Spec := by
  intro n
  simp only [A035263, Nat.add_sub_cancel, A035263.P3584560004974032630.a, A035263.P6825362395192920526.a, A000035, A000035.P2023072528413494694.a, A001511, A001511.P17146462531039486101.a, A089608, A089608.P1685059396836438671.a, A006519, A006519.P10435570611646570274.a, A171977, A171977.P14092944863121073856.a, A038712, A038712.P3404197303190209645.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A035263

/-! ## A035263.P6825362395192920526

`A000035(A001511(n+1))`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A035263

/-- `A000035(A001511(n+1))` -/
def P6825362395192920526.Spec : Prop :=
  ∀ n, P6825362395192920526.a n = A035263 (n + 1)

theorem P6825362395192920526.correct : P6825362395192920526.Spec := by
  intro n
  simp only [A035263, Nat.add_sub_cancel]

end A035263

/-! ## A035263.P1463785069012039310

`xor(n, n+1)%3`
-/

namespace A035263.P1463785069012039310
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (n + 1) % 3

end

end A035263.P1463785069012039310

namespace A035263

/-- `xor(n, n+1)%3` -/
def P1463785069012039310.Spec : Prop :=
  ∀ n, (P1463785069012039310.a n : ℤ) = A035263 (n + 1)

end A035263

/-! ## A035263.P10973293787248281014

`log2(gcd(2, val(n+1, 2)))`
-/

namespace A035263.P10973293787248281014
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (Nat.gcd 2 (SequenceMachineLib.valuation (n + 1) 2) : ℝ)

end

end A035263.P10973293787248281014

namespace A035263

/-- `log2(gcd(2, val(n+1, 2)))` -/
def P10973293787248281014.Spec : Prop :=
  ∀ n, P10973293787248281014.a n = (A035263 (n + 1) : ℝ)

end A035263

/-! ## A035263.P15543977242402836644

`abs(Δ[char[xor(n, 2*n)]])`
-/

namespace A035263.P15543977242402836644
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (2 * n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(f1 (n + 1) : ℤ) - (f1 n : ℤ)|

end

end A035263.P15543977242402836644

namespace A035263

/-- `abs(Δ[char[xor(n, 2*n)]])` -/
def P15543977242402836644.Spec : Prop :=
  ∀ n, P15543977242402836644.a n = A035263 (n + 1)

end A035263

/-! ## A035263.P13890438967213708612

`Δ[char[xor(n, 2*n)]]²`
-/

namespace A035263.P13890438967213708612
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (2 * n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) ^ 2

end

end A035263.P13890438967213708612

namespace A035263

/-- `Δ[char[xor(n, 2*n)]]²` -/
def P13890438967213708612.Spec : Prop :=
  ∀ n, P13890438967213708612.a n = A035263 (n + 1)

end A035263

/-! ## A035263.P2441555491468899197

`dr(Δ[char[xor(n, 2*n)]])`
-/

namespace A035263.P2441555491468899197
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (2 * n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A035263.P2441555491468899197

namespace A035263

/-- `dr(Δ[char[xor(n, 2*n)]])` -/
def P2441555491468899197.Spec : Prop :=
  ∀ n, (P2441555491468899197.a n : ℤ) = A035263 (n + 1)

end A035263

/-! ## A035263.P1128651986671039043

`(val(n+1, 2)+1)%2`
-/

namespace A035263.P1128651986671039043
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.valuation (n + 1) 2 + 1) % 2

end

end A035263.P1128651986671039043

namespace A035263

/-- `(val(n+1, 2)+1)%2` -/
def P1128651986671039043.Spec : Prop :=
  ∀ n, (P1128651986671039043.a n : ℤ) = A035263 (n + 1)

end A035263

/-! ## A035263.P9388276583411925877

`and(1, val(n+1, 2)+1)`
-/

namespace A035263.P9388276583411925877
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 (SequenceMachineLib.valuation (n + 1) 2 + 1)

end

end A035263.P9388276583411925877

namespace A035263

/-- `and(1, val(n+1, 2)+1)` -/
def P9388276583411925877.Spec : Prop :=
  ∀ n, (P9388276583411925877.a n : ℤ) = A035263 (n + 1)

end A035263

/-! ## A035263.P4576436774034110609

`val(or(2, val(n+1, 2)), 2)`
-/

namespace A035263.P4576436774034110609
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (Nat.lor 2 (SequenceMachineLib.valuation (n + 1) 2)) 2

end

end A035263.P4576436774034110609

namespace A035263

/-- `val(or(2, val(n+1, 2)), 2)` -/
def P4576436774034110609.Spec : Prop :=
  ∀ n, (P4576436774034110609.a n : ℤ) = A035263 (n + 1)

end A035263

/-! ## A035263.P9386196268871768366

`or(n, -(n+2))²%3`
-/

namespace A035263.P9386196268871768366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Int.lor (n : ℤ) (-(n + 2 : ℤ)) ^ 2) 3

end

end A035263.P9386196268871768366

namespace A035263

/-- `or(n, -(n+2))²%3` -/
def P9386196268871768366.Spec : Prop :=
  ∀ n, P9386196268871768366.a n = A035263 (n + 1)

end A035263

/-! ## A035263.P16940837571710214366

`Δ[or(n, n+1)]²%3`
-/

namespace A035263.P16940837571710214366
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor n (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (((f1 (n + 1) : ℤ) - (f1 n : ℤ)) ^ 2) 3

end

end A035263.P16940837571710214366

namespace A035263

/-- `Δ[or(n, n+1)]²%3` -/
def P16940837571710214366.Spec : Prop :=
  ∀ n, P16940837571710214366.a n = A035263 (n + 1)

end A035263

/-! ## A035263.P9636522386031533694

`Δ[n-a(floor(n/2))]` with `a(0)=0`
-/

namespace A035263.P9636522386031533694
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  (n : ℤ) - f1 ⌊(n : ℚ) / 2⌋.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A035263.P9636522386031533694

namespace A035263

/-- `Δ[n-a(floor(n/2))]` -/
def P9636522386031533694.Spec : Prop :=
  ∀ n, P9636522386031533694.a n = A035263 (n + 1)

end A035263

/-!
# A035264: Indices of the nonzero terms in expansion of Dirichlet series Product_p (1-(Kronecker(m,p)+1)*p^(-s)+Kronecker(m,p)*p^(-2s))^(-1) for m = 29.

The programs for A035264, the canonical program `A035264.P12784958108886998908` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A035264 has offset 1).

The definition of A035264 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1983 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A035264.P12784958108886998908

`lt[0, A035211(1+n)]+1`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A035264

/-- `lt[0, A035211(1+n)]+1` -/
def P12784958108886998908.Spec : Prop :=
  ∀ n, (P12784958108886998908.a n : ℤ) = A035264 (n + 1)

theorem P12784958108886998908.correct : P12784958108886998908.Spec := by
  intro n
  simp only [A035264, Nat.add_sub_cancel]

end A035264

/-! ## A035264.P4761944500904008978

`lt[0, A352558(n+1)]+1`
-/

namespace A035264.P4761944500904008978
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352558 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A035264.P4761944500904008978

namespace A035264

/-- `lt[0, A352558(n+1)]+1` -/
def P4761944500904008978.Spec : Prop :=
  ∀ n, (P4761944500904008978.a n : ℤ) = A035264 (n + 1)

end A035264

/-! ## A035264.P13084763776489165061

`record[(n+1)/gcd(A000040(n+1), A035211(n+1))]`
-/

namespace A035264.P13084763776489165061
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (Int.gcd (A000040 (n + 1)) (A035211 (n + 1)) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A035264.P13084763776489165061

namespace A035264

/-- `record[(n+1)/gcd(A000040(n+1), A035211(n+1))]` -/
def P13084763776489165061.Spec : Prop :=
  ∀ n, P13084763776489165061.a n = (A035264 (n + 1) : ℚ)

end A035264

/-! ## A035264.P439847782750791338

`lt[A000038(n), A035211(A028310(n))]`
-/

namespace A035264.P439847782750791338
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035211 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A035264.P439847782750791338

namespace A035264

/-- `lt[A000038(n), A035211(A028310(n))]` -/
def P439847782750791338.Spec : Prop :=
  ∀ n, (P439847782750791338.a n : ℤ) = A035264 (n + 1)

end A035264

/-! ## A035264.P9827441087922738455

`lt[A000007(n), A035211(A028310(n))]`
-/

namespace A035264.P9827441087922738455
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035211 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A035264.P9827441087922738455

namespace A035264

/-- `lt[A000007(n), A035211(A028310(n))]` -/
def P9827441087922738455.Spec : Prop :=
  ∀ n, (P9827441087922738455.a n : ℤ) = A035264 (n + 1)

end A035264

/-! ## A035264.P6535310992277957522

`lt[A000038(n), A035211(A008574(n))]`
-/

namespace A035264.P6535310992277957522
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035211 (A008574 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A035264.P6535310992277957522

namespace A035264

/-- `lt[A000038(n), A035211(A008574(n))]` -/
def P6535310992277957522.Spec : Prop :=
  ∀ n, (P6535310992277957522.a n : ℤ) = A035264 (n + 1)

end A035264

/-! ## A035264.P9615242249155983532

`lt[1, A035211(A008574(n)+n)]`
-/

namespace A035264.P9615242249155983532
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035211 (A008574 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A035264.P9615242249155983532

namespace A035264

/-- `lt[1, A035211(A008574(n)+n)]` -/
def P9615242249155983532.Spec : Prop :=
  ∀ n, (P9615242249155983532.a n : ℤ) = A035264 (n + 1)

end A035264

/-! ## A035264.P4826927532013214922

`lt[1, A035211(A008574(5*n))]`
-/

namespace A035264.P4826927532013214922
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035211 (A008574 (5 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A035264.P4826927532013214922

namespace A035264

/-- `lt[1, A035211(A008574(5*n))]` -/
def P4826927532013214922.Spec : Prop :=
  ∀ n, (P4826927532013214922.a n : ℤ) = A035264 (n + 1)

end A035264

/-!
# A035265: One half of deca-factorial numbers.

The programs for A035265, there is no canonical definition to state claims against.
-/

/-! ## A035265.P11599314899034607326

`∏[2+10*n]/2`
-/

namespace A035265.P11599314899034607326
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + 10 * n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / 2

end

end A035265.P11599314899034607326

/-! ## A035265.P2034895322686329124

`∏[a(n-1)+10]` with `a(0)=1, a(1)=12`
-/

namespace A035265.P2034895322686329124
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 12] fun n f1 =>
  f1 (n - 1) + 10

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A035265.P2034895322686329124

/-! ## A035265.P6589483193214169627

`∏[ceil(cosh(sin(n)))+10*n]`
-/

namespace A035265.P6589483193214169627
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.cosh (Real.sin (n : ℝ))⌉ + (10 * n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A035265.P6589483193214169627

/-! ## A035265.P8620289597643202004

`(2+10*n)*a(n-1)` with `a(0)=1`
-/

namespace A035265.P8620289597643202004
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  (2 + 10 * n) * a (n - 1)

end

end A035265.P8620289597643202004

/-! ## A035265.P5121237636447126593

`round(∏[record[gcd(n+3, n%10)]-1]/2)`
-/

namespace A035265.P5121237636447126593
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd (n + 3) (n % 10)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n) : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((∏ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 2)

end

end A035265.P5121237636447126593

/-!
# A035266: Indices of the nonzero terms in expansion of Dirichlet series Product_p (1-(Kronecker(m,p)+1)*p^(-s)+Kronecker(m,p)*p^(-2s))^(-1) for m= 35.

The programs for A035266, there is no canonical definition to state claims against.
-/

/-! ## A035266.P15194103757906926417

`lt[0, A035217(n+1)]+1`
-/

namespace A035266.P15194103757906926417
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035217 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A035266.P15194103757906926417

/-! ## A035266.P1007270492392376831

`eq[A124778(A325401(n)), A283318(n+1)]`
-/

namespace A035266.P1007270492392376831
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124778 (A325401 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283318 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A035266.P1007270492392376831

/-! ## A035266.P1198709337111953572

`eq[A053164(A283320(n+1)), A283318(n+1)]`
-/

namespace A035266.P1198709337111953572
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053164 (A283320 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283318 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A035266.P1198709337111953572

/-! ## A035266.P16820170470001151097

`eq[A124778(n)^A119339(n), A283318(n+1)]`
-/

namespace A035266.P16820170470001151097
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A124778 n : ℚ) ^ (A119339 n : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283318 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (f2 j : ℚ)) n

end

end A035266.P16820170470001151097

/-!
# A035267: Indices of nonzero terms in expansion of Dirichlet series Product_p (1-(Kronecker(m,p)+1)*p^(-s)+Kronecker(m,p)*p^(-2s))^(-1) for m= 37.

The programs for A035267, there is no canonical definition to state claims against.
-/

/-! ## A035267.P12737321995076107423

`lt[0, A035219(1+n)]+1`
-/

namespace A035267.P12737321995076107423
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035219 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A035267.P12737321995076107423

/-! ## A035267.P14903364636842318462

`lt[0, A352560(n+1)]+1`
-/

namespace A035267.P14903364636842318462
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352560 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A035267.P14903364636842318462

/-! ## A035267.P2913598675225961559

`lt[A000038(n), A035219(A028310(n))]`
-/

namespace A035267.P2913598675225961559
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035219 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A035267.P2913598675225961559

/-! ## A035267.P2977756407463004058

`lt[1, A035219(A008574(n)-n)]`
-/

namespace A035267.P2977756407463004058
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035219 (A008574 n - (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A035267.P2977756407463004058

/-! ## A035267.P6291029125644181508

`lt[0, A035219(A130824(n)+2)]`
-/

namespace A035267.P6291029125644181508
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035219 (A130824 n + 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A035267.P6291029125644181508

/-! ## A035267.P1632455237675245599

`lt[A000038(n), A035219(A008574(n))]`
-/

namespace A035267.P1632455237675245599
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035219 (A008574 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A035267.P1632455237675245599

/-! ## A035267.P7908371044786059330

`lt[1, A035219(A008574(3*n))]`
-/

namespace A035267.P7908371044786059330
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035219 (A008574 (3 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A035267.P7908371044786059330

/-!
# A035268: Indices of the nonzero terms in expansion of Dirichlet series Product_p (1-(Kronecker(m,p)+1)*p^(-s)+Kronecker(m,p)*p^(-2s))^(-1) for m= 38.

The programs for A035268, there is no canonical definition to state claims against.
-/

/-! ## A035268.P3725275239416741775

`lt[0, A035220(1+n)]+1`
-/

namespace A035268.P3725275239416741775
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035220 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A035268.P3725275239416741775

/-!
# A035269: Indices of nonzero terms in expansion of Dirichlet series Product_p (1-(Kronecker(m,p)+1)*p^(-s)+Kronecker(m,p)*p^(-2s))^(-1) for m= 41.

The programs for A035269, there is no canonical definition to state claims against.
-/

/-! ## A035269.P4268027562589397853

`lt[0, A035223(n+1)]+1`
-/

namespace A035269.P4268027562589397853
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035223 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A035269.P4268027562589397853

/-! ## A035269.P4908665810969855366

`lt[1, A035223(A004277(n))]`
-/

namespace A035269.P4908665810969855366
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035223 (A004277 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A035269.P4908665810969855366

/-! ## A035269.P10408623590225563786

`lt[1, A035223(A008574(n))]`
-/

namespace A035269.P10408623590225563786
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035223 (A008574 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A035269.P10408623590225563786

/-! ## A035269.P8796825168551376826

`lt[1, A035223(A022144(n))]`
-/

namespace A035269.P8796825168551376826
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035223 (A022144 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A035269.P8796825168551376826

/-! ## A035269.P11416380159034497839

`filter[A010443(n+2), A340372(#)]`
-/

namespace A035269.P11416380159034497839
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010443 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A340372 (f1 j).toNat = 1) n)

end

end A035269.P11416380159034497839

/-!
# A035270: Indices of the nonzero terms in expansion of Dirichlet series Product_p (1-(Kronecker(m,p)+1)*p^(-s)+Kronecker(m,p)*p^(-2s))^(-1) for m= 43.

The programs for A035270, there is no canonical definition to state claims against.
-/

/-! ## A035270.P12058011734592251836

`lt[0, A035225(1+n)]+1`
-/

namespace A035270.P12058011734592251836
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035225 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A035270.P12058011734592251836

/-! ## A035270.P13898200728389157294

`eq[0, A046523(A035225(n+1)+1)%2]+1`
-/

namespace A035270.P13898200728389157294
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A046523 (A035225 (n + 1) + 1).toNat) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A035270.P13898200728389157294

/-! ## A035270.P14853236548963053129

`lt[Δ[A322350(n+1)], A004016(n)]`
-/

namespace A035270.P14853236548963053129
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322350 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004016 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f3 j) n

end

end A035270.P14853236548963053129

/-! ## A035270.P14241355614568432997

`lt[Δ[A178047(3*n+1)], A004016(n)]`
-/

namespace A035270.P14241355614568432997
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178047 (3 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004016 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f3 j) n

end

end A035270.P14241355614568432997

/-!
# A035271: Indices of the nonzero terms in expansion of Dirichlet series Product_p (1-(Kronecker(m,p)+1)*p^(-s)+Kronecker(m,p)*p^(-2s))^(-1) for m= 47.

The programs for A035271, there is no canonical definition to state claims against.
-/

/-! ## A035271.P3979213962422244188

`lt[0, A035229(n+1)]+1`
-/

namespace A035271.P3979213962422244188
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035229 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A035271.P3979213962422244188

/-! ## A035271.P4452865647654108834

`lt[1, A035229(A004277(n))]`
-/

namespace A035271.P4452865647654108834
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035229 (A004277 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A035271.P4452865647654108834

/-! ## A035271.P17301882419389016292

`comp[eq[A035229(n+1), A035229(2*(n+1))]]+1`
-/

namespace A035271.P17301882419389016292
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035229 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035229 (2 * (n + 1))

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + 1

end

end A035271.P17301882419389016292

/-! ## A035271.P13725992341859790218

`lt[1, A035229(A008574(n))]`
-/

namespace A035271.P13725992341859790218
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035229 (A008574 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A035271.P13725992341859790218

/-! ## A035271.P524513516882900739

`eq[ratio[(-1)^val(n+1, 2)], A227577(n)]`
-/

namespace A035271.P524513516882900739
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ SequenceMachineLib.valuation (n + 1) 2

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℚ) / (f2 n : ℚ)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227577 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (f3 j : ℚ)) n

end

end A035271.P524513516882900739

/-!
# A035272: One third of deca-factorial numbers.

The programs for A035272, there is no canonical definition to state claims against.
-/

/-! ## A035272.P3506162853585603724

`∏[3+10*n]/3`
-/

namespace A035272.P3506162853585603724
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 + 10 * n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / 3

end

end A035272.P3506162853585603724

/-! ## A035272.P12524636420445004125

`∏[10+a(n-1)]` with `a(0)=1, a(1)=13`
-/

namespace A035272.P12524636420445004125
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 13] fun n f1 =>
  10 + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A035272.P12524636420445004125

/-! ## A035272.P13446172208919204127

`(3+10*n)*a(n-1)` with `a(0)=1`
-/

namespace A035272.P13446172208919204127
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  (3 + 10 * n) * a (n - 1)

end

end A035272.P13446172208919204127

/-! ## A035272.P11938341971718316518

`record[(5*n-7)*a(n-2)]` with `a(0)=1, a(1)=-4, a(2)=1`
-/

namespace A035272.P11938341971718316518
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, -4, 1] fun n f1 =>
  ((5 * n : ℤ) - 7) * f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A035272.P11938341971718316518

/-! ## A035272.P16266888291790573845

`∏[record[A019428(n+2)]]`
-/

namespace A035272.P16266888291790573845
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019428 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A035272.P16266888291790573845

/-!
# A035273: One quarter of deca-factorial numbers.

The programs for A035273, there is no canonical definition to state claims against.
-/

/-! ## A035273.P7132695749238120715

`∏[10*n+4]/4`
-/

namespace A035273.P7132695749238120715
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10 * n + 4

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / 4

end

end A035273.P7132695749238120715

/-! ## A035273.P18385526636936704671

`∏[a(n-1)+10]` with `a(0)=1, a(1)=14`
-/

namespace A035273.P18385526636936704671
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 14] fun n f1 =>
  f1 (n - 1) + 10

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A035273.P18385526636936704671

/-! ## A035273.P1563806965887792713

`(4+10*n)*a(n-1)` with `a(0)=1`
-/

namespace A035273.P1563806965887792713
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  (4 + 10 * n) * a (n - 1)

end

end A035273.P1563806965887792713

/-! ## A035273.P10349359848282370451

`∏[record[(5*(n+1)+4)^(n%2)]]`
-/

namespace A035273.P10349359848282370451
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (5 * (n + 1) + 4) ^ (n % 2)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A035273.P10349359848282370451

/-! ## A035273.P2983014335547135705

`record[2*n*a(n-5)]` with `a(0)=1, a(1)=-2, a(2)=1, a(3)=0, a(4)=0, a(5)=0`
-/

namespace A035273.P2983014335547135705
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, -2, 1, 0, 0, 0] fun n f1 =>
  (2 * n : ℤ) * f1 (n - 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A035273.P2983014335547135705

/-!
# A035274: One fifth of deca-factorial numbers.

The programs for A035274, there is no canonical definition to state claims against.
-/

/-! ## A035274.P5229557261179487538

`5^n*∏[Δ[n²]]`
-/

namespace A035274.P5229557261179487538
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (5 ^ n : ℤ) * (∏ j ∈ Finset.range (n + 1), f1 j)

end

end A035274.P5229557261179487538

/-! ## A035274.P8579795589884557892

`∏[a(n-1)+10]` with `a(0)=1, a(1)=15`
-/

namespace A035274.P8579795589884557892
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 15] fun n f1 =>
  f1 (n - 1) + 10

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A035274.P8579795589884557892

/-! ## A035274.P14942888854858214673

`(10*n+5)*a(n-1)` with `a(0)=1`
-/

namespace A035274.P14942888854858214673
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  (10 * n + 5) * a (n - 1)

end

end A035274.P14942888854858214673

/-! ## A035274.P9304922519695736604

`5*a(n-1)*Δ[n²]` with `a(0)=1`
-/

namespace A035274.P9304922519695736604
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  5 * a (n - 1) * ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A035274.P9304922519695736604

/-! ## A035274.P8228016408772137243

`∏[(10*n+5)^ceil(abs(sin(n)))]`
-/

namespace A035274.P8228016408772137243
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (10 * n + 5 : ℚ) ^ (⌈|Real.sin (n : ℝ)|⌉ : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A035274.P8228016408772137243

/-!
# A035275: One sixth of deca-factorial numbers.

The programs for A035275, there is no canonical definition to state claims against.
-/

/-! ## A035275.P8006297411604683881

`∏[a(n-1)+10]` with `a(0)=1, a(1)=16`
-/

namespace A035275.P8006297411604683881
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 16] fun n f1 =>
  f1 (n - 1) + 10

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A035275.P8006297411604683881

/-! ## A035275.P13232073589598080597

`(6+10*n)*a(n-1)` with `a(0)=1`
-/

namespace A035275.P13232073589598080597
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  (6 + 10 * n) * a (n - 1)

end

end A035275.P13232073589598080597

/-! ## A035275.P18027727999838908204

`∏[5*record[xor(1, 1+n)]+1]`
-/

namespace A035275.P18027727999838908204
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (1 + n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 * f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A035275.P18027727999838908204

/-! ## A035275.P2935140246584608198

`2^n*A034300(n+1)`
-/

namespace A035275.P2935140246584608198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A034300 (n + 1)

end

end A035275.P2935140246584608198

/-! ## A035275.P65059548073226469

`a(n-1)*A017341(n)` with `a(0)=1`
-/

namespace A035275.P65059548073226469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) * A017341 n

end

end A035275.P65059548073226469

/-!
# A035276: One seventh of deca-factorial numbers.

The programs for A035276, there is no canonical definition to state claims against.
-/

/-! ## A035276.P1379052397200676172

`∏[gcd(10*n+7, floor(acot(n)))]`
-/

namespace A035276.P1379052397200676172
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (10 * n + 7 : ℤ) ⌊SequenceMachineLib.acot (n : ℝ)⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A035276.P1379052397200676172

/-! ## A035276.P12023273335117341211

`(7+10*n)*a(n-1)` with `a(0)=1`
-/

namespace A035276.P12023273335117341211
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  (7 + 10 * n) * a (n - 1)

end

end A035276.P12023273335117341211

/-! ## A035276.P12994475284640609282

`∏[C(10*n+7, ceil(sin(n)²))]`
-/

namespace A035276.P12994475284640609282
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (10 * n + 7) ⌈Real.sin (n : ℝ) ^ 2⌉.toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A035276.P12994475284640609282

/-! ## A035276.P13040625019721959838

`a(n-1)*A017353(n)` with `a(0)=1`
-/

namespace A035276.P13040625019721959838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) * A017353 n

end

end A035276.P13040625019721959838

/-! ## A035276.P2826400129182734817

`a(n-1)*Δ[A168668(n)]` with `a(0)=1`
-/

namespace A035276.P2826400129182734817
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168668 n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) * (f1 (n + 1) - f1 n)

end

end A035276.P2826400129182734817

/-!
# A035277: One eighth of deca-factorial numbers.

The programs for A035277, there is no canonical definition to state claims against.
-/

/-! ## A035277.P15297306891538832276

`∏[a(n-1)+10]` with `a(0)=1, a(1)=18`
-/

namespace A035277.P15297306891538832276
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 18] fun n f1 =>
  f1 (n - 1) + 10

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A035277.P15297306891538832276

/-! ## A035277.P9540737238711735550

`(8+10*n)*a(n-1)` with `a(0)=1`
-/

namespace A035277.P9540737238711735550
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  (8 + 10 * n) * a (n - 1)

end

end A035277.P9540737238711735550

/-! ## A035277.P4825546423989455929

`∏[4+5*n]*2^(n-2)`
-/

namespace A035277.P4825546423989455929
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 + 5 * n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 2 : ℤ)

end

end A035277.P4825546423989455929

/-! ## A035277.P11951965753657889976

`record[∑[2*gcd(2, n)²]*a(n-2)]` with `a(0)=1, a(1)=-3`
-/

namespace A035277.P11951965753657889976
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * Nat.gcd 2 n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, -3] fun n f1 =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) * f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A035277.P11951965753657889976

/-! ## A035277.P5431201498546763641

`a(n-1)*A017365(n)` with `a(0)=1`
-/

namespace A035277.P5431201498546763641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) * A017365 n

end

end A035277.P5431201498546763641

/-!
# A035278: One ninth of deca-factorial numbers.

The programs for A035278, there is no canonical definition to state claims against.
-/

/-! ## A035278.P13662928333269419724

`∏[a(n-1)+10]` with `a(0)=1, a(1)=19`
-/

namespace A035278.P13662928333269419724
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 19] fun n f1 =>
  f1 (n - 1) + 10

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A035278.P13662928333269419724

/-! ## A035278.P17327460283080767522

`(9+10*n)*a(n-1)` with `a(0)=1`
-/

namespace A035278.P17327460283080767522
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  (9 + 10 * n) * a (n - 1)

end

end A035278.P17327460283080767522

/-! ## A035278.P7340446396043288857

`∏[record[10*n-a(n-1)]]` with `a(0)=1, a(1)=1`
-/

namespace A035278.P7340446396043288857
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n f2 =>
  (10 * n : ℤ) - f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A035278.P7340446396043288857

/-! ## A035278.P6969323363454487506

`∏[record[A166525(n+1)]]`
-/

namespace A035278.P6969323363454487506
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166525 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A035278.P6969323363454487506

/-! ## A035278.P7911672454041734423

`a(n-1)*A017377(n)` with `a(0)=1`
-/

namespace A035278.P7911672454041734423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) * A017377 n

end

end A035278.P7911672454041734423

/-!
# A035279: One tenth of deca-factorial numbers.

The programs for A035279, the canonical program `A035279.P6600548960606089052` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A035279 has offset 1).

The definition of A035279 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A035279.P6600548960606089052

`10^n*(n+1)!`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A035279

/-- `10^n*(n+1)!` -/
def P6600548960606089052.Spec : Prop :=
  ∀ n, (P6600548960606089052.a n : ℤ) = A035279 (n + 1)

theorem P6600548960606089052.correct : P6600548960606089052.Spec := by
  intro n
  simp only [A035279, Nat.add_sub_cancel]

end A035279

/-! ## A035279.P13471000919692441944

`∏[10*(n+1)]/10`
-/

namespace A035279.P13471000919692441944
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10 * (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / 10

end

end A035279.P13471000919692441944

namespace A035279

/-- `∏[10*(n+1)]/10` -/
def P13471000919692441944.Spec : Prop :=
  ∀ n, P13471000919692441944.a n = (A035279 (n + 1) : ℚ)

end A035279

/-! ## A035279.P378635365969768059

`record[col(n)!]*10^n`
-/

namespace A035279.P378635365969768059
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (SequenceMachineLib.triCol n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) * 10 ^ n

end

end A035279.P378635365969768059

namespace A035279

/-- `record[col(n)!]*10^n` -/
def P378635365969768059.Spec : Prop :=
  ∀ n, (P378635365969768059.a n : ℤ) = A035279 (n + 1)

end A035279

/-! ## A035279.P8727206745549081330

`∏[a(n-1)+10]` with `a(0)=1, a(1)=20`
-/

namespace A035279.P8727206745549081330
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 20] fun n f1 =>
  f1 (n - 1) + 10

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A035279.P8727206745549081330

namespace A035279

/-- `∏[a(n-1)+10]` -/
def P8727206745549081330.Spec : Prop :=
  ∀ n, (P8727206745549081330.a n : ℤ) = A035279 (n + 1)

end A035279

/-! ## A035279.P18118486899699725852

`10*(n+1)*a(n-1)` with `a(0)=1`
-/

namespace A035279.P18118486899699725852
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  10 * (n + 1) * a (n - 1)

end

end A035279.P18118486899699725852

namespace A035279

/-- `10*(n+1)*a(n-1)` -/
def P18118486899699725852.Spec : Prop :=
  ∀ n, (P18118486899699725852.a n : ℤ) = A035279 (n + 1)

end A035279

/-!
# A035280: Smallest of largest of n distinct numbers around circle so that every 2 neighbors x,y have x|y or y|x.

The programs for A035280, there is no canonical definition to state claims against.
-/

/-! ## A035280.P13213728287990709993

`A244367(A047726(n+1)^A132168(n+1)+n)`
-/

namespace A035280.P13213728287990709993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244367 (SequenceMachineLib.roundAway ((A047726 (n + 1) : ℚ) ^ (A132168 (n + 1) : ℤ) + (n : ℚ))).toNat

end

end A035280.P13213728287990709993

/-!
# A035282: Expansion of zeta function of icosian ring (nonzero terms).

The programs for A035282, the canonical program `A035282.P1097065873675860219` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A035282 has offset 1).

The definition of A035282 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1828 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A035282.P1097065873675860219

`A078473(A031363(n+1))`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A035282

/-- `A078473(A031363(n+1))` -/
def P1097065873675860219.Spec : Prop :=
  ∀ n, P1097065873675860219.a n = A035282 (n + 1)

theorem P1097065873675860219.correct : P1097065873675860219.Spec := by
  intro n
  simp only [A035282, Nat.add_sub_cancel]

end A035282

/-!
# A035286: Number of ways to place a non-attacking white and black king on n X n chessboard.

The programs for A035286, the canonical program `A035286.P1855005940931235741` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A035286 has offset 1).

The definition of A035286 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A035286.P6399822697578371055

`ogf((32x^2-4x^3-4x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A035286.P6399822697578371055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 32, -4, -4] [1, -5, 10, -10, 5, -1] n

end

end A035286.P6399822697578371055

namespace A035286

/-- `ogf((32x^2-4x^3-4x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P6399822697578371055.Spec : Prop :=
  ∀ n, P6399822697578371055.a n = A035286 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P6399822697578371055.correct : P6399822697578371055.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A035286, Nat.add_sub_cancel, A035286.P6399822697578371055.a, A035286.P1855005940931235741.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A035286

/-! ## A035286.P17285240750511010919

`n*(n-1)*((n+1)²+3*(n+1)-2)`
-/

namespace A035286.P17285240750511010919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * ((n : ℤ) - 1) * (((n + 1) ^ 2 + 3 * (n + 1) : ℤ) - 2)

end

end A035286.P17285240750511010919

namespace A035286

/-- `n*(n-1)*((n+1)²+3*(n+1)-2)` -/
def P17285240750511010919.Spec : Prop :=
  ∀ n, P17285240750511010919.a n = A035286 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P17285240750511010919.correct : P17285240750511010919.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp [A035286, Nat.add_sub_cancel, A035286.P17285240750511010919.a, A035286.P1855005940931235741.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 5 =>
      have h1 := ih (m + 4) (by omega)
      have h2 := ih (m + 3) (by omega)
      have h3 := ih (m + 2) (by omega)
      have h4 := ih (m + 1) (by omega)
      have h5 := ih m (by omega)
      simp only [A035286, Nat.add_sub_cancel, A035286.P17285240750511010919.a, A035286.P1855005940931235741.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 h5 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega, show m + 4 < m + 5 by omega, show m + 3 < m + 5 by omega, show m + 2 < m + 5 by omega, show m + 1 < m + 5 by omega, show m < m + 5 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 h5 ⊢
      rw [← h1, ← h2, ← h3, ← h4, ← h5]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A035286

/-! ## A035286.P1855005940931235741

`5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` with `a(0)=0, a(1)=0, a(2)=32, a(3)=156, a(4)=456`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A035286

/-- `5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` -/
def P1855005940931235741.Spec : Prop :=
  ∀ n, P1855005940931235741.a n = A035286 (n + 1)

theorem P1855005940931235741.correct : P1855005940931235741.Spec := by
  intro n
  simp only [A035286, Nat.add_sub_cancel]

end A035286

/-! ## A035286.P13576183106803733577

`4*C(n, 2)*(∑[n+2]-1)`
-/

namespace A035286.P13576183106803733577
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * ((Nat.choose n 2 : ℤ) * (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 1))

end

end A035286.P13576183106803733577

namespace A035286

/-- `4*C(n, 2)*(∑[n+2]-1)` -/
def P13576183106803733577.Spec : Prop :=
  ∀ n, P13576183106803733577.a n = A035286 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P13576183106803733577.correct : P13576183106803733577.Spec := by
  sequence_tactic Tactics.keepers_merged [A035286] [A035286.P13576183106803733577.f1, A035286.P13576183106803733577.a, A035286.P1855005940931235741.a] []

end A035286

/-! ## A035286.P4211280145936236901

`(C(n+2, 2)+n)*4*C(n, 2)`
-/

namespace A035286.P4211280145936236901
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (Nat.choose (n + 2) 2 + n) * (4 * Nat.choose n 2)

end

end A035286.P4211280145936236901

namespace A035286

/-- `(C(n+2, 2)+n)*4*C(n, 2)` -/
def P4211280145936236901.Spec : Prop :=
  ∀ n, (P4211280145936236901.a n : ℤ) = A035286 (n + 1)

end A035286

/-! ## A035286.P3744428716702550373

`((n+1)*(n+3)+n-1)*lcm(n, n-1)`
-/

namespace A035286.P3744428716702550373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((n + 1) * (n + 3) : ℤ) + ((n : ℤ) - 1)) * (Int.lcm (n : ℤ) ((n : ℤ) - 1) : ℤ)

end

end A035286.P3744428716702550373

namespace A035286

/-- `((n+1)*(n+3)+n-1)*lcm(n, n-1)` -/
def P3744428716702550373.Spec : Prop :=
  ∀ n, P3744428716702550373.a n = A035286 (n + 1)

end A035286

/-! ## A035286.P12223731173775539948

`(n+1)^4-A016778(n)`
-/

namespace A035286.P12223731173775539948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 4 : ℤ) - A016778 n

end

end A035286.P12223731173775539948

namespace A035286

/-- `(n+1)^4-A016778(n)` -/
def P12223731173775539948.Spec : Prop :=
  ∀ n, P12223731173775539948.a n = A035286 (n + 1)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P12223731173775539948.correct : P12223731173775539948.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp [A035286, Nat.add_sub_cancel, A035286.P12223731173775539948.a, A035286.P1855005940931235741.a, A016778, A016778.P16000663877604072744.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 5 =>
      have h1 := ih (m + 4) (by omega)
      have h2 := ih (m + 3) (by omega)
      have h3 := ih (m + 2) (by omega)
      have h4 := ih (m + 1) (by omega)
      have h5 := ih m (by omega)
      simp only [A035286, Nat.add_sub_cancel, A035286.P12223731173775539948.a, A035286.P1855005940931235741.a, A016778, A016778.P16000663877604072744.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 h5 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega, show m + 4 < m + 5 by omega, show m + 3 < m + 5 by omega, show m + 2 < m + 5 by omega, show m + 1 < m + 5 by omega, show m < m + 5 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 h5 ⊢
      rw [← h1, ← h2, ← h3, ← h4, ← h5]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A035286

/-! ## A035286.P17703106966014385338

`A268644(n)+A002523(n)`
-/

namespace A035286.P17703106966014385338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268644 n + A002523 n

end

end A035286.P17703106966014385338

namespace A035286

/-- `A268644(n)+A002523(n)` -/
def P17703106966014385338.Spec : Prop :=
  ∀ n, P17703106966014385338.a n = A035286 (n + 1)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P17703106966014385338.correct : P17703106966014385338.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp [A035286, Nat.add_sub_cancel, A035286.P17703106966014385338.a, A035286.P1855005940931235741.a, A002523, A002523.P178649398705969946.a, A268644, A268644.P12002499388164464672.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 5 =>
      have h1 := ih (m + 4) (by omega)
      have h2 := ih (m + 3) (by omega)
      have h3 := ih (m + 2) (by omega)
      have h4 := ih (m + 1) (by omega)
      have h5 := ih m (by omega)
      simp only [A035286, Nat.add_sub_cancel, A035286.P17703106966014385338.a, A035286.P1855005940931235741.a, A002523, A002523.P178649398705969946.a, A268644, A268644.P12002499388164464672.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 h5 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega, show m + 4 < m + 5 by omega, show m + 3 < m + 5 by omega, show m + 2 < m + 5 by omega, show m + 1 < m + 5 by omega, show m < m + 5 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 h5 ⊢
      rw [← h1, ← h2, ← h3, ← h4, ← h5]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A035286

/-! ## A035286.P12336730339743450298

`A258402(n)-A147296(n)`
-/

namespace A035286.P12336730339743450298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258402 n - A147296 n

end

end A035286.P12336730339743450298

namespace A035286

/-- `A258402(n)-A147296(n)` -/
def P12336730339743450298.Spec : Prop :=
  ∀ n, P12336730339743450298.a n = A035286 (n + 1)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P12336730339743450298.correct : P12336730339743450298.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp [A035286, Nat.add_sub_cancel, A035286.P12336730339743450298.a, A035286.P1855005940931235741.a, A147296, A147296.P3605709138452781436.a, A258402, A258402.P4882434139232473822.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 5 =>
      have h1 := ih (m + 4) (by omega)
      have h2 := ih (m + 3) (by omega)
      have h3 := ih (m + 2) (by omega)
      have h4 := ih (m + 1) (by omega)
      have h5 := ih m (by omega)
      simp only [A035286, Nat.add_sub_cancel, A035286.P12336730339743450298.a, A035286.P1855005940931235741.a, A147296, A147296.P3605709138452781436.a, A258402, A258402.P4882434139232473822.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 h5 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega, show m + 4 < m + 5 by omega, show m + 3 < m + 5 by omega, show m + 2 < m + 5 by omega, show m + 1 < m + 5 by omega, show m < m + 5 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 h5 ⊢
      rw [← h1, ← h2, ← h3, ← h4, ← h5]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A035286

/-! ## A035286.P6375220760880130291

`A035289(n+1)-A008594(n)`
-/

namespace A035286.P6375220760880130291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035289 (n + 1) - A008594 n

end

end A035286.P6375220760880130291

namespace A035286

/-- `A035289(n+1)-A008594(n)` -/
def P6375220760880130291.Spec : Prop :=
  ∀ n, P6375220760880130291.a n = A035286 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6375220760880130291.correct : P6375220760880130291.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A035286] [A035286.P6375220760880130291.a, A035286.P1855005940931235741.a] [A008594, A008594.P9877215682521385096.a, A035289, A035289.P2755335065206618462.a]

end A035286

/-! ## A035286.P1292339035178464414

`A257925(n+1)-A014634(n)`
-/

namespace A035286.P1292339035178464414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257925 (n + 1) - A014634 n

end

end A035286.P1292339035178464414

namespace A035286

/-- `A257925(n+1)-A014634(n)` -/
def P1292339035178464414.Spec : Prop :=
  ∀ n, P1292339035178464414.a n = A035286 (n + 1)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P1292339035178464414.correct : P1292339035178464414.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp [A035286, Nat.add_sub_cancel, A035286.P1292339035178464414.a, A035286.P1855005940931235741.a, A014634, A014634.P13834563675282914036.a, A257925, A257925.P4485918623487295472.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 5 =>
      have h1 := ih (m + 4) (by omega)
      have h2 := ih (m + 3) (by omega)
      have h3 := ih (m + 2) (by omega)
      have h4 := ih (m + 1) (by omega)
      have h5 := ih m (by omega)
      simp only [A035286, Nat.add_sub_cancel, A035286.P1292339035178464414.a, A035286.P1855005940931235741.a, A014634, A014634.P13834563675282914036.a, A257925, A257925.P4485918623487295472.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 h5 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega, show m + 4 < m + 5 by omega, show m + 3 < m + 5 by omega, show m + 2 < m + 5 by omega, show m + 1 < m + 5 by omega, show m < m + 5 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 h5 ⊢
      rw [← h1, ← h2, ← h3, ← h4, ← h5]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A035286

/-! ## A035286.P1897769389399169749

`A269657(n)-A214675(n+1)`
-/

namespace A035286.P1897769389399169749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269657 n - A214675 (n + 1)

end

end A035286.P1897769389399169749

namespace A035286

/-- `A269657(n)-A214675(n+1)` -/
def P1897769389399169749.Spec : Prop :=
  ∀ n, P1897769389399169749.a n = A035286 (n + 1)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P1897769389399169749.correct : P1897769389399169749.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp [A035286, Nat.add_sub_cancel, A035286.P1897769389399169749.a, A035286.P1855005940931235741.a, A214675, A214675.P4937493855272832754.a, A269657, A269657.P9434583702918928993.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 5 =>
      have h1 := ih (m + 4) (by omega)
      have h2 := ih (m + 3) (by omega)
      have h3 := ih (m + 2) (by omega)
      have h4 := ih (m + 1) (by omega)
      have h5 := ih m (by omega)
      simp only [A035286, Nat.add_sub_cancel, A035286.P1897769389399169749.a, A035286.P1855005940931235741.a, A214675, A214675.P4937493855272832754.a, A269657, A269657.P9434583702918928993.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 h5 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega, show m + 4 < m + 5 by omega, show m + 3 < m + 5 by omega, show m + 2 < m + 5 by omega, show m + 1 < m + 5 by omega, show m < m + 5 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 h5 ⊢
      rw [← h1, ← h2, ← h3, ← h4, ← h5]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A035286

/-! ## A035286.P7020045009767274889

`A047928(n+2)-A033586(n)`
-/

namespace A035286.P7020045009767274889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047928 (n + 2) - A033586 n

end

end A035286.P7020045009767274889

namespace A035286

/-- `A047928(n+2)-A033586(n)` -/
def P7020045009767274889.Spec : Prop :=
  ∀ n, P7020045009767274889.a n = A035286 (n + 1)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P7020045009767274889.correct : P7020045009767274889.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp [A035286, Nat.add_sub_cancel, A035286.P7020045009767274889.a, A035286.P1855005940931235741.a, A033586, A033586.P18185911393067431697.a, A047928, A047928.P2133462667812654379.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 5 =>
      have h1 := ih (m + 4) (by omega)
      have h2 := ih (m + 3) (by omega)
      have h3 := ih (m + 2) (by omega)
      have h4 := ih (m + 1) (by omega)
      have h5 := ih m (by omega)
      simp only [A035286, Nat.add_sub_cancel, A035286.P7020045009767274889.a, A035286.P1855005940931235741.a, A033586, A033586.P18185911393067431697.a, A047928, A047928.P2133462667812654379.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 h5 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega, show m + 4 < m + 5 by omega, show m + 3 < m + 5 by omega, show m + 2 < m + 5 by omega, show m + 1 < m + 5 by omega, show m < m + 5 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 h5 ⊢
      rw [← h1, ← h2, ← h3, ← h4, ← h5]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A035286

/-! ## A035286.P7984218601348288749

`∑[2*Δ[A061995(n)]]`
-/

namespace A035286.P7984218601348288749
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061995 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A035286.P7984218601348288749

namespace A035286

/-- `∑[2*Δ[A061995(n)]]` -/
def P7984218601348288749.Spec : Prop :=
  ∀ n, P7984218601348288749.a n = A035286 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P7984218601348288749.correct : P7984218601348288749.Spec := by
  sequence_tactic Tactics.window7_closers_references [A035286] [A035286.P7984218601348288749.f2, A035286.P7984218601348288749.f1, A035286.P7984218601348288749.a, A035286.P1855005940931235741.a] [A061995, A061995.P13266578000142429895.a]

end A035286

/-! ## A035286.P69986354392518196

`A061995(n+1)+A061995(n+1)`
-/

namespace A035286.P69986354392518196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061995 (n + 1) + A061995 (n + 1)

end

end A035286.P69986354392518196

namespace A035286

/-- `A061995(n+1)+A061995(n+1)` -/
def P69986354392518196.Spec : Prop :=
  ∀ n, P69986354392518196.a n = A035286 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P69986354392518196.correct : P69986354392518196.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A035286] [A035286.P69986354392518196.a, A035286.P1855005940931235741.a] [A061995, A061995.P13266578000142429895.a]

end A035286

/-! ## A035286.P16591147292800718660

`∑[A100040(n+1)*A289207(2*n)]`
-/

namespace A035286.P16591147292800718660
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100040 (n + 1) * A289207 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A035286.P16591147292800718660

namespace A035286

/-- `∑[A100040(n+1)*A289207(2*n)]` -/
def P16591147292800718660.Spec : Prop :=
  ∀ n, P16591147292800718660.a n = A035286 (n + 1)

end A035286

/-!
# A035287: Number of ways to place a non-attacking white and black rook on n X n chessboard.

The programs for A035287, the canonical program `A035287.P16843695516421463004` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A035287 has offset 1).

The definition of A035287 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A035287.P16843695516421463004

`(n²+n)²`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A035287

/-- `(n²+n)²` -/
def P16843695516421463004.Spec : Prop :=
  ∀ n, (P16843695516421463004.a n : ℤ) = A035287 (n + 1)

theorem P16843695516421463004.correct : P16843695516421463004.Spec := by
  intro n
  simp only [A035287, Nat.add_sub_cancel]

end A035287

/-!
# A035288: Number of ways to place a non-attacking white and black bishop on n X n chessboard.

The programs for A035288, the canonical program `A035288.P6990566060333130540` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A035288 has offset 1).

The definition of A035288 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A035288.P2722106352698383721

`ogf((8x+12x^2+4x^3)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A035288.P2722106352698383721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 8, 12, 4] [1, -5, 10, -10, 5, -1] n

end

end A035288.P2722106352698383721

namespace A035288

/-- `ogf((8x+12x^2+4x^3)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P2722106352698383721.Spec : Prop :=
  ∀ n, P2722106352698383721.a n = A035288 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P2722106352698383721.correct : P2722106352698383721.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A035288, Nat.add_sub_cancel, A035288.P2722106352698383721.a, A035288.P6990566060333130540.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A035288

/-! ## A035288.P10983127928029821060

`(3*(n+1)^4-4*(n+1)^3+3*(n+1)²-2*(n+1))/3`
-/

namespace A035288.P10983127928029821060
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((3 * (n + 1) ^ 4 : ℤ) - (4 * (n + 1) ^ 3 : ℤ) + (3 * (n + 1) ^ 2 : ℤ) - (2 * (n + 1) : ℤ) : ℚ) / 3

end

end A035288.P10983127928029821060

namespace A035288

/-- `(3*(n+1)^4-4*(n+1)^3+3*(n+1)²-2*(n+1))/3` -/
def P10983127928029821060.Spec : Prop :=
  ∀ n, P10983127928029821060.a n = (A035288 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P10983127928029821060.correct : P10983127928029821060.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp [A035288, Nat.add_sub_cancel, A035288.P10983127928029821060.a, A035288.P6990566060333130540.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 5 =>
      have h1 := ih (m + 4) (by omega)
      have h2 := ih (m + 3) (by omega)
      have h3 := ih (m + 2) (by omega)
      have h4 := ih (m + 1) (by omega)
      have h5 := ih m (by omega)
      simp only [A035288, Nat.add_sub_cancel, A035288.P10983127928029821060.a, A035288.P6990566060333130540.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 h5 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega, show m + 4 < m + 5 by omega, show m + 3 < m + 5 by omega, show m + 2 < m + 5 by omega, show m + 1 < m + 5 by omega, show m < m + 5 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 h5 ⊢
      rw [← h1, ← h2, ← h3, ← h4, ← h5]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A035288

/-! ## A035288.P6990566060333130540

`5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` with `a(0)=0, a(1)=8, a(2)=52, a(3)=184, a(4)=480`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A035288

/-- `5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` -/
def P6990566060333130540.Spec : Prop :=
  ∀ n, P6990566060333130540.a n = A035288 (n + 1)

theorem P6990566060333130540.correct : P6990566060333130540.Spec := by
  intro n
  simp only [A035288, Nat.add_sub_cancel]

end A035288

/-! ## A035288.P15445820089044622014

`2*A172123(n+1)`
-/

namespace A035288.P15445820089044622014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A172123 (n + 1)

end

end A035288.P15445820089044622014

namespace A035288

/-- `2*A172123(n+1)` -/
def P15445820089044622014.Spec : Prop :=
  ∀ n, P15445820089044622014.a n = A035288 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15445820089044622014.correct : P15445820089044622014.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A035288] [A035288.P15445820089044622014.a, A035288.P6990566060333130540.a] [A172123, A172123.P6343047746183582590.a]

end A035288

/-! ## A035288.P11881957593755701312

`2*∑[lcm(n², Δ[n²])+n]`
-/

namespace A035288.P11881957593755701312
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (n ^ 2 : ℤ) ((f2 (n + 1) : ℤ) - (f2 n : ℤ)) + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A035288.P11881957593755701312

namespace A035288

/-- `2*∑[lcm(n², Δ[n²])+n]` -/
def P11881957593755701312.Spec : Prop :=
  ∀ n, (P11881957593755701312.a n : ℤ) = A035288 (n + 1)

end A035288

/-! ## A035288.P10016735580277146206

`∑[n*∑[a(n-1)+8]]` with `a(0)=2, a(1)=6`
-/

namespace A035288.P10016735580277146206
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [2, 6] fun n f2 =>
  f2 (n - 1) + 8

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A035288.P10016735580277146206

namespace A035288

/-- `∑[n*∑[a(n-1)+8]]` -/
def P10016735580277146206.Spec : Prop :=
  ∀ n, (P10016735580277146206.a n : ℤ) = A035288 (n + 1)

end A035288

/-! ## A035288.P13161400763443464073

`∑[(C(2*n+1, 2)+1)*2*n]`
-/

namespace A035288.P13161400763443464073
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (Nat.choose (2 * n + 1) 2 + 1) * (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A035288.P13161400763443464073

namespace A035288

/-- `∑[(C(2*n+1, 2)+1)*2*n]` -/
def P13161400763443464073.Spec : Prop :=
  ∀ n, (P13161400763443464073.a n : ℤ) = A035288 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P13161400763443464073.correct : P13161400763443464073.Spec := by
  sequence_tactic Tactics.keepers_merged [A035288] [A035288.P13161400763443464073.f1, A035288.P13161400763443464073.a, A035288.P6990566060333130540.a] []

end A035288

/-! ## A035288.P7940796183356217018

`∑[(lcm(n, 2*n+1)+1)*2*n]`
-/

namespace A035288.P7940796183356217018
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (Nat.lcm n (2 * n + 1) + 1) * (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A035288.P7940796183356217018

namespace A035288

/-- `∑[(lcm(n, 2*n+1)+1)*2*n]` -/
def P7940796183356217018.Spec : Prop :=
  ∀ n, (P7940796183356217018.a n : ℤ) = A035288 (n + 1)

end A035288

/-! ## A035288.P6896906997645909378

`4*A176060(n)`
-/

namespace A035288.P6896906997645909378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A176060 n

end

end A035288.P6896906997645909378

namespace A035288

/-- `4*A176060(n)` -/
def P6896906997645909378.Spec : Prop :=
  ∀ n, P6896906997645909378.a n = A035288 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6896906997645909378.correct : P6896906997645909378.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A035288] [A035288.P6896906997645909378.a, A035288.P6990566060333130540.a] [A176060, A176060.P11118257401432994787.a]

end A035288

/-! ## A035288.P17047354473957435863

`∑[A110451(n)+n]`
-/

namespace A035288.P17047354473957435863
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110451 n + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A035288.P17047354473957435863

namespace A035288

/-- `∑[A110451(n)+n]` -/
def P17047354473957435863.Spec : Prop :=
  ∀ n, P17047354473957435863.a n = A035288 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17047354473957435863.correct : P17047354473957435863.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A035288] [A035288.P17047354473957435863.f1, A035288.P17047354473957435863.a, A035288.P6990566060333130540.a] [A110451, A110451.P14386301386351783775.a]

end A035288

/-! ## A035288.P4715437546975025836

`4*(A000292(n)+∑[n]²)`
-/

namespace A035288.P4715437546975025836
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * (A000292 n + (((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℤ))

end

end A035288.P4715437546975025836

namespace A035288

/-- `4*(A000292(n)+∑[n]²)` -/
def P4715437546975025836.Spec : Prop :=
  ∀ n, P4715437546975025836.a n = A035288 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P4715437546975025836.correct : P4715437546975025836.Spec := by
  sequence_tactic Tactics.window7_closers_references [A035288] [A035288.P4715437546975025836.f1, A035288.P4715437546975025836.a, A035288.P6990566060333130540.a] [A000292, A000292.P18322089543142633594.a]

end A035288

/-! ## A035288.P5344932831726932853

`2*∑[n*(A001844(n)-n)]`
-/

namespace A035288.P5344932831726932853
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A001844 n - (n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A035288.P5344932831726932853

namespace A035288

/-- `2*∑[n*(A001844(n)-n)]` -/
def P5344932831726932853.Spec : Prop :=
  ∀ n, P5344932831726932853.a n = A035288 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5344932831726932853.correct : P5344932831726932853.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A035288] [A035288.P5344932831726932853.f1, A035288.P5344932831726932853.a, A035288.P6990566060333130540.a] [A001844, A001844.P5037395199076350534.a]

end A035288

/-! ## A035288.P8033427599097095820

`∑[A046092(n)]+∑[2*n]²`
-/

namespace A035288.P8033427599097095820
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046092 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (((∑ j ∈ Finset.range (n + 1), f2 j) ^ 2 : ℕ) : ℤ)

end

end A035288.P8033427599097095820

namespace A035288

/-- `∑[A046092(n)]+∑[2*n]²` -/
def P8033427599097095820.Spec : Prop :=
  ∀ n, P8033427599097095820.a n = A035288 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P8033427599097095820.correct : P8033427599097095820.Spec := by
  sequence_tactic Tactics.window7_closers_references [A035288] [A035288.P8033427599097095820.f1, A035288.P8033427599097095820.f2, A035288.P8033427599097095820.a, A035288.P6990566060333130540.a] [A046092, A046092.P16411658895297056450.a]

end A035288

/-! ## A035288.P17738155402186641264

`(n+1)²²-A100178(n+1)`
-/

namespace A035288.P17738155402186641264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((n + 1) ^ 2) ^ 2 : ℤ) - A100178 (n + 1)

end

end A035288.P17738155402186641264

namespace A035288

/-- `(n+1)²²-A100178(n+1)` -/
def P17738155402186641264.Spec : Prop :=
  ∀ n, P17738155402186641264.a n = A035288 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17738155402186641264.correct : P17738155402186641264.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A035288] [A035288.P17738155402186641264.a, A035288.P6990566060333130540.a] [A100178, A100178.P17087872585813602044.a]

end A035288

/-! ## A035288.P3862254024077378942

`A047928(n+2)-∑[(2*n)²]`
-/

namespace A035288.P3862254024077378942
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047928 (n + 2) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A035288.P3862254024077378942

namespace A035288

/-- `A047928(n+2)-∑[(2*n)²]` -/
def P3862254024077378942.Spec : Prop :=
  ∀ n, P3862254024077378942.a n = A035288 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3862254024077378942.correct : P3862254024077378942.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A035288] [A035288.P3862254024077378942.f1, A035288.P3862254024077378942.a, A035288.P6990566060333130540.a] [A047928, A047928.P2133462667812654379.a]

end A035288

/-! ## A035288.P1985729914754109765

`2*∑[n*(A000217(2*n)+1)]`
-/

namespace A035288.P1985729914754109765
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A000217 (2 * n) + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A035288.P1985729914754109765

namespace A035288

/-- `2*∑[n*(A000217(2*n)+1)]` -/
def P1985729914754109765.Spec : Prop :=
  ∀ n, P1985729914754109765.a n = A035288 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P1985729914754109765.correct : P1985729914754109765.Spec := by
  sequence_tactic Tactics.window7_closers_references [A035288] [A035288.P1985729914754109765.f1, A035288.P1985729914754109765.a, A035288.P6990566060333130540.a] [A000217, A000217.P10269402890581615239.a]

end A035288

/-! ## A035288.P9322077153656955876

`(n+1)²²-(n+1)²-A002492(n)`
-/

namespace A035288.P9322077153656955876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((n + 1) ^ 2) ^ 2 : ℤ) - ((n + 1) ^ 2 : ℤ) - A002492 n

end

end A035288.P9322077153656955876

namespace A035288

/-- `(n+1)²²-(n+1)²-A002492(n)` -/
def P9322077153656955876.Spec : Prop :=
  ∀ n, P9322077153656955876.a n = A035288 (n + 1)

end A035288

/-! ## A035288.P8056413282125924096

`A162148(n)+A011195(n)`
-/

namespace A035288.P8056413282125924096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162148 n + A011195 n

end

end A035288.P8056413282125924096

namespace A035288

/-- `A162148(n)+A011195(n)` -/
def P8056413282125924096.Spec : Prop :=
  ∀ n, P8056413282125924096.a n = A035288 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8056413282125924096.correct : P8056413282125924096.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A035288] [A035288.P8056413282125924096.a, A035288.P6990566060333130540.a] [A011195, A011195.P7777600683628308277.a, A162148, A162148.P5430377255311413739.a]

end A035288

/-! ## A035288.P6513700262505639472

`A174814(n)+A027445(n)`
-/

namespace A035288.P6513700262505639472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174814 n + A027445 n

end

end A035288.P6513700262505639472

namespace A035288

/-- `A174814(n)+A027445(n)` -/
def P6513700262505639472.Spec : Prop :=
  ∀ n, P6513700262505639472.a n = A035288 (n + 1)

end A035288

/-! ## A035288.P2860144069759908125

`A219086(n)+A016061(n)`
-/

namespace A035288.P2860144069759908125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219086 n + A016061 n

end

end A035288.P2860144069759908125

namespace A035288

/-- `A219086(n)+A016061(n)` -/
def P2860144069759908125.Spec : Prop :=
  ∀ n, P2860144069759908125.a n = A035288 (n + 1)

end A035288

/-!
# A035289: Number of ways to place a non-attacking white and black knight on n X n chessboard.

The programs for A035289, the canonical program `A035289.P2755335065206618462` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A035289 has offset 1).

The definition of A035289 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A035289.P2755335065206618462

`ogf((12x-4x^2+32x^3-16x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A035289

/-- `ogf((12x-4x^2+32x^3-16x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P2755335065206618462.Spec : Prop :=
  ∀ n, P2755335065206618462.a n = A035289 (n + 1)

theorem P2755335065206618462.correct : P2755335065206618462.Spec := by
  intro n
  simp only [A035289, Nat.add_sub_cancel]

end A035289

/-! ## A035289.P2746653194094556497

`n*(n+5)*((n+1)²-3*(n+1)+4)`
-/

namespace A035289.P2746653194094556497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n * (n + 5) : ℤ) * (((n + 1) ^ 2 : ℤ) - (3 * (n + 1) : ℤ) + 4)

end

end A035289.P2746653194094556497

namespace A035289

/-- `n*(n+5)*((n+1)²-3*(n+1)+4)` -/
def P2746653194094556497.Spec : Prop :=
  ∀ n, P2746653194094556497.a n = A035289 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P2746653194094556497.correct : P2746653194094556497.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A035289, Nat.add_sub_cancel, A035289.P2746653194094556497.a, A035289.P2755335065206618462.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A035289

/-! ## A035289.P4134806506547119491

`5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` with `a(0)=0, a(1)=12, a(2)=56, a(3)=192, a(4)=504`
-/

namespace A035289.P4134806506547119491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 12, 56, 192, 504] fun n a =>
  5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n - 3) - 5 * a (n - 4) + a (n - 5)

end

end A035289.P4134806506547119491

namespace A035289

/-- `5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` -/
def P4134806506547119491.Spec : Prop :=
  ∀ n, P4134806506547119491.a n = A035289 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P4134806506547119491.correct : P4134806506547119491.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A035289, Nat.add_sub_cancel, A035289.P4134806506547119491.a, A035289.P2755335065206618462.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A035289

/-! ## A035289.P120385617240385972

`A035286(n+1)+A008594(n)`
-/

namespace A035289.P120385617240385972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035286 (n + 1) + A008594 n

end

end A035289.P120385617240385972

namespace A035289

/-- `A035286(n+1)+A008594(n)` -/
def P120385617240385972.Spec : Prop :=
  ∀ n, P120385617240385972.a n = A035289 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P120385617240385972.correct : P120385617240385972.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A035289] [A035289.P120385617240385972.a, A035289.P2755335065206618462.a] [A008594, A008594.P9877215682521385096.a, A035286, A035286.P1855005940931235741.a]

end A035289

/-! ## A035289.P1913696330593670637

`A123865(n+1)-A152751(n)`
-/

namespace A035289.P1913696330593670637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123865 (n + 1) - A152751 n

end

end A035289.P1913696330593670637

namespace A035289

/-- `A123865(n+1)-A152751(n)` -/
def P1913696330593670637.Spec : Prop :=
  ∀ n, P1913696330593670637.a n = A035289 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P1913696330593670637.correct : P1913696330593670637.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A035289, Nat.add_sub_cancel, A035289.P1913696330593670637.a, A035289.P2755335065206618462.a, A123865, A123865.P509384507853173445.a, A152751, A152751.P17200692832550794912.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 12, -4, 32, -16] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A035289

/-! ## A035289.P9525866616020659717

`A257925(n+1)-A033567(n)`
-/

namespace A035289.P9525866616020659717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257925 (n + 1) - A033567 n

end

end A035289.P9525866616020659717

namespace A035289

/-- `A257925(n+1)-A033567(n)` -/
def P9525866616020659717.Spec : Prop :=
  ∀ n, P9525866616020659717.a n = A035289 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P9525866616020659717.correct : P9525866616020659717.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A035289, Nat.add_sub_cancel, A035289.P9525866616020659717.a, A035289.P2755335065206618462.a, A033567, A033567.P4876348831150855649.a, A257925, A257925.P4485918623487295472.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 12, -4, 32, -16] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A035289

/-! ## A035289.P756759515679485845

`A172132(n+1)+A172132(n+1)`
-/

namespace A035289.P756759515679485845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172132 (n + 1) + A172132 (n + 1)

end

end A035289.P756759515679485845

namespace A035289

/-- `A172132(n+1)+A172132(n+1)` -/
def P756759515679485845.Spec : Prop :=
  ∀ n, P756759515679485845.a n = A035289 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P756759515679485845.correct : P756759515679485845.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A035289, Nat.add_sub_cancel, A035289.P756759515679485845.a, A035289.P2755335065206618462.a, A172132, A172132.P8243132994273783104.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 12, -4, 32, -16] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A035289

/-! ## A035289.P3161110855246658356

`record[A007891(n+1)²-(n+1)²]`
-/

namespace A035289.P3161110855246658356
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007891 (n + 1) ^ 2 - ((n + 1) ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A035289.P3161110855246658356

namespace A035289

/-- `record[A007891(n+1)²-(n+1)²]` -/
def P3161110855246658356.Spec : Prop :=
  ∀ n, P3161110855246658356.a n = A035289 (n + 1)

end A035289

/-!
# A035290: Number of ways to place a non-attacking white and black pawn on n X n chessboard.

The programs for A035290, the canonical program `A035290.P6262767782559416158` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A035290 has offset 1).

The definition of A035290 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A035290.P6262767782559416158

`ogf((6x^2+20x^3+4x^4-8x^5+2x^6)/(1-5x+10x^2-10x^3+5x^4-x^5))`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A035290

/-- `ogf((6x^2+20x^3+4x^4-8x^5+2x^6)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P6262767782559416158.Spec : Prop :=
  ∀ n, P6262767782559416158.a n = A035290 (n + 1)

theorem P6262767782559416158.correct : P6262767782559416158.Spec := by
  intro n
  simp only [A035290, Nat.add_sub_cancel]

end A035290

/-! ## A035290.P14671019090870385943

`(A272870(n)+A028872(n+2))%A060886(n)`
-/

namespace A035290.P14671019090870385943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A272870 n + A028872 (n + 2)) (A060886 n)

end

end A035290.P14671019090870385943

namespace A035290

/-- `(A272870(n)+A028872(n+2))%A060886(n)` -/
def P14671019090870385943.Spec : Prop :=
  ∀ n, P14671019090870385943.a n = A035290 (n + 1)

end A035290

/-! ## A035290.P4224470409863781803

`lcm(A272870(n)+A028872(n+2), 2%A078840(n))`
-/

namespace A035290.P4224470409863781803
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A272870 n + A028872 (n + 2)) (Int.tmod 2 (A078840 n))

end

end A035290.P4224470409863781803

namespace A035290

/-- `lcm(A272870(n)+A028872(n+2), 2%A078840(n))` -/
def P4224470409863781803.Spec : Prop :=
  ∀ n, (P4224470409863781803.a n : ℤ) = A035290 (n + 1)

end A035290

/-! ## A035290.P6174305911793647494

`(A272870(n)+A028872(n+2))*A057427(floor(n/2))`
-/

namespace A035290.P6174305911793647494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A272870 n + A028872 (n + 2)) * A057427 ⌊(n : ℚ) / 2⌋.toNat

end

end A035290.P6174305911793647494

namespace A035290

/-- `(A272870(n)+A028872(n+2))*A057427(floor(n/2))` -/
def P6174305911793647494.Spec : Prop :=
  ∀ n, P6174305911793647494.a n = A035290 (n + 1)

end A035290

/-! ## A035290.P7048958790944209542

`(A272870(n)+A028872(n+2))*char[A117966(n+2)]`
-/

namespace A035290.P7048958790944209542
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117966 (n + 2)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A272870 n + A028872 (n + 2)) * ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A035290.P7048958790944209542

namespace A035290

/-- `(A272870(n)+A028872(n+2))*char[A117966(n+2)]` -/
def P7048958790944209542.Spec : Prop :=
  ∀ n, P7048958790944209542.a n = A035290 (n + 1)

end A035290

/-! ## A035290.P7020938397749433718

`A160842(n²)-A051624(n)`
-/

namespace A035290.P7020938397749433718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160842 (n ^ 2) - A051624 n

end

end A035290.P7020938397749433718

namespace A035290

/-- `A160842(n²)-A051624(n)` -/
def P7020938397749433718.Spec : Prop :=
  ∀ n, P7020938397749433718.a n = A035290 (n + 1)

end A035290

/-! ## A035290.P3940949135169249419

`A103505(n²)-A111284(A002061(n))`
-/

namespace A035290.P3940949135169249419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103505 (n ^ 2) - A111284 (A002061 n).toNat

end

end A035290.P3940949135169249419

namespace A035290

/-- `A103505(n²)-A111284(A002061(n))` -/
def P3940949135169249419.Spec : Prop :=
  ∀ n, P3940949135169249419.a n = A035290 (n + 1)

end A035290

/-!
# A035291: Number of ways to place a non-attacking white and black queen on n X n chessboard.

The programs for A035291, the canonical program `A035291.P57266399188627660` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A035291 has offset 1).

The definition of A035291 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A035291.P57266399188627660

`ogf((16x^2+8x^3)/(1-5x+10x^2-10x^3+5x^4-x^5))`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A035291

/-- `ogf((16x^2+8x^3)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P57266399188627660.Spec : Prop :=
  ∀ n, P57266399188627660.a n = A035291 (n + 1)

theorem P57266399188627660.correct : P57266399188627660.Spec := by
  intro n
  simp only [A035291, Nat.add_sub_cancel]

end A035291

/-! ## A035291.P238979479654757615

`(3*(n+1)^4-10*(n+1)^3+9*(n+1)²-2*(n+1))/3`
-/

namespace A035291.P238979479654757615
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((3 * (n + 1) ^ 4 : ℤ) - (10 * (n + 1) ^ 3 : ℤ) + (9 * (n + 1) ^ 2 : ℤ) - (2 * (n + 1) : ℤ) : ℚ) / 3

end

end A035291.P238979479654757615

namespace A035291

/-- `(3*(n+1)^4-10*(n+1)^3+9*(n+1)²-2*(n+1))/3` -/
def P238979479654757615.Spec : Prop :=
  ∀ n, P238979479654757615.a n = (A035291 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P238979479654757615.correct : P238979479654757615.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A035291, Nat.add_sub_cancel, A035291.P238979479654757615.a, A035291.P57266399188627660.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A035291

/-! ## A035291.P8799689016893335288

`5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` with `a(0)=0, a(1)=0, a(2)=16, a(3)=88, a(4)=280`
-/

namespace A035291.P8799689016893335288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 16, 88, 280] fun n a =>
  5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n - 3) - 5 * a (n - 4) + a (n - 5)

end

end A035291.P8799689016893335288

namespace A035291

/-- `5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` -/
def P8799689016893335288.Spec : Prop :=
  ∀ n, P8799689016893335288.a n = A035291 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P8799689016893335288.correct : P8799689016893335288.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A035291, Nat.add_sub_cancel, A035291.P8799689016893335288.a, A035291.P57266399188627660.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A035291

/-! ## A035291.P6857053431083885947

`2*A036464(n+1)`
-/

namespace A035291.P6857053431083885947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A036464 (n + 1)

end

end A035291.P6857053431083885947

namespace A035291

/-- `2*A036464(n+1)` -/
def P6857053431083885947.Spec : Prop :=
  ∀ n, P6857053431083885947.a n = A035291 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6857053431083885947.correct : P6857053431083885947.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A035291] [A035291.P6857053431083885947.a, A035291.P57266399188627660.a] [A036464, A036464.P6645508525514235542.a]

end A035291

/-! ## A035291.P2115173983829045055

`∑[8*C(n, 2)*n]`
-/

namespace A035291.P2115173983829045055
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8 * (Nat.choose n 2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A035291.P2115173983829045055

namespace A035291

/-- `∑[8*C(n, 2)*n]` -/
def P2115173983829045055.Spec : Prop :=
  ∀ n, (P2115173983829045055.a n : ℤ) = A035291 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P2115173983829045055.correct : P2115173983829045055.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A035291, Nat.add_sub_cancel, A035291.P2115173983829045055.f1, A035291.P2115173983829045055.a, A035291.P57266399188627660.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [Finset.sum_range_succ]
      try push_cast
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A035291

/-! ## A035291.P18276264038129492360

`4*∑[n*lcm(n, n-1)]`
-/

namespace A035291.P18276264038129492360
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * Int.lcm (n : ℤ) ((n : ℤ) - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A035291.P18276264038129492360

namespace A035291

/-- `4*∑[n*lcm(n, n-1)]` -/
def P18276264038129492360.Spec : Prop :=
  ∀ n, (P18276264038129492360.a n : ℤ) = A035291 (n + 1)

end A035291

/-! ## A035291.P3077121375289360112

`∑[n*∑[a(n-1)+8]]` with `a(0)=0, a(1)=0`
-/

namespace A035291.P3077121375289360112
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 0] fun n f2 =>
  f2 (n - 1) + 8

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A035291.P3077121375289360112

namespace A035291

/-- `∑[n*∑[a(n-1)+8]]` -/
def P3077121375289360112.Spec : Prop :=
  ∀ n, (P3077121375289360112.a n : ℤ) = A035291 (n + 1)

end A035291

/-! ## A035291.P9776630951611750911

`a(n-1)+(n-1)*(2*n)²` with `a(0)=0`
-/

namespace A035291.P9776630951611750911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + ((n : ℤ) - 1) * ((2 * n) ^ 2 : ℤ)

end

end A035291.P9776630951611750911

namespace A035291

/-- `a(n-1)+(n-1)*(2*n)²` -/
def P9776630951611750911.Spec : Prop :=
  ∀ n, P9776630951611750911.a n = A035291 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P9776630951611750911.correct : P9776630951611750911.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A035291, Nat.add_sub_cancel, A035291.P9776630951611750911.a, A035291.P57266399188627660.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A035291

/-! ## A035291.P17002530132456294343

`(3*(2*n+1)+1)*C(n+1, 3)`
-/

namespace A035291.P17002530132456294343
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (3 * (2 * n + 1) + 1) * Nat.choose (n + 1) 3

end

end A035291.P17002530132456294343

namespace A035291

/-- `(3*(2*n+1)+1)*C(n+1, 3)` -/
def P17002530132456294343.Spec : Prop :=
  ∀ n, (P17002530132456294343.a n : ℤ) = A035291 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P17002530132456294343.correct : P17002530132456294343.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A035291, Nat.add_sub_cancel, A035291.P17002530132456294343.a, A035291.P57266399188627660.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A035291

/-! ## A035291.P17294654921560796692

`floor(a(n-1)+2*n*(n-1)*2*n)` with `a(0)=0`

`floor` is left out, it is the identity on integers.
-/

namespace A035291.P17294654921560796692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + (2 * n : ℤ) * (((n : ℤ) - 1) * (2 * n : ℤ))

end

end A035291.P17294654921560796692

namespace A035291

/-- `floor(a(n-1)+2*n*(n-1)*2*n)` -/
def P17294654921560796692.Spec : Prop :=
  ∀ n, P17294654921560796692.a n = A035291 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P17294654921560796692.correct : P17294654921560796692.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A035291, Nat.add_sub_cancel, A035291.P17294654921560796692.a, A035291.P57266399188627660.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A035291

/-! ## A035291.P11313703716838505310

`∑[4*A045991(n)]`
-/

namespace A035291.P11313703716838505310
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A045991 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A035291.P11313703716838505310

namespace A035291

/-- `∑[4*A045991(n)]` -/
def P11313703716838505310.Spec : Prop :=
  ∀ n, P11313703716838505310.a n = A035291 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P11313703716838505310.correct : P11313703716838505310.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A035291, Nat.add_sub_cancel, A035291.P11313703716838505310.f1, A035291.P11313703716838505310.a, A035291.P57266399188627660.a, A045991, A045991.P16915764248010155243.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 0, 16, 8] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A035291

/-! ## A035291.P18433526216318838092

`A146298(n)+n²²`
-/

namespace A035291.P18433526216318838092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146298 n + ((n ^ 2) ^ 2 : ℤ)

end

end A035291.P18433526216318838092

namespace A035291

/-- `A146298(n)+n²²` -/
def P18433526216318838092.Spec : Prop :=
  ∀ n, P18433526216318838092.a n = A035291 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18433526216318838092.correct : P18433526216318838092.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A035291] [A035291.P18433526216318838092.a, A035291.P57266399188627660.a] [A146298, A146298.P11485159301145568755.a, A000292, A000292.P18322089543142633594.a, A000578, A000578.P12162961755414704816.a]

end A035291

/-! ## A035291.P9293980564572293537

`A172047(n)-∑[n]²`
-/

namespace A035291.P9293980564572293537
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172047 n - (((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℤ)

end

end A035291.P9293980564572293537

namespace A035291

/-- `A172047(n)-∑[n]²` -/
def P9293980564572293537.Spec : Prop :=
  ∀ n, P9293980564572293537.a n = A035291 (n + 1)

end A035291

/-! ## A035291.P6390384210599393800

`∑[A173121(n)/(n+1)]`
-/

namespace A035291.P6390384210599393800
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A173121 n : ℚ) / (n + 1 : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A035291.P6390384210599393800

namespace A035291

/-- `∑[A173121(n)/(n+1)]` -/
def P6390384210599393800.Spec : Prop :=
  ∀ n, P6390384210599393800.a n = (A035291 (n + 1) : ℚ)

end A035291

/-! ## A035291.P5385628641483307668

`2*(A212560(n)-∑[n])`
-/

namespace A035291.P5385628641483307668
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A212560 n - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ))

end

end A035291.P5385628641483307668

namespace A035291

/-- `2*(A212560(n)-∑[n])` -/
def P5385628641483307668.Spec : Prop :=
  ∀ n, P5385628641483307668.a n = A035291 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5385628641483307668.correct : P5385628641483307668.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A035291] [A035291.P5385628641483307668.f1, A035291.P5385628641483307668.a, A035291.P57266399188627660.a] [A212560, A212560.P14721854543436764219.a]

end A035291

/-! ## A035291.P10491105568553904557

`∑[C(n, 2)]*A016957(n)`
-/

namespace A035291.P10491105568553904557
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) * A016957 n

end

end A035291.P10491105568553904557

namespace A035291

/-- `∑[C(n, 2)]*A016957(n)` -/
def P10491105568553904557.Spec : Prop :=
  ∀ n, P10491105568553904557.a n = A035291 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P10491105568553904557.correct : P10491105568553904557.Spec := by
  sequence_tactic Tactics.window7_closers_references [A035291] [A035291.P10491105568553904557.f1, A035291.P10491105568553904557.a, A035291.P57266399188627660.a] [A016957, A016957.P9941618694539595759.a]

end A035291

/-! ## A035291.P15653392429088768227

`∑[2*n]²-A002492(n)`
-/

namespace A035291.P15653392429088768227
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℤ) - A002492 n

end

end A035291.P15653392429088768227

namespace A035291

/-- `∑[2*n]²-A002492(n)` -/
def P15653392429088768227.Spec : Prop :=
  ∀ n, P15653392429088768227.a n = A035291 (n + 1)

end A035291

/-! ## A035291.P9004402374921218258

`4*∑[(n-1)*A000290(n)]`
-/

namespace A035291.P9004402374921218258
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) * A000290 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A035291.P9004402374921218258

namespace A035291

/-- `4*∑[(n-1)*A000290(n)]` -/
def P9004402374921218258.Spec : Prop :=
  ∀ n, P9004402374921218258.a n = A035291 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9004402374921218258.correct : P9004402374921218258.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A035291] [A035291.P9004402374921218258.f1, A035291.P9004402374921218258.a, A035291.P57266399188627660.a] [A000290, A000290.P12206242496348924484.a]

end A035291

/-! ## A035291.P16502951796149053525

`4*A172123(n)-a(n-1)` with `a(0)=0`
-/

namespace A035291.P16502951796149053525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  4 * A172123 n - a (n - 1)

end

end A035291.P16502951796149053525

namespace A035291

/-- `4*A172123(n)-a(n-1)` -/
def P16502951796149053525.Spec : Prop :=
  ∀ n, P16502951796149053525.a n = A035291 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16502951796149053525.correct : P16502951796149053525.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A035291] [A035291.P16502951796149053525.a, A035291.P57266399188627660.a] [A172123, A172123.P6343047746183582590.a]

end A035291

/-! ## A035291.P10366672323607977933

`(n+1)²²-A034720(n+1)`
-/

namespace A035291.P10366672323607977933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((n + 1) ^ 2) ^ 2 : ℤ) - A034720 (n + 1)

end

end A035291.P10366672323607977933

namespace A035291

/-- `(n+1)²²-A034720(n+1)` -/
def P10366672323607977933.Spec : Prop :=
  ∀ n, P10366672323607977933.a n = A035291 (n + 1)

end A035291

/-!
# A035292: Number of similar sublattices of Z^4 of index n^2.

The programs for A035292, the canonical program `A035292.P15683041574898853470` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A035292 has offset 1).

The definition of A035292 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A035292.P15180445131035450775

`and(3, Δ[n²])*A045771(n+1)`
-/

namespace A035292.P15180445131035450775
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 3 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) * A045771 (n + 1)

end

end A035292.P15180445131035450775

namespace A035292

/-- `and(3, Δ[n²])*A045771(n+1)` -/
def P15180445131035450775.Spec : Prop :=
  ∀ n, P15180445131035450775.a n = A035292 (n + 1)

end A035292

/-! ## A035292.P15683041574898853470

`A010684(n)*A045771(n+1)`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A035292

/-- `A010684(n)*A045771(n+1)` -/
def P15683041574898853470.Spec : Prop :=
  ∀ n, P15683041574898853470.a n = A035292 (n + 1)

theorem P15683041574898853470.correct : P15683041574898853470.Spec := by
  intro n
  simp only [A035292, Nat.add_sub_cancel]

end A035292

/-! ## A035292.P6743853172045837450

`Δ[A042948(n)]*A045771(n+1)`
-/

namespace A035292.P6743853172045837450
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042948 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A045771 (n + 1)

end

end A035292.P6743853172045837450

namespace A035292

/-- `Δ[A042948(n)]*A045771(n+1)` -/
def P6743853172045837450.Spec : Prop :=
  ∀ n, P6743853172045837450.a n = A035292 (n + 1)

end A035292

/-! ## A035292.P5501040609387562047

`A010873(2*n+1)*A045771(n+1)`
-/

namespace A035292.P5501040609387562047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010873 (2 * n + 1) * A045771 (n + 1)

end

end A035292.P5501040609387562047

namespace A035292

/-- `A010873(2*n+1)*A045771(n+1)` -/
def P5501040609387562047.Spec : Prop :=
  ∀ n, P5501040609387562047.a n = A035292 (n + 1)

end A035292

/-! ## A035292.P937153449128035291

`A045771(n+1)/6*A040074(n+1)`
-/

namespace A035292.P937153449128035291
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A045771 (n + 1) : ℚ) / 6 * (A040074 (n + 1) : ℚ)

end

end A035292.P937153449128035291

namespace A035292

/-- `A045771(n+1)/6*A040074(n+1)` -/
def P937153449128035291.Spec : Prop :=
  ∀ n, P937153449128035291.a n = (A035292 (n + 1) : ℚ)

end A035292

/-! ## A035292.P16563530555660614280

`∑{d}[n+1, A045771(#)*A130706((n+1)/#-1)]`
-/

namespace A035292.P16563530555660614280
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A045771 d * A130706 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ) - 1)).toNat

end

end A035292.P16563530555660614280

namespace A035292

/-- `∑{d}[n+1, A045771(#)*A130706((n+1)/#-1)]` -/
def P16563530555660614280.Spec : Prop :=
  ∀ n, P16563530555660614280.a n = A035292 (n + 1)

end A035292

/-! ## A035292.P4050562876467015545

`A045771(n+1)*A084101(2*n)`
-/

namespace A035292.P4050562876467015545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045771 (n + 1) * A084101 (2 * n)

end

end A035292.P4050562876467015545

namespace A035292

/-- `A045771(n+1)*A084101(2*n)` -/
def P4050562876467015545.Spec : Prop :=
  ∀ n, P4050562876467015545.a n = A035292 (n + 1)

end A035292

/-! ## A035292.P8490354677191742164

`A045771(2*(n+1))*A099545(2*n+1)`
-/

namespace A035292.P8490354677191742164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045771 (2 * (n + 1)) * A099545 (2 * n + 1)

end

end A035292.P8490354677191742164

namespace A035292

/-- `A045771(2*(n+1))*A099545(2*n+1)` -/
def P8490354677191742164.Spec : Prop :=
  ∀ n, P8490354677191742164.a n = A035292 (n + 1)

end A035292

/-! ## A035292.P5026776057453589438

`ratio[A108411(n)]*A045771(n+1)`
-/

namespace A035292.P5026776057453589438
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108411 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℚ) / (f1 n : ℚ) * (A045771 (n + 1) : ℚ)

end

end A035292.P5026776057453589438

namespace A035292

/-- `ratio[A108411(n)]*A045771(n+1)` -/
def P5026776057453589438.Spec : Prop :=
  ∀ n, P5026776057453589438.a n = (A035292 (n + 1) : ℚ)

end A035292

/-!
# A035294: Number of ways to partition 2n into distinct positive integers.

The programs for A035294, there is no canonical definition to state claims against.
-/

/-! ## A035294.P13729497577734316527

`A000041(n)+A282893(n)`
-/

namespace A035294.P13729497577734316527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n + A282893 n

end

end A035294.P13729497577734316527

/-! ## A035294.P6270534208134118072

`A000009(2*n)`
-/

namespace A035294.P6270534208134118072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000009 (2 * n)

end

end A035294.P6270534208134118072

/-! ## A035294.P18140062378720255119

`A365828(n)+A111133(n)`
-/

namespace A035294.P18140062378720255119
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365828 n + A111133 n

end

end A035294.P18140062378720255119

/-! ## A035294.P11276831942675804682

`A282892(2*n)+A000041(n)`
-/

namespace A035294.P11276831942675804682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282892 (2 * n) + A000041 n

end

end A035294.P11276831942675804682

/-! ## A035294.P11842090738247902868

`A238708(2*n)+A003114(2*n)`
-/

namespace A035294.P11842090738247902868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238708 (2 * n) + A003114 (2 * n)

end

end A035294.P11842090738247902868

/-! ## A035294.P4819152397123931699

`A081360(2*n)`
-/

namespace A035294.P4819152397123931699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081360 (2 * n)

end

end A035294.P4819152397123931699

/-! ## A035294.P8008276093840335510

`A111133(2*n)+1`
-/

namespace A035294.P8008276093840335510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111133 (2 * n) + 1

end

end A035294.P8008276093840335510

/-! ## A035294.P6178525094253561982

`abs(record[A081360(n+1)])`
-/

namespace A035294.P6178525094253561982
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081360 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)|

end

end A035294.P6178525094253561982

/-! ## A035294.P11823189022424762538

`ceil(A087135(2*n)/2)`
-/

namespace A035294.P11823189022424762538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A087135 (2 * n) : ℚ) / 2⌉

end

end A035294.P11823189022424762538

/-! ## A035294.P87041707125024700

`ceil(A333147(2*n)/2)`
-/

namespace A035294.P87041707125024700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A333147 (2 * n) : ℚ) / 2⌉

end

end A035294.P87041707125024700

/-! ## A035294.P8119965201546951021

`A117409(A103517(n))`
-/

namespace A035294.P8119965201546951021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117409 (A103517 n).toNat

end

end A035294.P8119965201546951021

/-! ## A035294.P6336591395496493925

`A357456(A004278(n+2))`
-/

namespace A035294.P6336591395496493925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357456 (A004278 (n + 2)).toNat

end

end A035294.P6336591395496493925

/-! ## A035294.P8234816084744113

`A052839(A004275(n+1))-1`
-/

namespace A035294.P8234816084744113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052839 (A004275 (n + 1)).toNat - 1

end

end A035294.P8234816084744113

/-! ## A035294.P4524549574509807356

`A282893(n)+A035363(2*n)`
-/

namespace A035294.P4524549574509807356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282893 n + A035363 (2 * n)

end

end A035294.P4524549574509807356

/-! ## A035294.P17410736095828935642

`A096765(2*n)+A025147(2*n)`
-/

namespace A035294.P17410736095828935642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096765 (2 * n) + A025147 (2 * n)

end

end A035294.P17410736095828935642

/-! ## A035294.P6116636501194112178

`A167932(2*n)-A032741(2*n)`
-/

namespace A035294.P6116636501194112178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167932 (2 * n) - A032741 (2 * n)

end

end A035294.P6116636501194112178

/-! ## A035294.P7675724423774115651

`A096765(2*n+1)+A096765(2*n)`
-/

namespace A035294.P7675724423774115651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096765 (2 * n + 1) + A096765 (2 * n)

end

end A035294.P7675724423774115651

/-! ## A035294.P15535440053851642911

`max(A117409(2*n+1), A117409(2*(n+1)))`
-/

namespace A035294.P15535440053851642911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  max (A117409 (2 * n + 1)) (A117409 (2 * (n + 1)))

end

end A035294.P15535440053851642911

/-! ## A035294.P10151560314156445093

`A025147(2*n+1)+A025147(2*n)-A087897(2*n+1)`
-/

namespace A035294.P10151560314156445093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025147 (2 * n + 1) + (A025147 (2 * n) - A087897 (2 * n + 1))

end

end A035294.P10151560314156445093

/-! ## A035294.P12152682800433901428

`A058696(n)-A366527(n)`
-/

namespace A035294.P12152682800433901428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058696 n - A366527 n

end

end A035294.P12152682800433901428

/-!
# A035295: Expansion of sum ( q^n / product( 1-q^k, k=1..3*n), n=0..inf ).

The programs for A035295, there is no canonical definition to state claims against.
-/

/-! ## A035295.P7018794079076856561

`A035382(3*n)`
-/

namespace A035295.P7018794079076856561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035382 (3 * n)

end

end A035295.P7018794079076856561

/-! ## A035295.P15718300212895432169

`A116373(3*A008486(n))`
-/

namespace A035295.P15718300212895432169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116373 (3 * A008486 n).toNat

end

end A035295.P15718300212895432169

/-! ## A035295.P8155834715071148301

`A342778(A173564(n))`
-/

namespace A035295.P8155834715071148301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342778 (A173564 n).toNat

end

end A035295.P8155834715071148301

/-! ## A035295.P5995153049969379323

`A356944(A342492(n))`
-/

namespace A035295.P5995153049969379323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356944 (A342492 n).toNat

end

end A035295.P5995153049969379323

/-! ## A035295.P11734832849461169169

`A128557(A385010(n+1))`
-/

namespace A035295.P11734832849461169169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128557 (A385010 (n + 1)).toNat

end

end A035295.P11734832849461169169

/-!
# A035296: Expansion of sum ( q^n / product( 1-q^k, k=1..4*n), n=0..inf ).

The programs for A035296, there is no canonical definition to state claims against.
-/

/-! ## A035296.P14882388764568203646

`A035451(4*n)`
-/

namespace A035296.P14882388764568203646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035451 (4 * n)

end

end A035296.P14882388764568203646

/-! ## A035296.P8457726748027456265

`Δ[A035451(A008586(n-1))+a(n-1)]` with `a(0)=1`
-/

namespace A035296.P8457726748027456265
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A035451 (A008586 (n - 1)).toNat + f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A035296.P8457726748027456265

/-! ## A035296.P11602352706167121658

`A295866(A093309(n+2))`
-/

namespace A035296.P11602352706167121658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295866 (A093309 (n + 2)).toNat

end

end A035296.P11602352706167121658

/-! ## A035296.P11633017014186223005

`A374519(a(n-1)+n)` with `a(0)=1`
-/

namespace A035296.P11633017014186223005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A374519 (a (n - 1) + (n : ℤ)).toNat

end

end A035296.P11633017014186223005

/-! ## A035296.P3093946448519894211

`A111651(A184698(n+1))`
-/

namespace A035296.P3093946448519894211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111651 (A184698 (n + 1)).toNat

end

end A035296.P3093946448519894211

/-!
# A035297: Expansion of sum ( q^n / product( 1-q^k, k=1..5*n), n=0..inf ).

The programs for A035297, there is no canonical definition to state claims against.
-/

/-! ## A035297.P14244468346618902114

`A109697(5*n)`
-/

namespace A035297.P14244468346618902114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109697 (5 * n)

end

end A035297.P14244468346618902114

/-! ## A035297.P12689003970224856065

`A390394(2*a(n-1))` with `a(0)=1, a(1)=1`
-/

namespace A035297.P12689003970224856065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A390394 (2 * a (n - 1)).toNat

end

end A035297.P12689003970224856065

/-! ## A035297.P4988547038831055885

`A092982(A056179(n))`
-/

namespace A035297.P4988547038831055885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092982 (A056179 n).toNat

end

end A035297.P4988547038831055885

/-! ## A035297.P4095344851710255532

`A292582(A002001(n))`
-/

namespace A035297.P4095344851710255532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292582 (A002001 n).toNat

end

end A035297.P4095344851710255532

/-! ## A035297.P6175481820078779072

`A263846(A100025(n))`
-/

namespace A035297.P6175481820078779072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263846 (A100025 n).toNat

end

end A035297.P6175481820078779072

/-!
# A035298: Expansion of sum ( q^n / product( 1-q^k, k=1..6*n), n=0..inf ).

The programs for A035298, there is no canonical definition to state claims against.
-/

/-! ## A035298.P7516167684911066615

`A109701(6*n)`
-/

namespace A035298.P7516167684911066615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109701 (6 * n)

end

end A035298.P7516167684911066615

/-! ## A035298.P9783895355970165258

`A295866(A320244(n))`
-/

namespace A035298.P9783895355970165258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295866 (A320244 n).toNat

end

end A035298.P9783895355970165258

/-! ## A035298.P8882173344907948895

`A106829(A122928(n))`
-/

namespace A035298.P8882173344907948895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106829 (A122928 n).toNat

end

end A035298.P8882173344907948895

/-! ## A035298.P9567882574554082949

`A325389(A035295(n))`
-/

namespace A035298.P9567882574554082949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325389 (A035295 n).toNat

end

end A035298.P9567882574554082949

/-! ## A035298.P14619977347309147747

`A351846(A116851(n+2))`
-/

namespace A035298.P14619977347309147747
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351846 (A116851 (n + 2)).toNat

end

end A035298.P14619977347309147747

