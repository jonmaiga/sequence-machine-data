import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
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
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C022
import Seq.B000.C024
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C028
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C049
import Seq.B000.C050
import Seq.B000.C051
import Seq.B000.C052
import Seq.B000.C053
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C009
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B002.C007
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C003
import Seq.B003.C004
import Seq.B003.C005
import Seq.B003.C006
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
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
import Seq.B011.C000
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
import Tactics.Generated.keepers_merged_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A372302: Numbers k for which the Zeckendorf representation A014417(k) ends with "1001".

The programs for A372302, the canonical program `A372302.P1592687612405792873` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372302 has offset 1).

The definition of A372302 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A372302.P1592687612405792873

`A035338(n)+1`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A372302

/-- `A035338(n)+1` -/
def P1592687612405792873.Spec : Prop :=
  ∀ n, P1592687612405792873.a n = A372302 (n + 1)

theorem P1592687612405792873.correct : P1592687612405792873.Spec := by
  intro n
  simp only [A372302, Nat.add_sub_cancel]

end A372302

/-! ## A372302.P14677177631051583210

`A134863(n+1)-1`
-/

namespace A372302.P14677177631051583210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134863 (n + 1) - 1

end

end A372302.P14677177631051583210

namespace A372302

/-- `A134863(n+1)-1` -/
def P14677177631051583210.Spec : Prop :=
  ∀ n, P14677177631051583210.a n = A372302 (n + 1)

end A372302

/-! ## A372302.P8920627941626807037

`a(n-1)+8+5*A005614(n-1)` with `a(0)=6`
-/

namespace A372302.P8920627941626807037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [6] fun n a =>
  a (n - 1) + 8 + 5 * A005614 (n - 1)

end

end A372302.P8920627941626807037

namespace A372302

/-- `a(n-1)+8+5*A005614(n-1)` -/
def P8920627941626807037.Spec : Prop :=
  ∀ n, P8920627941626807037.a n = A372302 (n + 1)

end A372302

/-! ## A372302.P17787447135674409081

`∑[xor(9, Δ[floor(ϕ*n)]²)]-2`
-/

namespace A372302.P17787447135674409081
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.goldenRatio * (n : ℝ)⌋

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 9 ((f2 (n + 1) - f2 n) ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 2

end

end A372302.P17787447135674409081

namespace A372302

/-- `∑[xor(9, Δ[floor(ϕ*n)]²)]-2` -/
def P17787447135674409081.Spec : Prop :=
  ∀ n, P17787447135674409081.a n = A372302 (n + 1)

end A372302

/-! ## A372302.P12580674500522143423

`5*floor((n+1)*ϕ)+3*n+1`
-/

namespace A372302.P12580674500522143423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * ⌊(n + 1 : ℝ) * Real.goldenRatio⌋ + (3 * n : ℤ) + 1

end

end A372302.P12580674500522143423

namespace A372302

/-- `5*floor((n+1)*ϕ)+3*n+1` -/
def P12580674500522143423.Spec : Prop :=
  ∀ n, P12580674500522143423.a n = A372302 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12580674500522143423.correct : P12580674500522143423.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A372302] [A372302.P12580674500522143423.a, A372302.P1592687612405792873.a] [A035338, A035338.P2157780946682709003.a]

end A372302

/-! ## A372302.P16131115794907350870

`A134859(A001950(n+1))`
-/

namespace A372302.P16131115794907350870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134859 (A001950 (n + 1)).toNat

end

end A372302.P16131115794907350870

namespace A372302

/-- `A134859(A001950(n+1))` -/
def P16131115794907350870.Spec : Prop :=
  ∀ n, P16131115794907350870.a n = A372302 (n + 1)

end A372302

/-! ## A372302.P8301681527979717802

`A003622(A003623(n+1))`
-/

namespace A372302.P8301681527979717802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003622 (A003623 (n + 1)).toNat

end

end A372302.P8301681527979717802

namespace A372302

/-- `A003622(A003623(n+1))` -/
def P8301681527979717802.Spec : Prop :=
  ∀ n, P8301681527979717802.a n = A372302 (n + 1)

end A372302

/-! ## A372302.P4483261961088971373

`A047924(A003622(n+1))`
-/

namespace A372302.P4483261961088971373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047924 (A003622 (n + 1)).toNat

end

end A372302.P4483261961088971373

namespace A372302

/-- `A047924(A003622(n+1))` -/
def P4483261961088971373.Spec : Prop :=
  ∀ n, P4483261961088971373.a n = A372302 (n + 1)

end A372302

/-! ## A372302.P14702736210888485732

`A095098(A001950(n+1)-1)`
-/

namespace A372302.P14702736210888485732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095098 (A001950 (n + 1) - 1).toNat

end

end A372302.P14702736210888485732

namespace A372302

/-- `A095098(A001950(n+1)-1)` -/
def P14702736210888485732.Spec : Prop :=
  ∀ n, P14702736210888485732.a n = A372302 (n + 1)

end A372302

/-! ## A372302.P7825696341875925234

`A004957(A035336(n+1))`
-/

namespace A372302.P7825696341875925234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004957 (A035336 (n + 1)).toNat

end

end A372302.P7825696341875925234

namespace A372302

/-- `A004957(A035336(n+1))` -/
def P7825696341875925234.Spec : Prop :=
  ∀ n, P7825696341875925234.a n = A372302 (n + 1)

end A372302

/-! ## A372302.P16094071942126644461

`A026278(A001950(A000201(n+1)))`
-/

namespace A372302.P16094071942126644461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026278 (A001950 (A000201 (n + 1)).toNat).toNat

end

end A372302.P16094071942126644461

namespace A372302

/-- `A026278(A001950(A000201(n+1)))` -/
def P16094071942126644461.Spec : Prop :=
  ∀ n, P16094071942126644461.a n = A372302 (n + 1)

end A372302

/-! ## A372302.P2989275309132509528

`A003259(A003623(n+1))`
-/

namespace A372302.P2989275309132509528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003259 (A003623 (n + 1)).toNat

end

end A372302.P2989275309132509528

namespace A372302

/-- `A003259(A003623(n+1))` -/
def P2989275309132509528.Spec : Prop :=
  ∀ n, P2989275309132509528.a n = A372302 (n + 1)

end A372302

/-! ## A372302.P3606211750607719704

`A026352(A003623(n+1)-1)`
-/

namespace A372302.P3606211750607719704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026352 (A003623 (n + 1) - 1).toNat

end

end A372302.P3606211750607719704

namespace A372302

/-- `A026352(A003623(n+1)-1)` -/
def P3606211750607719704.Spec : Prop :=
  ∀ n, P3606211750607719704.a n = A372302 (n + 1)

end A372302

/-! ## A372302.P1647632789275509066

`A187952(A075318(n+1))`
-/

namespace A372302.P1647632789275509066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187952 (A075318 (n + 1)).toNat

end

end A372302.P1647632789275509066

namespace A372302

/-- `A187952(A075318(n+1))` -/
def P1647632789275509066.Spec : Prop :=
  ∀ n, P1647632789275509066.a n = A372302 (n + 1)

end A372302

/-! ## A372302.P11627413560379787065

`A188015(A190509(n+1))`
-/

namespace A372302.P11627413560379787065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188015 (A190509 (n + 1)).toNat

end

end A372302.P11627413560379787065

namespace A372302

/-- `A188015(A190509(n+1))` -/
def P11627413560379787065.Spec : Prop :=
  ∀ n, P11627413560379787065.a n = A372302 (n + 1)

end A372302

/-! ## A372302.P10074693799926624329

`A080746(A035337(n))`
-/

namespace A372302.P10074693799926624329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080746 (A035337 n).toNat

end

end A372302.P10074693799926624329

namespace A372302

/-- `A080746(A035337(n))` -/
def P10074693799926624329.Spec : Prop :=
  ∀ n, P10074693799926624329.a n = A372302 (n + 1)

end A372302

/-! ## A372302.P10958715760612234004

`A000201(A035337(n)+1)`
-/

namespace A372302.P10958715760612234004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000201 (A035337 n + 1).toNat

end

end A372302.P10958715760612234004

namespace A372302

/-- `A000201(A035337(n)+1)` -/
def P10958715760612234004.Spec : Prop :=
  ∀ n, P10958715760612234004.a n = A372302 (n + 1)

end A372302

/-! ## A372302.P10912985973981438638

`A187953(A187949(2*n+1)+n+2)`
-/

namespace A372302.P10912985973981438638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187953 (A187949 (2 * n + 1) + (n + 2 : ℤ)).toNat

end

end A372302.P10912985973981438638

namespace A372302

/-- `A187953(A187949(2*n+1)+n+2)` -/
def P10912985973981438638.Spec : Prop :=
  ∀ n, P10912985973981438638.a n = A372302 (n + 1)

end A372302

/-! ## A372302.P7142761616951585305

`A054089(A075319(n+1))`
-/

namespace A372302.P7142761616951585305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054089 (A075319 (n + 1)).toNat

end

end A372302.P7142761616951585305

namespace A372302

/-- `A054089(A075319(n+1))` -/
def P7142761616951585305.Spec : Prop :=
  ∀ n, P7142761616951585305.a n = A372302 (n + 1)

end A372302

/-! ## A372302.P16628090237802898855

`A187947(A134862(n+1)-(n+2))`
-/

namespace A372302.P16628090237802898855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187947 (A134862 (n + 1) - (n + 2 : ℤ)).toNat

end

end A372302.P16628090237802898855

namespace A372302

/-- `A187947(A134862(n+1)-(n+2))` -/
def P16628090237802898855.Spec : Prop :=
  ∀ n, P16628090237802898855.a n = A372302 (n + 1)

end A372302

/-!
# A372304: Binomial transform of the Gray code sequence.

The programs for A372304, the canonical program `A372304.P16025748734119529628` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372304 has offset 0).

The definition of A372304 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A372304.P16025748734119529628

`∑{#}[n, C(n, #)*A003188(#)]`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A372304

/-- `∑{#}[n, C(n, #)*A003188(#)]` -/
def P16025748734119529628.Spec : Prop :=
  ∀ n, P16025748734119529628.a n = A372304 n

theorem P16025748734119529628.correct : P16025748734119529628.Spec := by
  intro n
  simp only [A372304]

end A372304

/-! ## A372304.P11106873800406887616

`A106515(n)-A115722(A065048(n))`
-/

namespace A372304.P11106873800406887616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106515 n - A115722 (A065048 n).toNat

end

end A372304.P11106873800406887616

namespace A372304

/-- `A106515(n)-A115722(A065048(n))` -/
def P11106873800406887616.Spec : Prop :=
  ∀ n, P11106873800406887616.a n = A372304 n

end A372304

/-! ## A372304.P5464320960955754254

`A106515(n)-A369363(A000288(n))`
-/

namespace A372304.P5464320960955754254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106515 n - A369363 (A000288 n).toNat

end

end A372304.P5464320960955754254

namespace A372304

/-- `A106515(n)-A369363(A000288(n))` -/
def P5464320960955754254.Spec : Prop :=
  ∀ n, P5464320960955754254.a n = A372304 n

end A372304

/-!
# A372305: a(n) = Product_{k=2..n-1} MultiplicativeOrder(k,n) where gcd(k,n)=1.

The programs for A372305, there is no canonical definition to state claims against.
-/

/-! ## A372305.P11066408321784215350

`A065033(A002322(n+1)^A180783(n+1))`
-/

namespace A372305.P11066408321784215350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 (SequenceMachineLib.roundAway ((A002322 (n + 1) : ℚ) ^ (A180783 (n + 1) : ℤ))).toNat

end

end A372305.P11066408321784215350

/-! ## A372305.P16845213827921752307

`A186646(((n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1])^A187889(n))`
-/

namespace A372305.P16845213827921752307
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186646 (SequenceMachineLib.roundAway (((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f2 n), ((p : ℤ) - 1) : ℤ) : ℚ)) ^ (A187889 n : ℤ))).toNat

end

end A372305.P16845213827921752307

/-! ## A372305.P10897939482018646301

`and(A000217(A323865(n)), A366252(n))`
-/

namespace A372305.P10897939482018646301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A000217 (A323865 n).toNat) (A366252 n)

end

end A372305.P10897939482018646301

/-!
# A372306: Cardinality of the largest subset of {1,...,n} such that no three distinct elements of this subset multiply to a square.

The programs for A372306, there is no canonical definition to state claims against.
-/

/-! ## A372306.P3029209707473509493

`A373178(1+n)-A103675(n)`
-/

namespace A372306.P3029209707473509493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373178 (1 + n) - A103675 n

end

end A372306.P3029209707473509493

/-! ## A372306.P9439877081702950052

`xor(A103675(n), A373178(n+1))`
-/

namespace A372306.P9439877081702950052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A103675 n) (A373178 (n + 1))

end

end A372306.P9439877081702950052

/-! ## A372306.P7789394443270499279

`A373178(n+1)-A122841(A058984(n))`
-/

namespace A372306.P7789394443270499279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373178 (n + 1) - A122841 (A058984 n).toNat

end

end A372306.P7789394443270499279

/-! ## A372306.P8775525693000161772

`∑[∑{e}[A200062(n+1)-A136625(n), #]!%2]`
-/

namespace A372306.P8775525693000161772
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200062 (n + 1) - A136625 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (∑ p ∈ Nat.primeFactors (f2 n).natAbs, Nat.factorization (f2 n).natAbs p) % 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A372306.P8775525693000161772

/-! ## A372306.P6085811599192659524

`∑[∑{e}[A200062(n+1)-A287170(n+1), #]!%2]`
-/

namespace A372306.P6085811599192659524
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200062 (n + 1) - A287170 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (∑ p ∈ Nat.primeFactors (f2 n).natAbs, Nat.factorization (f2 n).natAbs p) % 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A372306.P6085811599192659524

/-!
# A372307: Square array read by antidiagonals: T(n,k) is the number of derangements of a multiset comprising n repeats of a k-element set.

The programs for A372307, there is no canonical definition to state claims against.
-/

/-! ## A372307.P13964210188327531494

`A005579(A273712(n+1))`
-/

namespace A372307.P13964210188327531494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005579 (A273712 (n + 1)).toNat

end

end A372307.P13964210188327531494

/-! ## A372307.P562994448366513528

`A000166(row(n)-col(n))^A291451(n)`
-/

namespace A372307.P562994448366513528
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000166 (SequenceMachineLib.triRow n - SequenceMachineLib.triCol n) : ℚ) ^ (A291451 n : ℤ)

end

end A372307.P562994448366513528

/-! ## A372307.P12247544000882591737

`A319189(A242464(n))-A048571(n)`
-/

namespace A372307.P12247544000882591737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319189 (A242464 n).toNat - A048571 n

end

end A372307.P12247544000882591737

/-! ## A372307.P16722646567548236070

`A122204(n+1)^A054581(A007318(n))`
-/

namespace A372307.P16722646567548236070
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A122204 (n + 1) : ℚ) ^ (A054581 (A007318 n).toNat : ℤ)

end

end A372307.P16722646567548236070

/-! ## A372307.P4259079034900810699

`A005811(A347618(n+1)^A048996(n))`
-/

namespace A372307.P4259079034900810699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005811 (SequenceMachineLib.roundAway ((A347618 (n + 1) : ℚ) ^ (A048996 n : ℤ))).toNat

end

end A372307.P4259079034900810699

/-!
# A372308: Composite numbers k such that the digits of k are in nonincreasing order while the digits of the concatenation of k's ascending order prime factors, with repetition, are in nondecreasing order.

The programs for A372308, there is no canonical definition to state claims against.
-/

/-! ## A372308.P6893007898116816609

`A003090(A212390(n))*A212372(n+2)`
-/

namespace A372308.P6893007898116816609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003090 (A212390 n).toNat * A212372 (n + 2)

end

end A372308.P6893007898116816609

/-! ## A372308.P13774231767965998788

`A212372(n+2)+A133010(A062434(n+1))`
-/

namespace A372308.P13774231767965998788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212372 (n + 2) + A133010 (A062434 (n + 1)).toNat

end

end A372308.P13774231767965998788

/-! ## A372308.P18357027519253614378

`A240465(A219019(n+1))+A212372(n+2)`
-/

namespace A372308.P18357027519253614378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240465 (A219019 (n + 1)).toNat + A212372 (n + 2)

end

end A372308.P18357027519253614378

/-! ## A372308.P12840551811344437365

`A212372(A077741(n+1)+1)`
-/

namespace A372308.P12840551811344437365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212372 (A077741 (n + 1) + 1).toNat

end

end A372308.P12840551811344437365

/-! ## A372308.P12408476034156734018

`A240465(A212421(n))+A212372(n+2)`
-/

namespace A372308.P12408476034156734018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240465 (A212421 n).toNat + A212372 (n + 2)

end

end A372308.P12408476034156734018

/-!
# A372310: Number of permutations of length n avoiding the pattern 1324 and with 1 appearing before n.

The programs for A372310, there is no canonical definition to state claims against.
-/

/-! ## A372310.P10732381268423626113

`A323467(A053617(n+2))`
-/

namespace A372310.P10732381268423626113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323467 (A053617 (n + 2)).toNat

end

end A372310.P10732381268423626113

/-!
# A372311: Triangle read by rows: T(n, k) = n^k * Sum_{j=0..n} binomial(n - j, n - k) * Eulerian1(n, j).

The programs for A372311, the canonical program `A372311.P1753275680962923465` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372311 has offset 0).

The definition of A372311 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 738 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A372311.P1753275680962923465

`A028246(1+n)*A079901(n)`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A372311

/-- `A028246(1+n)*A079901(n)` -/
def P1753275680962923465.Spec : Prop :=
  ∀ n, P1753275680962923465.a n = A372311 n

theorem P1753275680962923465.correct : P1753275680962923465.Spec := by
  intro n
  simp only [A372311]

end A372311

/-! ## A372311.P964258215469397039

`A008277(n+1)*A153188(n)`
-/

namespace A372311.P964258215469397039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008277 (n + 1) * A153188 n

end

end A372311.P964258215469397039

namespace A372311

/-- `A008277(n+1)*A153188(n)` -/
def P964258215469397039.Spec : Prop :=
  ∀ n, P964258215469397039.a n = A372311 n

end A372311

/-! ## A372311.P9370856765026096499

`abs(Δ[A278075(n)])*A079901(n)`
-/

namespace A372311.P9370856765026096499
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278075 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n| * A079901 n

end

end A372311.P9370856765026096499

namespace A372311

/-- `abs(Δ[A278075(n)])*A079901(n)` -/
def P9370856765026096499.Spec : Prop :=
  ∀ n, P9370856765026096499.a n = A372311 n

end A372311

/-! ## A372311.P9405876907158629905

`A019538(n+1)/A002260(n+1)*A079901(n)`
-/

namespace A372311.P9405876907158629905
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A019538 (n + 1) : ℚ) / (A002260 (n + 1) : ℚ) * (A079901 n : ℚ)

end

end A372311.P9405876907158629905

namespace A372311

/-- `A019538(n+1)/A002260(n+1)*A079901(n)` -/
def P9405876907158629905.Spec : Prop :=
  ∀ n, P9405876907158629905.a n = (A372311 n : ℚ)

end A372311

/-!
# A372312: Row sums of A372311.

The programs for A372312, there is no canonical definition to state claims against.
-/

/-! ## A372312.P6293363970583907008

`(1+n)*A321189(n)`
-/

namespace A372312.P6293363970583907008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) * A321189 n

end

end A372312.P6293363970583907008

/-! ## A372312.P6052906725617433429

`∑{#}[n, A163626(C(n+1, 2)+#)*(-n)^#]`
-/

namespace A372312.P6052906725617433429
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A163626 (Nat.choose (n + 1) 2 + k) * (-(n : ℤ)) ^ k

end

end A372312.P6052906725617433429

/-! ## A372312.P6584229258219194165

`∑{#}[n, A028246(C(n+1, 2)+#+1)*n^#]`
-/

namespace A372312.P6584229258219194165
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A028246 (Nat.choose (n + 1) 2 + (k + 1)) * (n ^ k : ℤ)

end

end A372312.P6584229258219194165

/-! ## A372312.P8842643443119210124

`lcm(A000027(n+1), A321189(n))`
-/

namespace A372312.P8842643443119210124
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A000027 (n + 1)) (A321189 n)

end

end A372312.P8842643443119210124

/-! ## A372312.P2439692354550623398

`ceil(A094420(n)/A233583(n+1))*A059953(2*n+1)`
-/

namespace A372312.P2439692354550623398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A094420 n : ℚ) / (A233583 (n + 1) : ℚ)⌉ * A059953 (2 * n + 1)

end

end A372312.P2439692354550623398

/-!
# A372315: Expansion of e.g.f. exp( x - LambertW(-2*x)/2 ).

The programs for A372315, the canonical program `A372315.P11808173366417383884` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372315 has offset 0).

The definition of A372315 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A372315.P11808173366417383884

`∑{#}[n, (2*#+1)^(#-1)*C(n, #)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A372315

/-- `∑{#}[n, (2*#+1)^(#-1)*C(n, #)]` -/
def P11808173366417383884.Spec : Prop :=
  ∀ n, P11808173366417383884.a n = (A372315 n : ℚ)

end A372315

/-!
# A372316: Expansion of e.g.f. exp( x - LambertW(-3*x)/3 ).

The programs for A372316, the canonical program `A372316.P13645727399697889800` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372316 has offset 0).

The definition of A372316 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A372316.P13645727399697889800

`∑{#}[n, (3*#+1)^(#-1)*C(n, #)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A372316

/-- `∑{#}[n, (3*#+1)^(#-1)*C(n, #)]` -/
def P13645727399697889800.Spec : Prop :=
  ∀ n, P13645727399697889800.a n = (A372316 n : ℚ)

end A372316

/-!
# A372319: Products of prime triples (p, p+2, p+6) where p = A022004(n).

The programs for A372319, the canonical program `A372319.P6165790239700502449` is in `Seq.B011.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372319 has offset 1).

The definition of A372319 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A372319.P6165790239700502449

`A022004(n+1)*A073648(n+1)*A098412(n+1)`

The canonical program, it is in `Seq.B011.C000`.
-/

namespace A372319

/-- `A022004(n+1)*A073648(n+1)*A098412(n+1)` -/
def P6165790239700502449.Spec : Prop :=
  ∀ n, P6165790239700502449.a n = A372319 (n + 1)

theorem P6165790239700502449.correct : P6165790239700502449.Spec := by
  intro n
  simp only [A372319, Nat.add_sub_cancel]

end A372319

/-! ## A372319.P12786818220386269636

`A022004(n+1)*A030661(A022004(n+1))`
-/

namespace A372319.P12786818220386269636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022004 (n + 1) * A030661 (A022004 (n + 1)).toNat

end

end A372319.P12786818220386269636

namespace A372319

/-- `A022004(n+1)*A030661(A022004(n+1))` -/
def P12786818220386269636.Spec : Prop :=
  ∀ n, P12786818220386269636.a n = A372319 (n + 1)

end A372319

/-! ## A372319.P8071459441380716254

`A129648(A163635(n+1))`
-/

namespace A372319.P8071459441380716254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129648 (A163635 (n + 1)).toNat

end

end A372319.P8071459441380716254

namespace A372319

/-- `A129648(A163635(n+1))` -/
def P8071459441380716254.Spec : Prop :=
  ∀ n, P8071459441380716254.a n = A372319 (n + 1)

end A372319

/-!
# A372320: Expansion of e.g.f. -exp( x + LambertW(-2*x)/2 ).

The programs for A372320, the canonical program `A372320.P14892322930626520721` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372320 has offset 0).

The definition of A372320 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A372320.P14892322930626520721

`∑{#}[n, (2*#-1)^(#-1)*C(n, #)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A372320

/-- `∑{#}[n, (2*#-1)^(#-1)*C(n, #)]` -/
def P14892322930626520721.Spec : Prop :=
  ∀ n, P14892322930626520721.a n = (A372320 n : ℚ)

end A372320

/-!
# A372321: Expansion of e.g.f. -exp( x + LambertW(-3*x)/3 ).

The programs for A372321, the canonical program `A372321.P15419825555125188384` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372321 has offset 0).

The definition of A372321 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A372321.P15419825555125188384

`∑{#}[n, (3*#-1)^(#-1)*C(n, #)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A372321

/-- `∑{#}[n, (3*#-1)^(#-1)*C(n, #)]` -/
def P15419825555125188384.Spec : Prop :=
  ∀ n, P15419825555125188384.a n = (A372321 n : ℚ)

end A372321

/-!
# A372322: a(n) = A010846(A372111(n)).

The programs for A372322, there is no canonical definition to state claims against.
-/

/-! ## A372322.P16458383635042867681

`A010846(A372111(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A372322.P16458383635042867681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010846 (A372111 (n + 1)).toNat

end

end A372322.P16458383635042867681

/-!
# A372324: Expansion of e.g.f. arcsin(x)^2/(2*(1 - x)).

The programs for A372324, there is no canonical definition to state claims against.
-/

/-! ## A372324.P7415200396086176233

`A103221(round((n+1)*A295103(n+1)/2))`
-/

namespace A372324.P7415200396086176233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103221 (SequenceMachineLib.roundAway ((n + 1 : ℚ) * ((A295103 (n + 1) : ℚ) / 2))).toNat

end

end A372324.P7415200396086176233

/-! ## A372324.P16414500792453953109

`A002265(A383145(n)+A005164(n))`
-/

namespace A372324.P16414500792453953109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 (A383145 n + A005164 n).toNat

end

end A372324.P16414500792453953109

/-! ## A372324.P2158722824877407493

`A018825(A112934(n))-A112934(n)`
-/

namespace A372324.P2158722824877407493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018825 (A112934 n).toNat - A112934 n

end

end A372324.P2158722824877407493

/-!
# A372325: Numbers whose binary expansion has an even number of 1's among positions listed in this sequence.

The programs for A372325, the canonical program `A372325.P10269464100503119888` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372325 has offset 1).

The definition of A372325 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A372325.P10269464100503119888

`eq[1, A116549(n)%2]`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A372325

/-- `eq[1, A116549(n)%2]` -/
def P10269464100503119888.Spec : Prop :=
  ∀ n, (P10269464100503119888.a n : ℤ) = A372325 (n + 1)

theorem P10269464100503119888.correct : P10269464100503119888.Spec := by
  intro n
  simp only [A372325, Nat.add_sub_cancel]

end A372325

/-! ## A372325.P8981727373238574847

`eq[0, A142150(A116549(n))]`
-/

namespace A372325.P8981727373238574847
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142150 (A116549 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A372325.P8981727373238574847

namespace A372325

/-- `eq[0, A142150(A116549(n))]` -/
def P8981727373238574847.Spec : Prop :=
  ∀ n, (P8981727373238574847.a n : ℤ) = A372325 (n + 1)

end A372325

/-! ## A372325.P3868834265592792017

`record[n*A059841(A116549(n)+1)]`
-/

namespace A372325.P3868834265592792017
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A059841 (A116549 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A372325.P3868834265592792017

namespace A372325

/-- `record[n*A059841(A116549(n)+1)]` -/
def P3868834265592792017.Spec : Prop :=
  ∀ n, P3868834265592792017.a n = A372325 (n + 1)

end A372325

/-! ## A372325.P11095210444348653214

`record[n*A347871(lcm(7, A116549(n)))]`
-/

namespace A372325.P11095210444348653214
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A347871 (Int.lcm 7 (A116549 n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A372325.P11095210444348653214

namespace A372325

/-- `record[n*A347871(lcm(7, A116549(n)))]` -/
def P11095210444348653214.Spec : Prop :=
  ∀ n, P11095210444348653214.a n = A372325 (n + 1)

end A372325

/-! ## A372325.P13261681903995870487

`lt[A116498(A116549(n)), A000035(n)]`
-/

namespace A372325.P13261681903995870487
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116498 (A116549 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A372325.P13261681903995870487

namespace A372325

/-- `lt[A116498(A116549(n)), A000035(n)]` -/
def P13261681903995870487.Spec : Prop :=
  ∀ n, (P13261681903995870487.a n : ℤ) = A372325 (n + 1)

end A372325

/-! ## A372325.P11130784511045628536

`lt[A116498(A116549(n)), A010815(n)]`
-/

namespace A372325.P11130784511045628536
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116498 (A116549 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010815 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A372325.P11130784511045628536

namespace A372325

/-- `lt[A116498(A116549(n)), A010815(n)]` -/
def P11130784511045628536.Spec : Prop :=
  ∀ n, (P11130784511045628536.a n : ℤ) = A372325 (n + 1)

end A372325

/-! ## A372325.P7210963720880686679

`eq[1, A116510(n)²]`
-/

namespace A372325.P7210963720880686679
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116510 n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A372325.P7210963720880686679

namespace A372325

/-- `eq[1, A116510(n)²]` -/
def P7210963720880686679.Spec : Prop :=
  ∀ n, (P7210963720880686679.a n : ℤ) = A372325 (n + 1)

end A372325

/-! ## A372325.P4261012721891866582

`Δ[n²]-A104104(Δ[n²])`
-/

namespace A372325.P4261012721891866582
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - A104104 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat

end

end A372325.P4261012721891866582

namespace A372325

/-- `Δ[n²]-A104104(Δ[n²])` -/
def P4261012721891866582.Spec : Prop :=
  ∀ n, P4261012721891866582.a n = A372325 (n + 1)

end A372325

/-! ## A372325.P6611197512393486662

`lt[0, A104104(n+1)]`
-/

namespace A372325.P6611197512393486662
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104104 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A372325.P6611197512393486662

namespace A372325

/-- `lt[0, A104104(n+1)]` -/
def P6611197512393486662.Spec : Prop :=
  ∀ n, (P6611197512393486662.a n : ℤ) = A372325 (n + 1)

end A372325

/-! ## A372325.P13648310471596831041

`A104104(2*(n+1))+2*n`
-/

namespace A372325.P13648310471596831041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104104 (2 * (n + 1)) + (2 * n : ℤ)

end

end A372325.P13648310471596831041

namespace A372325

/-- `A104104(2*(n+1))+2*n` -/
def P13648310471596831041.Spec : Prop :=
  ∀ n, P13648310471596831041.a n = A372325 (n + 1)

end A372325

/-!
# A372328: a(n) is the smallest number k such that k*n is a number whose number of divisors is a power of 2 (A036537).

The programs for A372328, there is no canonical definition to state claims against.
-/

/-! ## A372328.P10888442711447535773

`A372329(n+1)/(n+1)`
-/

namespace A372328.P10888442711447535773
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A372329 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A372328.P10888442711447535773

/-! ## A372328.P17761019404365162764

`A102631(A353897(n+1))/(n+1)`
-/

namespace A372328.P17761019404365162764
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A102631 (A353897 (n + 1)).toNat : ℚ) / (n + 1 : ℚ)

end

end A372328.P17761019404365162764

/-! ## A372328.P13677815380823000096

`A353897(n+1)²/A064549(n+1)`
-/

namespace A372328.P13677815380823000096
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A353897 (n + 1) ^ 2 : ℚ) / (A064549 (n + 1) : ℚ)

end

end A372328.P13677815380823000096

/-! ## A372328.P13986741358169735000

`A028310(A372329(n+1)%A028310(n))`
-/

namespace A372328.P13986741358169735000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (Int.tmod (A372329 (n + 1)) (A028310 n)).toNat

end

end A372328.P13986741358169735000

/-! ## A372328.P10600309039380504337

`A365297((n+1)*A365297(A372329(n+1)))`
-/

namespace A372328.P10600309039380504337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365297 ((n + 1 : ℤ) * A365297 (A372329 (n + 1)).toNat).toNat

end

end A372328.P10600309039380504337

/-! ## A372328.P16659588074512643445

`A372379((n+1)²/∏{p}[n+1, #])/(n+1)`
-/

namespace A372328.P16659588074512643445
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A372379 (SequenceMachineLib.roundAway (((n + 1) ^ 2 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ))).toNat : ℚ) / (n + 1 : ℚ)

end

end A372328.P16659588074512643445

/-! ## A372328.P11330990983197252664

`A372379(A102631(n+1))/(n+1)`
-/

namespace A372328.P11330990983197252664
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A372379 (A102631 (n + 1)).toNat : ℚ) / (n + 1 : ℚ)

end

end A372328.P11330990983197252664

/-! ## A372328.P9031470826828494881

`A372379((n+1)²)/(n+1)`
-/

namespace A372328.P9031470826828494881
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A372379 ((n + 1) ^ 2) : ℚ) / (n + 1 : ℚ)

end

end A372328.P9031470826828494881

/-! ## A372328.P10842094026958447514

`A353897((n+1)²)/A064549(n+1)`
-/

namespace A372328.P10842094026958447514
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A353897 ((n + 1) ^ 2) : ℚ) / (A064549 (n + 1) : ℚ)

end

end A372328.P10842094026958447514

/-!
# A372329: a(n) is the smallest multiple of n whose number of divisors is a power of 2 (A036537).

The programs for A372329, there is no canonical definition to state claims against.
-/

/-! ## A372329.P13236283797127994861

`(n+1)*A372328(n+1)`
-/

namespace A372329.P13236283797127994861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A372328 (n + 1)

end

end A372329.P13236283797127994861

/-! ## A372329.P1700926548808768891

`A102631(A353897(1+n))`
-/

namespace A372329.P1700926548808768891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102631 (A353897 (1 + n)).toNat

end

end A372329.P1700926548808768891

/-! ## A372329.P8925730112897932036

`A353897(n+1)²/A007947(n+1)`
-/

namespace A372329.P8925730112897932036
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A353897 (n + 1) ^ 2 : ℚ) / (A007947 (n + 1) : ℚ)

end

end A372329.P8925730112897932036

/-! ## A372329.P8585660922762684296

`A336551(A353897(n+1)²)+1`
-/

namespace A372329.P8585660922762684296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336551 (A353897 (n + 1) ^ 2).toNat + 1

end

end A372329.P8585660922762684296

/-! ## A372329.P7986848555087290488

`A372379(∏{p}[n+1, #^val(n+1, #²)]²*A372379(n+1))`
-/

namespace A372329.P7986848555087290488
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372379 ((((∏ p ∈ Nat.primeFactors (f1 n), p ^ SequenceMachineLib.valuation (n + 1) (p ^ 2)) ^ 2 : ℕ) : ℤ) * A372379 (n + 1)).toNat

end

end A372329.P7986848555087290488

/-! ## A372329.P6028095991669836550

`A372379((n+1)²/∏{p}[n+1, #])`
-/

namespace A372329.P6028095991669836550
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372379 (SequenceMachineLib.roundAway (((n + 1) ^ 2 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ))).toNat

end

end A372329.P6028095991669836550

/-! ## A372329.P3447141897298178747

`A372379((n+1)²)`
-/

namespace A372329.P3447141897298178747
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372379 ((n + 1) ^ 2)

end

end A372329.P3447141897298178747

/-! ## A372329.P16421636036225181499

`A003557(A353897((n+1)²))`
-/

namespace A372329.P16421636036225181499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003557 (A353897 ((n + 1) ^ 2)).toNat

end

end A372329.P16421636036225181499

/-! ## A372329.P18160269303118482182

`A011262(A366905(n+1)²)`
-/

namespace A372329.P18160269303118482182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011262 (A366905 (n + 1) ^ 2).toNat

end

end A372329.P18160269303118482182

/-! ## A372329.P10519916195784066149

`A350390(A366905(n+1)²)`
-/

namespace A372329.P10519916195784066149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350390 (A366905 (n + 1) ^ 2).toNat

end

end A372329.P10519916195784066149

/-! ## A372329.P9697269385448400072

`A372328(A353897(n+1)²)`
-/

namespace A372329.P9697269385448400072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372328 (A353897 (n + 1) ^ 2).toNat

end

end A372329.P9697269385448400072

/-! ## A372329.P6681093664578160733

`A353897((n+1)²)/A007947(n+1)`
-/

namespace A372329.P6681093664578160733
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A353897 ((n + 1) ^ 2) : ℚ) / (A007947 (n + 1) : ℚ)

end

end A372329.P6681093664578160733

/-!
# A372330: The number of divisors of the smallest multiple of n whose number of divisors is a power of 2 (A036537).

The programs for A372330, the canonical program `A372330.P18180619389445412267` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372330 has offset 1).

The definition of A372330 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A372330.P5290664887693503360

`A000005(A372329(n+1))`
-/

namespace A372330.P5290664887693503360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A372329 (n + 1)).toNat

end

end A372330.P5290664887693503360

namespace A372330

/-- `A000005(A372329(n+1))` -/
def P5290664887693503360.Spec : Prop :=
  ∀ n, P5290664887693503360.a n = A372330 (n + 1)

end A372330

/-! ## A372330.P1103445667428402776

`A037445(A372329(n+1))`
-/

namespace A372330.P1103445667428402776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037445 (A372329 (n + 1)).toNat

end

end A372330.P1103445667428402776

namespace A372330

/-- `A037445(A372329(n+1))` -/
def P1103445667428402776.Spec : Prop :=
  ∀ n, P1103445667428402776.a n = A372330 (n + 1)

end A372330

/-! ## A372330.P15133464481640185518

`2^A372502(n+1)`
-/

namespace A372330.P15133464481640185518
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A372502 (n + 1) : ℤ)

end

end A372330.P15133464481640185518

namespace A372330

/-- `2^A372502(n+1)` -/
def P15133464481640185518.Spec : Prop :=
  ∀ n, P15133464481640185518.a n = (A372330 (n + 1) : ℚ)

end A372330

/-! ## A372330.P1034645945160166023

`∑{d}[1+n, A372504(#)]`
-/

namespace A372330.P1034645945160166023
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A372504 d

end

end A372330.P1034645945160166023

namespace A372330

/-- `∑{d}[1+n, A372504(#)]` -/
def P1034645945160166023.Spec : Prop :=
  ∀ n, P1034645945160166023.a n = A372330 (n + 1)

end A372330

/-! ## A372330.P18180619389445412267

`∏{e}[n+1, A062383(#)]`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A372330

/-- `∏{e}[n+1, A062383(#)]` -/
def P18180619389445412267.Spec : Prop :=
  ∀ n, P18180619389445412267.a n = A372330 (n + 1)

theorem P18180619389445412267.correct : P18180619389445412267.Spec := by
  intro n
  simp only [A372330, Nat.add_sub_cancel]

end A372330

/-! ## A372330.P4290782840179697120

`∏{e}[n+1, A399521(#)]`
-/

namespace A372330.P4290782840179697120
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), A399521 (Nat.factorization (f1 n) p)

end

end A372330.P4290782840179697120

namespace A372330

/-- `∏{e}[n+1, A399521(#)]` -/
def P4290782840179697120.Spec : Prop :=
  ∀ n, P4290782840179697120.a n = A372330 (n + 1)

end A372330

/-! ## A372330.P12166262471630948177

`∏{e}[n+1, A401739(#)]`
-/

namespace A372330.P12166262471630948177
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), A401739 (Nat.factorization (f1 n) p)

end

end A372330.P12166262471630948177

namespace A372330

/-- `∏{e}[n+1, A401739(#)]` -/
def P12166262471630948177.Spec : Prop :=
  ∀ n, P12166262471630948177.a n = A372330 (n + 1)

end A372330

/-! ## A372330.P9132735190792194391

`2^∑{e}[n+1, A070939(#)]`
-/

namespace A372330.P9132735190792194391
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (∑ p ∈ Nat.primeFactors (f1 n), A070939 (Nat.factorization (f1 n) p) : ℤ)

end

end A372330.P9132735190792194391

namespace A372330

/-- `2^∑{e}[n+1, A070939(#)]` -/
def P9132735190792194391.Spec : Prop :=
  ∀ n, P9132735190792194391.a n = (A372330 (n + 1) : ℚ)

end A372330

/-! ## A372330.P18156291479745189554

`2^A196050(A000005(n+1))`
-/

namespace A372330.P18156291479745189554
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A196050 (A000005 (n + 1)).toNat : ℤ)

end

end A372330.P18156291479745189554

namespace A372330

/-- `2^A196050(A000005(n+1))` -/
def P18156291479745189554.Spec : Prop :=
  ∀ n, P18156291479745189554.a n = (A372330 (n + 1) : ℚ)

end A372330

/-! ## A372330.P2244918794797688211

`A037445(n+1)*A372331(n+1)`
-/

namespace A372330.P2244918794797688211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037445 (n + 1) * A372331 (n + 1)

end

end A372330.P2244918794797688211

namespace A372330

/-- `A037445(n+1)*A372331(n+1)` -/
def P2244918794797688211.Spec : Prop :=
  ∀ n, P2244918794797688211.a n = A372330 (n + 1)

end A372330

/-! ## A372330.P15435957351777413305

`A037445(n+1)*A037445(A372328(n+1))`
-/

namespace A372330.P15435957351777413305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037445 (n + 1) * A037445 (A372328 (n + 1)).toNat

end

end A372330.P15435957351777413305

namespace A372330

/-- `A037445(n+1)*A037445(A372328(n+1))` -/
def P15435957351777413305.Spec : Prop :=
  ∀ n, P15435957351777413305.a n = A372330 (n + 1)

end A372330

/-! ## A372330.P8979205357750091454

`2^A196050(∑{#}[n, floor((n+1)/(#+1))-floor(n/(#+1))])`
-/

namespace A372330.P8979205357750091454
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A196050 (∑ k ∈ Finset.range (f1 n + 1), (⌊(n + 1 : ℚ) / (k + 1 : ℚ)⌋ - ⌊(n : ℚ) / (k + 1 : ℚ)⌋)).toNat : ℤ)

end

end A372330.P8979205357750091454

namespace A372330

/-- `2^A196050(∑{#}[n, floor((n+1)/(#+1))-floor(n/(#+1))])` -/
def P8979205357750091454.Spec : Prop :=
  ∀ n, P8979205357750091454.a n = (A372330 (n + 1) : ℚ)

end A372330

/-! ## A372330.P11337134861215378747

`∏{e}[A353897(n+1)², #]`
-/

namespace A372330.P11337134861215378747
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353897 (n + 1) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A372330.P11337134861215378747

namespace A372330

/-- `∏{e}[A353897(n+1)², #]` -/
def P11337134861215378747.Spec : Prop :=
  ∀ n, (P11337134861215378747.a n : ℤ) = A372330 (n + 1)

end A372330

/-! ## A372330.P17112899741576298530

`∏{e}[(n+1)², A053644(#+1)]`
-/

namespace A372330.P17112899741576298530
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), A053644 (Nat.factorization (f1 n) p + 1)

end

end A372330.P17112899741576298530

namespace A372330

/-- `∏{e}[(n+1)², A053644(#+1)]` -/
def P17112899741576298530.Spec : Prop :=
  ∀ n, P17112899741576298530.a n = A372330 (n + 1)

end A372330

/-! ## A372330.P581447245115611580

`A286324(A102631(A353897(n+1)))`
-/

namespace A372330.P581447245115611580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286324 (A102631 (A353897 (n + 1)).toNat).toNat

end

end A372330.P581447245115611580

namespace A372330

/-- `A286324(A102631(A353897(n+1)))` -/
def P581447245115611580.Spec : Prop :=
  ∀ n, P581447245115611580.a n = A372330 (n + 1)

end A372330

/-! ## A372330.P8073431555080258548

`A063511(A076078(n+1))`
-/

namespace A372330.P8073431555080258548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063511 (A076078 (n + 1)).toNat

end

end A372330.P8073431555080258548

namespace A372330

/-- `A063511(A076078(n+1))` -/
def P8073431555080258548.Spec : Prop :=
  ∀ n, P8073431555080258548.a n = A372330 (n + 1)

end A372330

/-! ## A372330.P10735793350138303259

`A138221(A100577(n+1))`
-/

namespace A372330.P10735793350138303259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138221 (A100577 (n + 1)).toNat

end

end A372330.P10735793350138303259

namespace A372330

/-- `A138221(A100577(n+1))` -/
def P10735793350138303259.Spec : Prop :=
  ∀ n, P10735793350138303259.a n = A372330 (n + 1)

end A372330

/-! ## A372330.P4237605254068838915

`A372381((n+1)²)`
-/

namespace A372330.P4237605254068838915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372381 ((n + 1) ^ 2)

end

end A372330.P4237605254068838915

namespace A372330

/-- `A372381((n+1)²)` -/
def P4237605254068838915.Spec : Prop :=
  ∀ n, P4237605254068838915.a n = A372330 (n + 1)

end A372330

/-! ## A372330.P13217752096402571801

`2^A366073((n+1)²)`
-/

namespace A372330.P13217752096402571801
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A366073 ((n + 1) ^ 2) : ℤ)

end

end A372330.P13217752096402571801

namespace A372330

/-- `2^A366073((n+1)²)` -/
def P13217752096402571801.Spec : Prop :=
  ∀ n, P13217752096402571801.a n = (A372330 (n + 1) : ℚ)

end A372330

/-! ## A372330.P16419269802510479866

`2^A401241((n+1)²)`
-/

namespace A372330.P16419269802510479866
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A401241 ((n + 1) ^ 2) : ℤ)

end

end A372330.P16419269802510479866

namespace A372330

/-- `2^A401241((n+1)²)` -/
def P16419269802510479866.Spec : Prop :=
  ∀ n, P16419269802510479866.a n = (A372330 (n + 1) : ℚ)

end A372330

/-!
# A372331: The number of infinitary divisors of the smallest number k such that k*n is a number whose number of divisors is a power of 2 (A036537).

The programs for A372331, the canonical program `A372331.P6557326080855113142` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372331 has offset 1).

The definition of A372331 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A372331.P4772841037592176563

`A037445(A372328(n+1))`
-/

namespace A372331.P4772841037592176563
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037445 (A372328 (n + 1)).toNat

end

end A372331.P4772841037592176563

namespace A372331

/-- `A037445(A372328(n+1))` -/
def P4772841037592176563.Spec : Prop :=
  ∀ n, P4772841037592176563.a n = A372331 (n + 1)

end A372331

/-! ## A372331.P1179075731636110233

`2^A372332(1+n)`
-/

namespace A372331.P1179075731636110233
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A372332 (1 + n) : ℤ)

end

end A372331.P1179075731636110233

namespace A372331

/-- `2^A372332(1+n)` -/
def P1179075731636110233.Spec : Prop :=
  ∀ n, P1179075731636110233.a n = (A372331 (n + 1) : ℚ)

end A372331

/-! ## A372331.P6557326080855113142

`∏{e}[n+1, A080100(#)]`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A372331

/-- `∏{e}[n+1, A080100(#)]` -/
def P6557326080855113142.Spec : Prop :=
  ∀ n, P6557326080855113142.a n = A372331 (n + 1)

theorem P6557326080855113142.correct : P6557326080855113142.Spec := by
  intro n
  simp only [A372331, Nat.add_sub_cancel]

end A372331

/-! ## A372331.P11727275378248446241

`2^∑{e}[1+n, A023416(#)]`
-/

namespace A372331.P11727275378248446241
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (∑ p ∈ Nat.primeFactors (f1 n), A023416 (Nat.factorization (f1 n) p) : ℤ)

end

end A372331.P11727275378248446241

namespace A372331

/-- `2^∑{e}[1+n, A023416(#)]` -/
def P11727275378248446241.Spec : Prop :=
  ∀ n, P11727275378248446241.a n = (A372331 (n + 1) : ℚ)

end A372331

/-! ## A372331.P13613248207041553018

`2^∑{e}[1+n, A080791(#)]`
-/

namespace A372331.P13613248207041553018
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (∑ p ∈ Nat.primeFactors (f1 n), A080791 (Nat.factorization (f1 n) p) : ℤ)

end

end A372331.P13613248207041553018

namespace A372331

/-- `2^∑{e}[1+n, A080791(#)]` -/
def P13613248207041553018.Spec : Prop :=
  ∀ n, P13613248207041553018.a n = (A372331 (n + 1) : ℚ)

end A372331

/-! ## A372331.P11574183866087308869

`A000079(∑{e}[1+n, A080791(#)])`
-/

namespace A372331.P11574183866087308869
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (∑ p ∈ Nat.primeFactors (f1 n), A080791 (Nat.factorization (f1 n) p)).toNat

end

end A372331.P11574183866087308869

namespace A372331

/-- `A000079(∑{e}[1+n, A080791(#)])` -/
def P11574183866087308869.Spec : Prop :=
  ∀ n, P11574183866087308869.a n = A372331 (n + 1)

end A372331

/-! ## A372331.P5680396103039828838

`A372330(n+1)/A037445(n+1)`
-/

namespace A372331.P5680396103039828838
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A372330 (n + 1) : ℚ) / (A037445 (n + 1) : ℚ)

end

end A372331.P5680396103039828838

namespace A372331

/-- `A372330(n+1)/A037445(n+1)` -/
def P5680396103039828838.Spec : Prop :=
  ∀ n, P5680396103039828838.a n = (A372331 (n + 1) : ℚ)

end A372331

/-! ## A372331.P2168630999888124970

`A000005(A372329(n+1))/A037445(n+1)`
-/

namespace A372331.P2168630999888124970
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000005 (A372329 (n + 1)).toNat : ℚ) / (A037445 (n + 1) : ℚ)

end

end A372331.P2168630999888124970

namespace A372331

/-- `A000005(A372329(n+1))/A037445(n+1)` -/
def P2168630999888124970.Spec : Prop :=
  ∀ n, P2168630999888124970.a n = (A372331 (n + 1) : ℚ)

end A372331

/-! ## A372331.P9360309550182622114

`A358260(A372328(n+1)²)`
-/

namespace A372331.P9360309550182622114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358260 (A372328 (n + 1) ^ 2).toNat

end

end A372331.P9360309550182622114

namespace A372331

/-- `A358260(A372328(n+1)²)` -/
def P9360309550182622114.Spec : Prop :=
  ∀ n, P9360309550182622114.a n = A372331 (n + 1)

end A372331

/-! ## A372331.P2586106210470370367

`A286324(A372379(A102631(n+1))/(n+1))`
-/

namespace A372331.P2586106210470370367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286324 (SequenceMachineLib.roundAway ((A372379 (A102631 (n + 1)).toNat : ℚ) / (n + 1 : ℚ))).toNat

end

end A372331.P2586106210470370367

namespace A372331

/-- `A286324(A372379(A102631(n+1))/(n+1))` -/
def P2586106210470370367.Spec : Prop :=
  ∀ n, P2586106210470370367.a n = A372331 (n + 1)

end A372331

/-! ## A372331.P13474588582490328525

`A372380(A036539(A193349(n+1)))`
-/

namespace A372331.P13474588582490328525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372380 (A036539 (A193349 (n + 1)).toNat).toNat

end

end A372331.P13474588582490328525

namespace A372331

/-- `A372380(A036539(A193349(n+1)))` -/
def P13474588582490328525.Spec : Prop :=
  ∀ n, P13474588582490328525.a n = A372331 (n + 1)

end A372331

/-! ## A372331.P17323456786380657234

`A286324(A372379((n+1)²)/(n+1))`
-/

namespace A372331.P17323456786380657234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286324 (SequenceMachineLib.roundAway ((A372379 ((n + 1) ^ 2) : ℚ) / (n + 1 : ℚ))).toNat

end

end A372331.P17323456786380657234

namespace A372331

/-- `A286324(A372379((n+1)²)/(n+1))` -/
def P17323456786380657234.Spec : Prop :=
  ∀ n, P17323456786380657234.a n = A372331 (n + 1)

end A372331

/-! ## A372331.P18171409204255914203

`A366902(A366905((n+1)*A367514(n+1)))`
-/

namespace A372331.P18171409204255914203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366902 (A366905 ((n + 1 : ℤ) * A367514 (n + 1)).toNat).toNat

end

end A372331.P18171409204255914203

namespace A372331

/-- `A366902(A366905((n+1)*A367514(n+1)))` -/
def P18171409204255914203.Spec : Prop :=
  ∀ n, P18171409204255914203.a n = A372331 (n + 1)

end A372331

/-!
# A372332: The number of "Fermi-Dirac primes" (A050376) that are noninfinitary divisors of n.

The programs for A372332, the canonical program `A372332.P7189402295266121524` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372332 has offset 1).

The definition of A372332 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A372331, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A372332.P7189402295266121524

`log2(A372331(n+1))`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A372332

/-- `log2(A372331(n+1))` -/
def P7189402295266121524.Spec : Prop :=
  ∀ n, P7189402295266121524.a n = (A372332 (n + 1) : ℝ)

end A372332

/-! ## A372332.P14980731898137563487

`∑{e}[1+n, A023416(#)]`
-/

namespace A372332.P14980731898137563487
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), A023416 (Nat.factorization (f1 n) p)

end

end A372332.P14980731898137563487

namespace A372332

/-- `∑{e}[1+n, A023416(#)]` -/
def P14980731898137563487.Spec : Prop :=
  ∀ n, P14980731898137563487.a n = A372332 (n + 1)

end A372332

/-! ## A372332.P9459249742923970717

`∑{e}[1+n, A080791(#)]`
-/

namespace A372332.P9459249742923970717
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), A080791 (Nat.factorization (f1 n) p)

end

end A372332.P9459249742923970717

namespace A372332

/-- `∑{e}[1+n, A080791(#)]` -/
def P9459249742923970717.Spec : Prop :=
  ∀ n, P9459249742923970717.a n = A372332 (n + 1)

end A372332

/-! ## A372332.P3932965105286261528

`A285099(A372331(n+1)+1)`
-/

namespace A372332.P3932965105286261528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285099 (A372331 (n + 1) + 1).toNat

end

end A372332.P3932965105286261528

namespace A372332

/-- `A285099(A372331(n+1)+1)` -/
def P3932965105286261528.Spec : Prop :=
  ∀ n, P3932965105286261528.a n = A372332 (n + 1)

end A372332

/-! ## A372332.P1384870020238613944

`A002487(A372331(n+1)-1)`
-/

namespace A372332.P1384870020238613944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002487 (A372331 (n + 1) - 1).toNat

end

end A372332.P1384870020238613944

namespace A372332

/-- `A002487(A372331(n+1)-1)` -/
def P1384870020238613944.Spec : Prop :=
  ∀ n, P1384870020238613944.a n = A372332 (n + 1)

end A372332

/-! ## A372332.P3768597838771440654

`A087808(A372331(n+1)-1)`
-/

namespace A372332.P3768597838771440654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087808 (A372331 (n + 1) - 1).toNat

end

end A372332.P3768597838771440654

namespace A372332

/-- `A087808(A372331(n+1)-1)` -/
def P3768597838771440654.Spec : Prop :=
  ∀ n, P3768597838771440654.a n = A372332 (n + 1)

end A372332

/-! ## A372332.P14350311652527700243

`A372502(n+1)-A064547(n+1)`
-/

namespace A372332.P14350311652527700243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372502 (n + 1) - A064547 (n + 1)

end

end A372332.P14350311652527700243

namespace A372332

/-- `A372502(n+1)-A064547(n+1)` -/
def P14350311652527700243.Spec : Prop :=
  ∀ n, P14350311652527700243.a n = A372332 (n + 1)

end A372332

/-! ## A372332.P13544432321949207782

`A064547(A372329(n+1)/(n+1))`
-/

namespace A372332.P13544432321949207782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064547 (SequenceMachineLib.roundAway ((A372329 (n + 1) : ℚ) / (n + 1 : ℚ))).toNat

end

end A372332.P13544432321949207782

namespace A372332

/-- `A064547(A372329(n+1)/(n+1))` -/
def P13544432321949207782.Spec : Prop :=
  ∀ n, P13544432321949207782.a n = A372332 (n + 1)

end A372332

/-! ## A372332.P4788463627378227545

`A067029(A372331(2*n+1-n))`
-/

namespace A372332.P4788463627378227545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067029 (A372331 (2 * n + 1 - n)).toNat

end

end A372332.P4788463627378227545

namespace A372332

/-- `A067029(A372331(2*n+1-n))` -/
def P4788463627378227545.Spec : Prop :=
  ∀ n, P4788463627378227545.a n = A372332 (n + 1)

end A372332

/-! ## A372332.P1642459568164740229

`A023416(A037445(A372328(n+1)))`
-/

namespace A372332.P1642459568164740229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023416 (A037445 (A372328 (n + 1)).toNat).toNat

end

end A372332.P1642459568164740229

namespace A372332

/-- `A023416(A037445(A372328(n+1)))` -/
def P1642459568164740229.Spec : Prop :=
  ∀ n, P1642459568164740229.a n = A372332 (n + 1)

end A372332

/-! ## A372332.P10364756976365341615

`A064547(A372329(n+1))-A064547(n+1)`
-/

namespace A372332.P10364756976365341615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064547 (A372329 (n + 1)).toNat - A064547 (n + 1)

end

end A372332.P10364756976365341615

namespace A372332

/-- `A064547(A372329(n+1))-A064547(n+1)` -/
def P10364756976365341615.Spec : Prop :=
  ∀ n, P10364756976365341615.a n = A372332 (n + 1)

end A372332

/-! ## A372332.P7849390124031595867

`A382290(A372329(n+1))-A382290(n+1)`
-/

namespace A372332.P7849390124031595867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382290 (A372329 (n + 1)).toNat - A382290 (n + 1)

end

end A372332.P7849390124031595867

namespace A372332

/-- `A382290(A372329(n+1))-A382290(n+1)` -/
def P7849390124031595867.Spec : Prop :=
  ∀ n, P7849390124031595867.a n = A372332 (n + 1)

end A372332

/-! ## A372332.P5901682000463018039

`A374246(2*A112624(n+1))`
-/

namespace A372332.P5901682000463018039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374246 (2 * A112624 (n + 1)).toNat

end

end A372332.P5901682000463018039

namespace A372332

/-- `A374246(2*A112624(n+1))` -/
def P5901682000463018039.Spec : Prop :=
  ∀ n, P5901682000463018039.a n = A372332 (n + 1)

end A372332

/-! ## A372332.P3996182320734708896

`A384422(A047994(A321167((n+1)²)))`
-/

namespace A372332.P3996182320734708896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384422 (A047994 (A321167 ((n + 1) ^ 2)).toNat).toNat

end

end A372332.P3996182320734708896

namespace A372332

/-- `A384422(A047994(A321167((n+1)²)))` -/
def P3996182320734708896.Spec : Prop :=
  ∀ n, P3996182320734708896.a n = A372332 (n + 1)

end A372332

/-!
# A372333: Expansion of e.g.f. -exp(x) * LambertW(-2*x)/2.

The programs for A372333, there is no canonical definition to state claims against.
-/

/-! ## A372333.P8652172843269084971

`n*A130091(A305207(n))`
-/

namespace A372333.P8652172843269084971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A130091 (A305207 n).toNat

end

end A372333.P8652172843269084971

/-!
# A372334: Expansion of e.g.f. -exp(x) * LambertW(-3*x)/3.

The programs for A372334, there is no canonical definition to state claims against.
-/

/-! ## A372334.P6341249090109492048

`A002479(∑[A295552(n)])`
-/

namespace A372334.P6341249090109492048
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295552 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002479 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A372334.P6341249090109492048

/-!
# A372342: Number of noncrossing partitions of [n] that contain exactly one singleton.

The programs for A372342, the canonical program `A372342.P17129522414760120080` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372342 has offset 0).

The definition of A372342 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A372342.P17129522414760120080

`2*(n-2)*a(n-1)/(n-1)+3*a(n-2)` with `a(0)=0, a(1)=1`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A372342

/-- `2*(n-2)*a(n-1)/(n-1)+3*a(n-2)` -/
def P17129522414760120080.Spec : Prop :=
  ∀ n, P17129522414760120080.a n = (A372342 n : ℚ)

end A372342

/-! ## A372342.P3725516737627031001

`abs(n*A099323(n))`
-/

namespace A372342.P3725516737627031001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(n : ℤ) * A099323 n|

end

end A372342.P3725516737627031001

namespace A372342

/-- `abs(n*A099323(n))` -/
def P3725516737627031001.Spec : Prop :=
  ∀ n, P3725516737627031001.a n = A372342 n

end A372342

/-! ## A372342.P741390038232498308

`abs(A174297(1+n))*n`
-/

namespace A372342.P741390038232498308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A174297 (1 + n)| * (n : ℤ)

end

end A372342.P741390038232498308

namespace A372342

/-- `abs(A174297(1+n))*n` -/
def P741390038232498308.Spec : Prop :=
  ∀ n, P741390038232498308.a n = A372342 n

end A372342

/-! ## A372342.P12666793380359693505

`A005043(abs(1-n))*n`
-/

namespace A372342.P12666793380359693505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005043 |1 - (n : ℤ)|.toNat * (n : ℤ)

end

end A372342.P12666793380359693505

namespace A372342

/-- `A005043(abs(1-n))*n` -/
def P12666793380359693505.Spec : Prop :=
  ∀ n, P12666793380359693505.a n = A372342 n

end A372342

/-! ## A372342.P12153479400101550475

`A309303(n)+A194589(n)`
-/

namespace A372342.P12153479400101550475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309303 n + A194589 n

end

end A372342.P12153479400101550475

namespace A372342

/-- `A309303(n)+A194589(n)` -/
def P12153479400101550475.Spec : Prop :=
  ∀ n, P12153479400101550475.a n = A372342 n

end A372342

/-! ## A372342.P1933932488376008334

`A099323(n)*A181983(n)`
-/

namespace A372342.P1933932488376008334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099323 n * A181983 n

end

end A372342.P1933932488376008334

namespace A372342

/-- `A099323(n)*A181983(n)` -/
def P1933932488376008334.Spec : Prop :=
  ∀ n, P1933932488376008334.a n = A372342 n

end A372342

/-! ## A372342.P3944524302146781962

`n*gcd(A000038(n), A099323(n))`
-/

namespace A372342.P3944524302146781962
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * Int.gcd (A000038 n) (A099323 n)

end

end A372342.P3944524302146781962

namespace A372342

/-- `n*gcd(A000038(n), A099323(n))` -/
def P3944524302146781962.Spec : Prop :=
  ∀ n, (P3944524302146781962.a n : ℤ) = A372342 n

end A372342

/-! ## A372342.P11812310750683939082

`n*lcm(A020985(n), A099323(n))`
-/

namespace A372342.P11812310750683939082
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * Int.lcm (A020985 n) (A099323 n)

end

end A372342.P11812310750683939082

namespace A372342

/-- `n*lcm(A020985(n), A099323(n))` -/
def P11812310750683939082.Spec : Prop :=
  ∀ n, (P11812310750683939082.a n : ℤ) = A372342 n

end A372342

/-! ## A372342.P2001320946159915894

`A194589(n+1)+A005043(n)-A246437(n)`
-/

namespace A372342.P2001320946159915894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194589 (n + 1) + (A005043 n - A246437 n)

end

end A372342.P2001320946159915894

namespace A372342

/-- `A194589(n+1)+A005043(n)-A246437(n)` -/
def P2001320946159915894.Spec : Prop :=
  ∀ n, P2001320946159915894.a n = A372342 n

end A372342

/-! ## A372342.P10300560509300919048

`A163865(n)-A391990(n)`
-/

namespace A372342.P10300560509300919048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163865 n - A391990 n

end

end A372342.P10300560509300919048

namespace A372342

/-- `A163865(n)-A391990(n)` -/
def P10300560509300919048.Spec : Prop :=
  ∀ n, P10300560509300919048.a n = A372342 n

end A372342

/-! ## A372342.P14248205577374754760

`n*A091867(A161680(n))`
-/

namespace A372342.P14248205577374754760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A091867 (A161680 n).toNat

end

end A372342.P14248205577374754760

namespace A372342

/-- `n*A091867(A161680(n))` -/
def P14248205577374754760.Spec : Prop :=
  ∀ n, P14248205577374754760.a n = A372342 n

end A372342

/-! ## A372342.P15445980183369838592

`A091867(∑[n]+1)`
-/

namespace A372342.P15445980183369838592
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091867 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A372342.P15445980183369838592

namespace A372342

/-- `A091867(∑[n]+1)` -/
def P15445980183369838592.Spec : Prop :=
  ∀ n, P15445980183369838592.a n = A372342 n

end A372342

/-! ## A372342.P18429231505653734271

`n*A321620(∑[n])`
-/

namespace A372342.P18429231505653734271
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A321620 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A372342.P18429231505653734271

namespace A372342

/-- `n*A321620(∑[n])` -/
def P18429231505653734271.Spec : Prop :=
  ∀ n, P18429231505653734271.a n = A372342 n

end A372342

/-!
# A372344: Square array A(n, k), n, k >= 0, read by upwards antidiagonals; for any n, k >= 0 with respective binary expansions Sum_{i >= 0} b_i * 2^i and Sum_{i >= 0} c_i * 2^i, A(n, k) = Sum_{i >= 0} (b_{i+1} * c_i - b_i * c_{i+1}) * 3^i.

The programs for A372344, there is no canonical definition to state claims against.
-/

/-! ## A372344.P1935222947636470251

`A056594(A283691(n+1)+A142142(n+1))`
-/

namespace A372344.P1935222947636470251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056594 (A283691 (n + 1) + A142142 (n + 1)).toNat

end

end A372344.P1935222947636470251

/-! ## A372344.P11175556869398624899

`A046675(A350910(n+1))^A004812(n+2)`
-/

namespace A372344.P11175556869398624899
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A046675 (A350910 (n + 1)).toNat : ℚ) ^ (A004812 (n + 2) : ℤ)

end

end A372344.P11175556869398624899

/-! ## A372344.P1978699502330569723

`A046675(A350910(n+1))^A297644(3*n+5)`
-/

namespace A372344.P1978699502330569723
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A046675 (A350910 (n + 1)).toNat : ℚ) ^ (A297644 (3 * n + 5) : ℤ)

end

end A372344.P1978699502330569723

/-! ## A372344.P16313297515429062509

`(-A280737(A316693(n+1)))^A246883(n+3)`
-/

namespace A372344.P16313297515429062509
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (-A280737 (A316693 (n + 1)).toNat : ℚ) ^ (A246883 (n + 3) : ℤ)

end

end A372344.P16313297515429062509

/-! ## A372344.P4767792187193951643

`A244895(A110654(3*n+2)*A281080(n+1))`
-/

namespace A372344.P4767792187193951643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244895 (A110654 (3 * n + 2) * A281080 (n + 1)).toNat

end

end A372344.P4767792187193951643

/-!
# A372345: Square array A(n, k), n, k >= 0, read by upwards antidiagonals; for any n, k >= 0 with respective binary expansions Sum_{i >= 0} b_i * 2^i and Sum_{i >= 0} c_i * 2^i, A(n, k) = Sum_{i >= 0} (b_{i+1} * c_i + b_i * c_{i+1}) * 3^i.

The programs for A372345, there is no canonical definition to state claims against.
-/

/-! ## A372345.P1678582800223210718

`A073779(4*A350910(n+1))`
-/

namespace A372345.P1678582800223210718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073779 (4 * A350910 (n + 1)).toNat

end

end A372345.P1678582800223210718

/-! ## A372345.P10882585194052950621

`A269245(A282481(n+1))`
-/

namespace A372345.P10882585194052950621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269245 (A282481 (n + 1)).toNat

end

end A372345.P10882585194052950621

/-! ## A372345.P3781160071588407227

`A067255(A128433(n))`
-/

namespace A372345.P3781160071588407227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067255 (A128433 n).toNat

end

end A372345.P3781160071588407227

/-! ## A372345.P9130581907090132759

`A376933(n+1)%A176298(n)`
-/

namespace A372345.P9130581907090132759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A376933 (n + 1)) (A176298 n)

end

end A372345.P9130581907090132759

/-! ## A372345.P13822064035500468218

`A366794(A152253(n+1))`
-/

namespace A372345.P13822064035500468218
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366794 (A152253 (n + 1)).toNat

end

end A372345.P13822064035500468218

/-!
# A372346: a(n) = Sum_{j=0..n} p(n - j, j) where p(n, x) = Sum_{k=0..n} k! * Stirling2(n, k) * x^k. Row sums of A344499.

The programs for A372346, there is no canonical definition to state claims against.
-/

/-! ## A372346.P15785839660494358153

`ceil(A028855(n+2)/26)`
-/

namespace A372346.P15785839660494358153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A028855 (n + 2) : ℚ) / 26⌉

end

end A372346.P15785839660494358153

/-! ## A372346.P607272020575991576

`A277741(C(2*n, 2)+1)`
-/

namespace A372346.P607272020575991576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277741 (Nat.choose (2 * n) 2 + 1)

end

end A372346.P607272020575991576

/-!
# A372347: a(n) = Sum_{j=0..n} p(n - j, j) where p(n, x) = Sum_{k=0..n} k! * Stirling1(n, k) * x^k.

The programs for A372347, there is no canonical definition to state claims against.
-/

/-! ## A372347.P6023973536028626293

`A101402(A277203(n+1))`
-/

namespace A372347.P6023973536028626293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101402 (A277203 (n + 1)).toNat

end

end A372347.P6023973536028626293

/-! ## A372347.P10205173790984700986

`A091226(A287257(n)+A091241(n+1))`
-/

namespace A372347.P10205173790984700986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091226 (A287257 n + A091241 (n + 1)).toNat

end

end A372347.P10205173790984700986

/-!
# A372348: a(n) = Sum_{j=0..n} p(n - j, j) where p(n, x) = Sum_{k=0..n} k! * Lah(n, k) * x^k where Lah = A271703.

The programs for A372348, there is no canonical definition to state claims against.
-/

/-! ## A372348.P9456414432876896854

`A386651(a(n-1)*n)` with `a(0)=1`
-/

namespace A372348.P9456414432876896854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A386651 (a (n - 1) * (n : ℤ)).toNat

end

end A372348.P9456414432876896854

/-! ## A372348.P14858799677203666268

`A260734(A277540(n))`
-/

namespace A372348.P14858799677203666268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260734 (A277540 n).toNat

end

end A372348.P14858799677203666268

/-!
# A372349: a(n) = Sum_{j=0..n} p(n - j, j) where p(n, x) = Sum_{k=0..n} k! * abs(Stirling1(n, k)) * x^k.

The programs for A372349, there is no canonical definition to state claims against.
-/

/-! ## A372349.P7727575536060328504

`A037458(A211196(n+1)+1)`
-/

namespace A372349.P7727575536060328504
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037458 (A211196 (n + 1) + 1).toNat

end

end A372349.P7727575536060328504

/-! ## A372349.P163787902659195686

`A330055(2*n+3)+A087062(A357146(n))`
-/

namespace A372349.P163787902659195686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330055 (2 * n + 3) + A087062 (A357146 n).toNat

end

end A372349.P163787902659195686

/-!
# A372351: Odd bisection of A371094.

The programs for A372351, there is no canonical definition to state claims against.
-/

/-! ## A372351.P2198274344657230270

`A371094(2*(n+1)-1)`
-/

namespace A372351.P2198274344657230270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371094 (2 * (n + 1) - 1)

end

end A372351.P2198274344657230270

/-! ## A372351.P3246609325536933514

`A371094(or(1, 2*n))`
-/

namespace A372351.P3246609325536933514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371094 (Nat.lor 1 (2 * n))

end

end A372351.P3246609325536933514

/-! ## A372351.P16279627360873179472

`A372289(9*(2*n+1)/3+1)`
-/

namespace A372351.P16279627360873179472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372289 (SequenceMachineLib.roundAway (9 * ((2 * n + 1 : ℚ) / 3) + 1)).toNat

end

end A372351.P16279627360873179472

/-!
# A372353: Array read by upward antidiagonals: A(n, k) = A372352(A372282(n, k)), n,k >= 1.

The programs for A372353, there is no canonical definition to state claims against.
-/

/-! ## A372353.P10073159051219807778

`A372359(1+n)%A293441(n)²`
-/

namespace A372353.P10073159051219807778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A372359 (1 + n)) (A293441 n ^ 2)

end

end A372353.P10073159051219807778

/-! ## A372353.P9640015445839294397

`A372359(runs[A242394(1+n)]+n)`
-/

namespace A372353.P9640015445839294397
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242394 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372359 (SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n + n)

end

end A372353.P9640015445839294397

/-! ## A372353.P14305040161884237860

`A372359(n+1)+C(2, A361833(n+5))`
-/

namespace A372353.P14305040161884237860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372359 (n + 1) + (Nat.choose 2 (A361833 (n + 5)).toNat : ℤ)

end

end A372353.P14305040161884237860

/-! ## A372353.P9718927752762447456

`A372359(n+1)+A008683(∑[72*n+16])`
-/

namespace A372353.P9718927752762447456
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  72 * n + 16

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372359 (n + 1) + A008683 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A372353.P9718927752762447456

/-! ## A372353.P18248490938177784724

`A372359(A225641(n))+A372359(n+1)`
-/

namespace A372353.P18248490938177784724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372359 (A225641 n).toNat + A372359 (n + 1)

end

end A372353.P18248490938177784724

/-! ## A372353.P15761278320519028638

`A372359(n+1)/A115582(A349000(n))`
-/

namespace A372353.P15761278320519028638
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A372359 (n + 1) : ℚ) / (A115582 (A349000 n).toNat : ℚ)

end

end A372353.P15761278320519028638

/-! ## A372353.P15260387796173984205

`A372359(n+1)+A000007(A072381(n+1))`
-/

namespace A372353.P15260387796173984205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372359 (n + 1) + A000007 (A072381 (n + 1)).toNat

end

end A372353.P15260387796173984205

/-! ## A372353.P1886268182337158107

`A003415(A152451(n+4))*A372359(n+1)`
-/

namespace A372353.P1886268182337158107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 (A152451 (n + 4)).toNat * A372359 (n + 1)

end

end A372353.P1886268182337158107

/-! ## A372353.P9651181635131110976

`lcm(A100047(A303646(n+1)), A372359(n+1))`
-/

namespace A372353.P9651181635131110976
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A100047 (A303646 (n + 1)).toNat) (A372359 (n + 1))

end

end A372353.P9651181635131110976

/-! ## A372353.P11348620712236170666

`C(A372359(n+1), A181936(A210501(n+1)))`
-/

namespace A372353.P11348620712236170666
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A372359 (n + 1)).toNat (A181936 (A210501 (n + 1)).toNat).toNat

end

end A372353.P11348620712236170666

/-!
# A372355: Array read by upward antidiagonals: A(n,k) = A372285(1+n, k)-A372285(n, k), n,k >= 1.

The programs for A372355, there is no canonical definition to state claims against.
-/

/-! ## A372355.P1140943078766994112

`A372356(n+1)+A000122(A353719(3*n+1))`
-/

namespace A372355.P1140943078766994112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372356 (n + 1) + A000122 (A353719 (3 * n + 1)).toNat

end

end A372355.P1140943078766994112

/-! ## A372355.P13949066854785153016

`xor(A002487(2^(n+1)), A372285(n+1))`
-/

namespace A372355.P13949066854785153016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A002487 (2 ^ (n + 1))) (A372285 (n + 1))

end

end A372355.P13949066854785153016

/-! ## A372355.P9266972400429311644

`xor(A185118(A100315(n+1)), A372285(n+1))`
-/

namespace A372355.P9266972400429311644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A185118 (A100315 (n + 1)).toNat) (A372285 (n + 1))

end

end A372355.P9266972400429311644

/-! ## A372355.P9881538238169866922

`xor(A173584(A007318(3*n)), A372285(n+1))`
-/

namespace A372355.P9881538238169866922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A173584 (A007318 (3 * n)).toNat) (A372285 (n + 1))

end

end A372355.P9881538238169866922

/-! ## A372355.P13943622417611743146

`xor(A212793(A000108(n)), A372285(n+1))`
-/

namespace A372355.P13943622417611743146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A212793 (A000108 n).toNat) (A372285 (n + 1))

end

end A372355.P13943622417611743146

/-!
# A372356: Array read by upward antidiagonals: A(n, k) = A372354(1+n,k)-A372354(n,k), n,k >= 1.

The programs for A372356, there is no canonical definition to state claims against.
-/

/-! ## A372356.P18425236917700628976

`A372354(comp[∑[n]])-A372354(n+1)`
-/

namespace A372356.P18425236917700628976
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372354 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n) - A372354 (n + 1)

end

end A372356.P18425236917700628976

/-!
# A372358: a(n) = n XOR A086893(1+A000523(n)), where XOR is a bitwise-XOR, A003987.

The programs for A372358, the canonical program `A372358.P2222053546592064582` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372358 has offset 1).

The definition of A372358 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A372358.P2222053546592064582

`xor(n+1, A086893(1+A000523(n+1)))`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A372358

/-- `xor(n+1, A086893(1+A000523(n+1)))` -/
def P2222053546592064582.Spec : Prop :=
  ∀ n, P2222053546592064582.a n = A372358 (n + 1)

theorem P2222053546592064582.correct : P2222053546592064582.Spec := by
  intro n
  simp only [A372358, Nat.add_sub_cancel]

end A372358

/-! ## A372358.P5287285575512087605

`A035327(A258996(1+n))`
-/

namespace A372358.P5287285575512087605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035327 (A258996 (1 + n)).toNat

end

end A372358.P5287285575512087605

namespace A372358

/-- `A035327(A258996(1+n))` -/
def P5287285575512087605.Spec : Prop :=
  ∀ n, P5287285575512087605.a n = A372358 (n + 1)

end A372358

/-! ## A372358.P9807263440352392630

`A053645(A332769(n+1))`
-/

namespace A372358.P9807263440352392630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053645 (A332769 (n + 1)).toNat

end

end A372358.P9807263440352392630

namespace A372358

/-- `A053645(A332769(n+1))` -/
def P9807263440352392630.Spec : Prop :=
  ∀ n, P9807263440352392630.a n = A372358 (n + 1)

end A372358

/-! ## A372358.P6605629923301969608

`A080079(A258996(n+1))-1`
-/

namespace A372358.P6605629923301969608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080079 (A258996 (n + 1)).toNat - 1

end

end A372358.P6605629923301969608

namespace A372358

/-- `A080079(A258996(n+1))-1` -/
def P6605629923301969608.Spec : Prop :=
  ∀ n, P6605629923301969608.a n = A372358 (n + 1)

end A372358

/-! ## A372358.P6063849346922670562

`and(A092323(n+1), A332769(n+1))`
-/

namespace A372358.P6063849346922670562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A092323 (n + 1)) (A332769 (n + 1))

end

end A372358.P6063849346922670562

namespace A372358

/-- `and(A092323(n+1), A332769(n+1))` -/
def P6063849346922670562.Spec : Prop :=
  ∀ n, P6063849346922670562.a n = A372358 (n + 1)

end A372358

/-! ## A372358.P2565539436223436969

`A164089(2*A332769(n+1))`
-/

namespace A372358.P2565539436223436969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164089 (2 * A332769 (n + 1)).toNat

end

end A372358.P2565539436223436969

namespace A372358

/-- `A164089(2*A332769(n+1))` -/
def P2565539436223436969.Spec : Prop :=
  ∀ n, P2565539436223436969.a n = A372358 (n + 1)

end A372358

/-! ## A372358.P15177225807119456283

`and(A070198(n), A332769(n+1))`
-/

namespace A372358.P15177225807119456283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A070198 n) (A332769 (n + 1))

end

end A372358.P15177225807119456283

namespace A372358

/-- `and(A070198(n), A332769(n+1))` -/
def P15177225807119456283.Spec : Prop :=
  ∀ n, P15177225807119456283.a n = A372358 (n + 1)

end A372358

/-!
# A372360: Array read by upward antidiagonals: A(n, k) = A000120(A372361(n, k)), n,k >= 1; Binary weights of terms of arrays A372359 and A372361.

The programs for A372360, there is no canonical definition to state claims against.
-/

/-! ## A372360.P15884770556241032086

`A000120(A372358(A372283(n+1)))`
-/

namespace A372360.P15884770556241032086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A372358 (A372283 (n + 1)).toNat).toNat

end

end A372360.P15884770556241032086

/-! ## A372360.P1277699880227769369

`A000120(A372361(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A372360.P1277699880227769369
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A372361 (n + 1)).toNat

end

end A372360.P1277699880227769369

/-! ## A372360.P18251377355678334131

`A000120(A372361(C(col(n)+1+row(n)-col(n)+1-1, 2)+col(n)+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A372360.P18251377355678334131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A372361 (Nat.choose ((SequenceMachineLib.triCol n + 1 : ℤ) + ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1) - 1).toNat 2 + (SequenceMachineLib.triCol n + 1))).toNat

end

end A372360.P18251377355678334131

/-! ## A372360.P11691320496331043580

`A000120(A372361(C(row(n)-col(n)+1+col(n)+1-1, 2)+col(n)+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A372360.P11691320496331043580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A372361 (Nat.choose ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1 + (SequenceMachineLib.triCol n + 1 : ℤ) - 1).toNat 2 + (SequenceMachineLib.triCol n + 1))).toNat

end

end A372360.P11691320496331043580

/-! ## A372360.P4960693773242830290

`A000120(A372359(n+1))`
-/

namespace A372360.P4960693773242830290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A372359 (n + 1)).toNat

end

end A372360.P4960693773242830290

/-! ## A372360.P17599473933958680380

`A333632(2*A372361(n+1))`
-/

namespace A372360.P17599473933958680380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333632 (2 * A372361 (n + 1)).toNat

end

end A372360.P17599473933958680380

/-! ## A372360.P9319814580526344745

`∑{p}[A372361(n+1), A233867(#)]`
-/

namespace A372360.P9319814580526344745
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372361 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A233867 p

end

end A372360.P9319814580526344745

/-! ## A372360.P697501223007577422

`A302790(2^A372361(n+1))`
-/

namespace A372360.P697501223007577422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302790 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A372361 (n + 1) : ℤ))).toNat

end

end A372360.P697501223007577422

/-!
# A372361: Array read by upward antidiagonals: A(n, k) = A372358(A372283(n, k)), n,k >= 1.

The programs for A372361, there is no canonical definition to state claims against.
-/

/-! ## A372361.P10370088636302246769

`A372358(A372283(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A372361.P10370088636302246769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372358 (A372283 (n + 1)).toNat

end

end A372361.P10370088636302246769

/-! ## A372361.P17947063187793751993

`A372358(A372283(C(col(n)+1+row(n)-col(n)+1-1, 2)+col(n)+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A372361.P17947063187793751993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372358 (A372283 (Nat.choose ((SequenceMachineLib.triCol n + 1 : ℤ) + ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1) - 1).toNat 2 + (SequenceMachineLib.triCol n + 1))).toNat

end

end A372361.P17947063187793751993

/-! ## A372361.P9284880260980017140

`A372358(A372283(C(row(n)-col(n)+1+col(n)+1-1, 2)+col(n)+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A372361.P9284880260980017140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372358 (A372283 (Nat.choose ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1 + (SequenceMachineLib.triCol n + 1 : ℤ) - 1).toNat 2 + (SequenceMachineLib.triCol n + 1))).toNat

end

end A372361.P9284880260980017140

/-!
# A372362: a(n) is the 2-adic valuation of 1 + 3*{the n-th iterate of 27 with Reduced Collatz-function R}.

The programs for A372362, the canonical program `A372362.P13680712141190482996` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372362 has offset 0).

The definition of A372362 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A372443, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A372362.P13680712141190482996

`A371093(A372443(n))`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A372362

/-- `A371093(A372443(n))` -/
def P13680712141190482996.Spec : Prop :=
  ∀ n, P13680712141190482996.a n = A372362 n

theorem P13680712141190482996.correct : P13680712141190482996.Spec := by
  intro n
  simp only [A372362]

end A372362

/-!
# A372368: a(1) = 1. Thereafter, if A007947(a(n-1)) is a term in A002110, a(n) is the smallest prime not already in the sequence. Otherwise a(n) is the smallest novel multiple of p, the greatest prime < g = gpf(a(n-1)).

The programs for A372368, there is no canonical definition to state claims against.
-/

/-! ## A372368.P10377726916763446144

`A376865(n+1)+A000007(A027642(n))`
-/

namespace A372368.P10377726916763446144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376865 (n + 1) + A000007 (A027642 n).toNat

end

end A372368.P10377726916763446144

/-! ## A372368.P9346161512970344338

`A376865(n+1)+A073490(A000978(n+1))`
-/

namespace A372368.P9346161512970344338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376865 (n + 1) + A073490 (A000978 (n + 1)).toNat

end

end A372368.P9346161512970344338

/-! ## A372368.P13924424059457730372

`A376865(n+1)+A000007(A284921(n+1))`
-/

namespace A372368.P13924424059457730372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376865 (n + 1) + A000007 (A284921 (n + 1)).toNat

end

end A372368.P13924424059457730372

/-! ## A372368.P6359354085642548105

`A376865(n+1)+A010051(A232515(n+3))`
-/

namespace A372368.P6359354085642548105
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376865 (n + 1) + A010051 (A232515 (n + 3)).toNat

end

end A372368.P6359354085642548105

/-! ## A372368.P5312479758784663217

`and(A359085(n+1), A376865(n+1))`
-/

namespace A372368.P5312479758784663217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A359085 (n + 1)) (A376865 (n + 1))

end

end A372368.P5312479758784663217

/-!
# A372369: Coefficient of x^n in the expansion of ( (1+x+x^2)^3 / (1+x) )^n.

The programs for A372369, the canonical program `A372369.P18384080918176260500` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372369 has offset 0).

The definition of A372369 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A372369.P18384080918176260500

`∑{#}[floor(n/2), C(3*n, #)*C(2*n-#, n-2*#)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A372369

/-- `∑{#}[floor(n/2), C(3*n, #)*C(2*n-#, n-2*#)]` -/
def P18384080918176260500.Spec : Prop :=
  ∀ n, (P18384080918176260500.a n : ℤ) = A372369 n

theorem P18384080918176260500.correct : P18384080918176260500.Spec := by
  intro n
  simp only [A372369]

end A372369

/-! ## A372369.P17999636536340320818

`A359489(n)-A304081(A162650(n))`
-/

namespace A372369.P17999636536340320818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359489 n - A304081 (A162650 n).toNat

end

end A372369.P17999636536340320818

namespace A372369

/-- `A359489(n)-A304081(A162650(n))` -/
def P17999636536340320818.Spec : Prop :=
  ∀ n, P17999636536340320818.a n = A372369 n

end A372369

/-!
# A372370: Coefficient of x^n in the expansion of ( (1+x+x^2)^2 / (1+x) )^n.

The programs for A372370, the canonical program `A372370.P12044948384782049333` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372370 has offset 0).

The definition of A372370 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A372370.P12044948384782049333

`∑{#}[floor(n/2), C(2*n, #)*C(n-#, n-2*#)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A372370

/-- `∑{#}[floor(n/2), C(2*n, #)*C(n-#, n-2*#)]` -/
def P12044948384782049333.Spec : Prop :=
  ∀ n, (P12044948384782049333.a n : ℤ) = A372370 n

theorem P12044948384782049333.correct : P12044948384782049333.Spec := by
  intro n
  simp only [A372370]

end A372370

/-! ## A372370.P8019240427234255041

`A158793(∑[4*n])`
-/

namespace A372370.P8019240427234255041
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158793 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A372370.P8019240427234255041

namespace A372370

/-- `A158793(∑[4*n])` -/
def P8019240427234255041.Spec : Prop :=
  ∀ n, P8019240427234255041.a n = A372370 n

end A372370

/-! ## A372370.P6395420785283659962

`A124279(A062728(n))`
-/

namespace A372370.P6395420785283659962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124279 (A062728 n).toNat

end

end A372370.P6395420785283659962

namespace A372370

/-- `A124279(A062728(n))` -/
def P6395420785283659962.Spec : Prop :=
  ∀ n, P6395420785283659962.a n = A372370 n

end A372370

/-! ## A372370.P1752145945939835392

`A124445(A062725(n))`
-/

namespace A372370.P1752145945939835392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124445 (A062725 n).toNat

end

end A372370.P1752145945939835392

namespace A372370

/-- `A124445(A062725(n))` -/
def P1752145945939835392.Spec : Prop :=
  ∀ n, P1752145945939835392.a n = A372370 n

end A372370

/-!
# A372371: Coefficient of x^n in the expansion of ( (1+x+x^3)^2 / (1+x) )^n.

The programs for A372371, the canonical program `A372371.P12114530678209740076` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372371 has offset 0).

The definition of A372371 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A372371.P12114530678209740076

`∑{#}[floor(n/3), C(2*n, #)*C(n-#, n-3*#)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A372371

/-- `∑{#}[floor(n/3), C(2*n, #)*C(n-#, n-3*#)]` -/
def P12114530678209740076.Spec : Prop :=
  ∀ n, (P12114530678209740076.a n : ℤ) = A372371 n

theorem P12114530678209740076.correct : P12114530678209740076.Spec := by
  intro n
  simp only [A372371]

end A372371

/-! ## A372371.P12233903796201938899

`A113246(A084214(n))`
-/

namespace A372371.P12233903796201938899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113246 (A084214 n).toNat

end

end A372371.P12233903796201938899

namespace A372371

/-- `A113246(A084214(n))` -/
def P12233903796201938899.Spec : Prop :=
  ∀ n, P12233903796201938899.a n = A372371 n

end A372371

/-! ## A372371.P8724654184380098864

`A331425(A056364(n))`
-/

namespace A372371.P8724654184380098864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331425 (A056364 n).toNat

end

end A372371.P8724654184380098864

namespace A372371

/-- `A331425(A056364(n))` -/
def P8724654184380098864.Spec : Prop :=
  ∀ n, P8724654184380098864.a n = A372371 n

end A372371

/-!
# A372372: Coefficient of x^n in the expansion of ( (1+x+x^3)^3 / (1+x) )^n.

The programs for A372372, the canonical program `A372372.P6494095023435182947` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372372 has offset 0).

The definition of A372372 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A372372.P6494095023435182947

`∑{#}[floor(n/3), C(3*n, #)*C(2*n-#, n-3*#)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A372372

/-- `∑{#}[floor(n/3), C(3*n, #)*C(2*n-#, n-3*#)]` -/
def P6494095023435182947.Spec : Prop :=
  ∀ n, (P6494095023435182947.a n : ℤ) = A372372 n

theorem P6494095023435182947.correct : P6494095023435182947.Spec := by
  intro n
  simp only [A372372]

end A372372

/-! ## A372372.P6190600220281953133

`A060715(A090012(n+1))-A282132(n+1)`
-/

namespace A372372.P6190600220281953133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060715 (A090012 (n + 1)).toNat - A282132 (n + 1)

end

end A372372.P6190600220281953133

namespace A372372

/-- `A060715(A090012(n+1))-A282132(n+1)` -/
def P6190600220281953133.Spec : Prop :=
  ∀ n, P6190600220281953133.a n = A372372 n

end A372372

/-!
# A372373: Coefficient of x^n in the expansion of ( (1+x+x^3)^3 / (1+x)^2 )^n.

The programs for A372373, the canonical program `A372373.P3652956366443513645` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372373 has offset 0).

The definition of A372373 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A372373.P3652956366443513645

`∑{#}[floor(n/3), C(3*n, #)*C(n-#, n-3*#)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A372373

/-- `∑{#}[floor(n/3), C(3*n, #)*C(n-#, n-3*#)]` -/
def P3652956366443513645.Spec : Prop :=
  ∀ n, (P3652956366443513645.a n : ℤ) = A372373 n

theorem P3652956366443513645.correct : P3652956366443513645.Spec := by
  intro n
  simp only [A372373]

end A372373

/-!
# A372374: Coefficient of x^n in the expansion of (1+x+x^3)^(3*n).

The programs for A372374, the canonical program `A372374.P13601648482994896735` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372374 has offset 0).

The definition of A372374 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A372374.P13601648482994896735

`∑{#}[floor(n/3), C(3*n, #)*C(3*n-#, n-3*#)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A372374

/-- `∑{#}[floor(n/3), C(3*n, #)*C(3*n-#, n-3*#)]` -/
def P13601648482994896735.Spec : Prop :=
  ∀ n, (P13601648482994896735.a n : ℤ) = A372374 n

theorem P13601648482994896735.correct : P13601648482994896735.Spec := by
  intro n
  simp only [A372374]

end A372374

/-! ## A372374.P13556813672442637733

`A038717(A022284(n))`
-/

namespace A372374.P13556813672442637733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038717 (A022284 n).toNat

end

end A372374.P13556813672442637733

namespace A372374

/-- `A038717(A022284(n))` -/
def P13556813672442637733.Spec : Prop :=
  ∀ n, P13556813672442637733.a n = A372374 n

end A372374

/-!
# A372375: Expansion of (1/x) * Series_Reversion( x * (1+x) / (1+x+x^3)^2 ).

The programs for A372375, the canonical program `A372375.P10169529732082791357` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372375 has offset 0).

The definition of A372375 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A372375.P10169529732082791357

`1/(n+1)*∑{#}[floor(n/3), C(2*n+2, #)*C(n-#+1, n-3*#)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A372375

/-- `1/(n+1)*∑{#}[floor(n/3), C(2*n+2, #)*C(n-#+1, n-3*#)]` -/
def P10169529732082791357.Spec : Prop :=
  ∀ n, P10169529732082791357.a n = (A372375 n : ℚ)

end A372375

/-! ## A372375.P1760397664883805838

`A189302(A007476(n))`
-/

namespace A372375.P1760397664883805838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189302 (A007476 n).toNat

end

end A372375.P1760397664883805838

namespace A372375

/-- `A189302(A007476(n))` -/
def P1760397664883805838.Spec : Prop :=
  ∀ n, P1760397664883805838.a n = A372375 n

end A372375

/-!
# A372376: Expansion of (1/x) * Series_Reversion( x * (1+x) / (1+x+x^3)^3 ).

The programs for A372376, the canonical program `A372376.P7034470176086375497` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372376 has offset 0).

The definition of A372376 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A372376.P7034470176086375497

`1/(n+1)*∑{#}[floor(n/3), C(3*n+3, #)*C(2*n-#+2, n-3*#)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A372376

/-- `1/(n+1)*∑{#}[floor(n/3), C(3*n+3, #)*C(2*n-#+2, n-3*#)]` -/
def P7034470176086375497.Spec : Prop :=
  ∀ n, P7034470176086375497.a n = (A372376 n : ℚ)

end A372376

/-! ## A372376.P14786019643297699137

`A306904(A151105(n))`
-/

namespace A372376.P14786019643297699137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306904 (A151105 n).toNat

end

end A372376.P14786019643297699137

namespace A372376

/-- `A306904(A151105(n))` -/
def P14786019643297699137.Spec : Prop :=
  ∀ n, P14786019643297699137.a n = A372376 n

end A372376

/-! ## A372376.P7577811148368919412

`A008619(∑[row(A399447(3*n+1))])`
-/

namespace A372376.P7577811148368919412
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (A399447 (3 * n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A372376.P7577811148368919412

namespace A372376

/-- `A008619(∑[row(A399447(3*n+1))])` -/
def P7577811148368919412.Spec : Prop :=
  ∀ n, P7577811148368919412.a n = A372376 n

end A372376

/-!
# A372377: Expansion of (1/x) * Series_Reversion( x * (1+x)^2 / (1+x+x^3)^3 ).

The programs for A372377, the canonical program `A372377.P15168426178429179896` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372377 has offset 0).

The definition of A372377 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A372377.P15168426178429179896

`1/(n+1)*∑{#}[floor(n/3), C(3*n+3, #)*C(n-#+1, n-3*#)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A372377

/-- `1/(n+1)*∑{#}[floor(n/3), C(3*n+3, #)*C(n-#+1, n-3*#)]` -/
def P15168426178429179896.Spec : Prop :=
  ∀ n, P15168426178429179896.a n = (A372377 n : ℚ)

end A372377

/-!
# A372378: Expansion of (1/x) * Series_Reversion( x / (1+x+x^3)^3 ).

The programs for A372378, the canonical program `A372378.P15142641410407971557` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372378 has offset 0).

The definition of A372378 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A372378.P15142641410407971557

`1/(n+1)*∑{#}[floor(n/3), C(3*n+3, #)*C(3*n-#+3, n-3*#)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A372378

/-- `1/(n+1)*∑{#}[floor(n/3), C(3*n+3, #)*C(3*n-#+3, n-3*#)]` -/
def P15142641410407971557.Spec : Prop :=
  ∀ n, P15142641410407971557.a n = (A372378 n : ℚ)

end A372378

/-! ## A372378.P16123594590804503106

`A036997(A002893(n))+A006077(n)`
-/

namespace A372378.P16123594590804503106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036997 (A002893 n).toNat + A006077 n

end

end A372378.P16123594590804503106

namespace A372378

/-- `A036997(A002893(n))+A006077(n)` -/
def P16123594590804503106.Spec : Prop :=
  ∀ n, P16123594590804503106.a n = A372378 n

end A372378

/-!
# A372379: The largest divisor of n whose number of divisors is a power of 2.

The programs for A372379, there is no canonical definition to state claims against.
-/

/-! ## A372379.P4312195023265212102

`A372329((n+1)/∏{p}[n+1, #^val(n+1, #²)])`
-/

namespace A372379.P4312195023265212102
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372329 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p ^ SequenceMachineLib.valuation (n + 1) (p ^ 2) : ℕ) : ℚ))).toNat

end

end A372379.P4312195023265212102

/-! ## A372379.P12555929962237716616

`A331738(A053143(n+1))`
-/

namespace A372379.P12555929962237716616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331738 (A053143 (n + 1)).toNat

end

end A372379.P12555929962237716616

/-! ## A372379.P12340916069965769592

`A331738(A064549(n+1))*A331738(n+1)`
-/

namespace A372379.P12340916069965769592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331738 (A064549 (n + 1)).toNat * A331738 (n + 1)

end

end A372379.P12340916069965769592

/-! ## A372379.P16607132936587191321

`A356191(A053166((n+1)²))`
-/

namespace A372379.P16607132936587191321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356191 (A053166 ((n + 1) ^ 2)).toNat

end

end A372379.P16607132936587191321

/-! ## A372379.P11621364623258484863

`A102631(A019555(A019554(n+1)²))`
-/

namespace A372379.P11621364623258484863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102631 (A019555 (A019554 (n + 1) ^ 2).toNat).toNat

end

end A372379.P11621364623258484863

/-! ## A372379.P1416332840049116912

`A019554(A159253(A019554(n+1)²))`
-/

namespace A372379.P1416332840049116912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019554 (A159253 (A019554 (n + 1) ^ 2).toNat).toNat

end

end A372379.P1416332840049116912

/-! ## A372379.P16430541177191863815

`A350390(A353897((n+1)*A401425(n+1)))`
-/

namespace A372379.P16430541177191863815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350390 (A353897 ((n + 1 : ℤ) * A401425 (n + 1)).toNat).toNat

end

end A372379.P16430541177191863815

/-!
# A372380: The number of divisors of n that are numbers whose number of divisors is a power of 2.

The programs for A372380, the canonical program `A372380.P6140724310008324875` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372380 has offset 1).

The definition of A372380 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A372380.P3069555353274786340

`∏{e}[n+1, ceil(log2(#+2))]`
-/

namespace A372380.P3069555353274786340
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), ⌈Real.logb 2 (Nat.factorization (f1 n) p + 2 : ℝ)⌉

end

end A372380.P3069555353274786340

namespace A372380

/-- `∏{e}[n+1, ceil(log2(#+2))]` -/
def P3069555353274786340.Spec : Prop :=
  ∀ n, P3069555353274786340.a n = A372380 (n + 1)

end A372380

/-! ## A372380.P6140724310008324875

`∑{d}[1+n, A359473(#)]`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A372380

/-- `∑{d}[1+n, A359473(#)]` -/
def P6140724310008324875.Spec : Prop :=
  ∀ n, P6140724310008324875.a n = A372380 (n + 1)

theorem P6140724310008324875.correct : P6140724310008324875.Spec := by
  intro n
  simp only [A372380, Nat.add_sub_cancel]

end A372380

/-! ## A372380.P17769774434485107620

`A392628(A372379(1+n))`
-/

namespace A372380.P17769774434485107620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392628 (A372379 (1 + n)).toNat

end

end A372380.P17769774434485107620

namespace A372380

/-- `A392628(A372379(1+n))` -/
def P17769774434485107620.Spec : Prop :=
  ∀ n, P17769774434485107620.a n = A372380 (n + 1)

end A372380

/-! ## A372380.P16552745110826101432

`and(A380922(n+1), A381707(n+1))`
-/

namespace A372380.P16552745110826101432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A380922 (n + 1)) (A381707 (n + 1))

end

end A372380.P16552745110826101432

namespace A372380

/-- `and(A380922(n+1), A381707(n+1))` -/
def P16552745110826101432.Spec : Prop :=
  ∀ n, P16552745110826101432.a n = A372380 (n + 1)

end A372380

/-! ## A372380.P11006937590277082453

`gcd(A380922(n+1), A402104(n))`
-/

namespace A372380.P11006937590277082453
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A380922 (n + 1)) (A402104 n)

end

end A372380.P11006937590277082453

namespace A372380

/-- `gcd(A380922(n+1), A402104(n))` -/
def P11006937590277082453.Spec : Prop :=
  ∀ n, (P11006937590277082453.a n : ℤ) = A372380 (n + 1)

end A372380

/-! ## A372380.P15026625244353359271

`and(A086827(n+1), A380922(n+1))`
-/

namespace A372380.P15026625244353359271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A086827 (n + 1)) (A380922 (n + 1))

end

end A372380.P15026625244353359271

namespace A372380

/-- `and(A086827(n+1), A380922(n+1))` -/
def P15026625244353359271.Spec : Prop :=
  ∀ n, P15026625244353359271.a n = A372380 (n + 1)

end A372380

/-! ## A372380.P1196826295293751060

`A365488(∏{p}[n+1, gcd(n+1, #^3)]*∏{p}[n+1, #])`
-/

namespace A372380.P1196826295293751060
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365488 ((∏ p ∈ Nat.primeFactors (f1 n), Nat.gcd (n + 1) (p ^ 3)) * (∏ p ∈ Nat.primeFactors (f2 n), p))

end

end A372380.P1196826295293751060

namespace A372380

/-- `A365488(∏{p}[n+1, gcd(n+1, #^3)]*∏{p}[n+1, #])` -/
def P1196826295293751060.Spec : Prop :=
  ∀ n, P1196826295293751060.a n = A372380 (n + 1)

end A372380

/-! ## A372380.P319186064488249555

`A061389(A053143(n+1))`
-/

namespace A372380.P319186064488249555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061389 (A053143 (n + 1)).toNat

end

end A372380.P319186064488249555

namespace A372380

/-- `A061389(A053143(n+1))` -/
def P319186064488249555.Spec : Prop :=
  ∀ n, P319186064488249555.a n = A372380 (n + 1)

end A372380

/-! ## A372380.P17529750911459339488

`A383292(A197863(n+1))`
-/

namespace A372380.P17529750911459339488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383292 (A197863 (n + 1)).toNat

end

end A372380.P17529750911459339488

namespace A372380

/-- `A383292(A197863(n+1))` -/
def P17529750911459339488.Spec : Prop :=
  ∀ n, P17529750911459339488.a n = A372380 (n + 1)

end A372380

/-! ## A372380.P8395578828717748834

`A380922(A372379(n+1)²)`
-/

namespace A372380.P8395578828717748834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380922 (A372379 (n + 1) ^ 2).toNat

end

end A372380.P8395578828717748834

namespace A372380

/-- `A380922(A372379(n+1)²)` -/
def P8395578828717748834.Spec : Prop :=
  ∀ n, P8395578828717748834.a n = A372380 (n + 1)

end A372380

/-! ## A372380.P9336482361927128470

`A392451(A372379(n+1)²)`
-/

namespace A372380.P9336482361927128470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392451 (A372379 (n + 1) ^ 2).toNat

end

end A372380.P9336482361927128470

namespace A372380

/-- `A392451(A372379(n+1)²)` -/
def P9336482361927128470.Spec : Prop :=
  ∀ n, P9336482361927128470.a n = A372380 (n + 1)

end A372380

/-! ## A372380.P8783938148294537752

`A000005(A019555(A019554(n+1)²))`
-/

namespace A372380.P8783938148294537752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A019555 (A019554 (n + 1) ^ 2).toNat).toNat

end

end A372380.P8783938148294537752

namespace A372380

/-- `A000005(A019555(A019554(n+1)²))` -/
def P8783938148294537752.Spec : Prop :=
  ∀ n, P8783938148294537752.a n = A372380 (n + 1)

end A372380

/-!
# A372381: The number of divisors of the largest divisor of n whose number of divisors is a power of 2.

The programs for A372381, the canonical program `A372381.P1668282448866850440` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372381 has offset 1).

The definition of A372381 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A372381.P13615600941217018830

`A000005(A372379(n+1))`
-/

namespace A372381.P13615600941217018830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A372379 (n + 1)).toNat

end

end A372381.P13615600941217018830

namespace A372381

/-- `A000005(A372379(n+1))` -/
def P13615600941217018830.Spec : Prop :=
  ∀ n, P13615600941217018830.a n = A372381 (n + 1)

end A372381

/-! ## A372381.P10324721631903298927

`A037445(A372379(n+1))`
-/

namespace A372381.P10324721631903298927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037445 (A372379 (n + 1)).toNat

end

end A372381.P10324721631903298927

namespace A372381

/-- `A037445(A372379(n+1))` -/
def P10324721631903298927.Spec : Prop :=
  ∀ n, P10324721631903298927.a n = A372381 (n + 1)

end A372381

/-! ## A372381.P2603033746850954539

`2^A401241(n+1)`
-/

namespace A372381.P2603033746850954539
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A401241 (n + 1) : ℤ)

end

end A372381.P2603033746850954539

namespace A372381

/-- `2^A401241(n+1)` -/
def P2603033746850954539.Spec : Prop :=
  ∀ n, P2603033746850954539.a n = (A372381 (n + 1) : ℚ)

end A372381

/-! ## A372381.P12384827623739232756

`2^val(A253139(1+n), 2)`
-/

namespace A372381.P12384827623739232756
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ SequenceMachineLib.valuation (A253139 (1 + n)).toNat 2

end

end A372381.P12384827623739232756

namespace A372381

/-- `2^val(A253139(1+n), 2)` -/
def P12384827623739232756.Spec : Prop :=
  ∀ n, (P12384827623739232756.a n : ℤ) = A372381 (n + 1)

end A372381

/-! ## A372381.P1668282448866850440

`∏{e}[1+n, A053644(#+1)]`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A372381

/-- `∏{e}[1+n, A053644(#+1)]` -/
def P1668282448866850440.Spec : Prop :=
  ∀ n, P1668282448866850440.a n = A372381 (n + 1)

theorem P1668282448866850440.correct : P1668282448866850440.Spec := by
  intro n
  simp only [A372381, Nat.add_sub_cancel]

end A372381

/-! ## A372381.P8396808601979421468

`A000079(val(A253139(n+1), 2))`
-/

namespace A372381.P8396808601979421468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (SequenceMachineLib.valuation (A253139 (n + 1)).toNat 2)

end

end A372381.P8396808601979421468

namespace A372381

/-- `A000079(val(A253139(n+1), 2))` -/
def P8396808601979421468.Spec : Prop :=
  ∀ n, P8396808601979421468.a n = A372381 (n + 1)

end A372381

/-! ## A372381.P8796760995223957236

`A365402(A372379(2*n+1-n))`
-/

namespace A372381.P8796760995223957236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365402 (A372379 (2 * n + 1 - n)).toNat

end

end A372381.P8796760995223957236

namespace A372381

/-- `A365402(A372379(2*n+1-n))` -/
def P8796760995223957236.Spec : Prop :=
  ∀ n, P8796760995223957236.a n = A372381 (n + 1)

end A372381

/-! ## A372381.P8410355180805732797

`A006519(A265392(n+1))`
-/

namespace A372381.P8410355180805732797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006519 (A265392 (n + 1)).toNat

end

end A372381.P8410355180805732797

namespace A372381

/-- `A006519(A265392(n+1))` -/
def P8410355180805732797.Spec : Prop :=
  ∀ n, P8410355180805732797.a n = A372381 (n + 1)

end A372381

/-! ## A372381.P17359635736935609375

`gcd(A000079(n), A253139(n+1))`
-/

namespace A372381.P17359635736935609375
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000079 n) (A253139 (n + 1))

end

end A372381.P17359635736935609375

namespace A372381

/-- `gcd(A000079(n), A253139(n+1))` -/
def P17359635736935609375.Spec : Prop :=
  ∀ n, (P17359635736935609375.a n : ℤ) = A372381 (n + 1)

end A372381

/-! ## A372381.P7864418312147056382

`gcd(A005015(n), A265392(n+1))`
-/

namespace A372381.P7864418312147056382
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A005015 n) (A265392 (n + 1))

end

end A372381.P7864418312147056382

namespace A372381

/-- `gcd(A005015(n), A265392(n+1))` -/
def P7864418312147056382.Spec : Prop :=
  ∀ n, (P7864418312147056382.a n : ℤ) = A372381 (n + 1)

end A372381

/-! ## A372381.P10992893128268067399

`gcd(A265392(n+1)+A067068(n+1), A067068(n+1))`
-/

namespace A372381.P10992893128268067399
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A265392 (n + 1) + A067068 (n + 1)) (A067068 (n + 1))

end

end A372381.P10992893128268067399

namespace A372381

/-- `gcd(A265392(n+1)+A067068(n+1), A067068(n+1))` -/
def P10992893128268067399.Spec : Prop :=
  ∀ n, (P10992893128268067399.a n : ℤ) = A372381 (n + 1)

end A372381

/-! ## A372381.P14898017436678243451

`gcd(A265392(n+1)+A162562(n), A162562(n))`
-/

namespace A372381.P14898017436678243451
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A265392 (n + 1) + A162562 n) (A162562 n)

end

end A372381.P14898017436678243451

namespace A372381

/-- `gcd(A265392(n+1)+A162562(n), A162562(n))` -/
def P14898017436678243451.Spec : Prop :=
  ∀ n, (P14898017436678243451.a n : ℤ) = A372381 (n + 1)

end A372381

/-! ## A372381.P1140166592938399596

`gcd(A004171(n), A265392(n+1))`
-/

namespace A372381.P1140166592938399596
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A004171 n) (A265392 (n + 1))

end

end A372381.P1140166592938399596

namespace A372381

/-- `gcd(A004171(n), A265392(n+1))` -/
def P1140166592938399596.Spec : Prop :=
  ∀ n, (P1140166592938399596.a n : ℤ) = A372381 (n + 1)

end A372381

/-! ## A372381.P9109325991820629888

`A307848((n+1)²)`
-/

namespace A372381.P9109325991820629888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307848 ((n + 1) ^ 2)

end

end A372381.P9109325991820629888

namespace A372381

/-- `A307848((n+1)²)` -/
def P9109325991820629888.Spec : Prop :=
  ∀ n, P9109325991820629888.a n = A372381 (n + 1)

end A372381

/-! ## A372381.P17130788343714164032

`A049419(A350390(n+1)²)`
-/

namespace A372381.P17130788343714164032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049419 (A350390 (n + 1) ^ 2).toNat

end

end A372381.P17130788343714164032

namespace A372381

/-- `A049419(A350390(n+1)²)` -/
def P17130788343714164032.Spec : Prop :=
  ∀ n, P17130788343714164032.a n = A372381 (n + 1)

end A372381

/-! ## A372381.P4901270980569455253

`A278908(A365683(n+1)²)`
-/

namespace A372381.P4901270980569455253
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278908 (A365683 (n + 1) ^ 2).toNat

end

end A372381.P4901270980569455253

namespace A372381

/-- `A278908(A365683(n+1)²)` -/
def P4901270980569455253.Spec : Prop :=
  ∀ n, P4901270980569455253.a n = A372381 (n + 1)

end A372381

/-! ## A372381.P4369306006970573067

`A322483(A372379(n+1)²)`
-/

namespace A372381.P4369306006970573067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322483 (A372379 (n + 1) ^ 2).toNat

end

end A372381.P4369306006970573067

namespace A372381

/-- `A322483(A372379(n+1)²)` -/
def P4369306006970573067.Spec : Prop :=
  ∀ n, P4369306006970573067.a n = A372381 (n + 1)

end A372381

/-! ## A372381.P4223288706900012247

`A358260((n+1)*A338782(n+1))`
-/

namespace A372381.P4223288706900012247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358260 ((n + 1 : ℤ) * A338782 (n + 1)).toNat

end

end A372381.P4223288706900012247

namespace A372381

/-- `A358260((n+1)*A338782(n+1))` -/
def P4223288706900012247.Spec : Prop :=
  ∀ n, P4223288706900012247.a n = A372381 (n + 1)

end A372381

/-!
# A372382: Coefficient of x^n in the expansion of ( (1+x+x^2)^4 / (1+x)^3 )^n.

The programs for A372382, the canonical program `A372382.P10639513159559657102` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372382 has offset 0).

The definition of A372382 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A372382.P10639513159559657102

`∑{#}[floor(n/2), C(4*n, #)*C(n-#, n-2*#)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A372382

/-- `∑{#}[floor(n/2), C(4*n, #)*C(n-#, n-2*#)]` -/
def P10639513159559657102.Spec : Prop :=
  ∀ n, (P10639513159559657102.a n : ℤ) = A372382 n

theorem P10639513159559657102.correct : P10639513159559657102.Spec := by
  intro n
  simp only [A372382]

end A372382

/-! ## A372382.P9174341234841768441

`A158793(A139277(n))`
-/

namespace A372382.P9174341234841768441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158793 (A139277 n).toNat

end

end A372382.P9174341234841768441

namespace A372382

/-- `A158793(A139277(n))` -/
def P9174341234841768441.Spec : Prop :=
  ∀ n, P9174341234841768441.a n = A372382 n

end A372382

/-! ## A372382.P1356622018833894289

`A124279(A139276(n)+A062728(n))`
-/

namespace A372382.P1356622018833894289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124279 (A139276 n + A062728 n).toNat

end

end A372382.P1356622018833894289

namespace A372382

/-- `A124279(A139276(n)+A062728(n))` -/
def P1356622018833894289.Spec : Prop :=
  ∀ n, P1356622018833894289.a n = A372382 n

end A372382

/-!
# A372383: Expansion of (1/x) * Series_Reversion( x * (1+x)^3 / (1+x+x^2)^4 ).

The programs for A372383, the canonical program `A372383.P464904435446076396` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372383 has offset 0).

The definition of A372383 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A372383.P464904435446076396

`1/(n+1)*∑{#}[floor(n/2), C(4*n+4, #)*C(n-#+1, n-2*#)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A372383

/-- `1/(n+1)*∑{#}[floor(n/2), C(4*n+4, #)*C(n-#+1, n-2*#)]` -/
def P464904435446076396.Spec : Prop :=
  ∀ n, P464904435446076396.a n = (A372383 n : ℚ)

end A372383

/-!
# A372395: Total number of acyclic orientations in all complete multipartite graphs K_lambda, where lambda ranges over all partitions of n.

The programs for A372395, there is no canonical definition to state claims against.
-/

/-! ## A372395.P10434149878666135775

`A230198(11*A005315(n))`
-/

namespace A372395.P10434149878666135775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230198 (11 * A005315 n).toNat

end

end A372395.P10434149878666135775

/-!
# A372396: Triangle T(n,k) in which row n lists in increasing order the number of acyclic orientations of complete multipartite graphs K_lambda, where lambda is a partition of n; triangle T(n,k), n>=0, k = 1..A000041(n), read by rows.

The programs for A372396, there is no canonical definition to state claims against.
-/

/-! ## A372396.P6471985013296249217

`A403244(A063008(n))`
-/

namespace A372396.P6471985013296249217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A403244 (A063008 n).toNat

end

end A372396.P6471985013296249217

/-!
# A372397: Numbers occurring exactly twice in Hofstadter G/H-like sequence H_4 (A005375).

The programs for A372397, the canonical program `A372397.P7539782668515379309` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372397 has offset 1).

The definition of A372397 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2755 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A372397.P10419881492250840888

`A194081(A194081(A194081(n+1)))`
-/

namespace A372397.P10419881492250840888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194081 (A194081 (A194081 (n + 1)).toNat).toNat

end

end A372397.P10419881492250840888

namespace A372397

/-- `A194081(A194081(A194081(n+1)))` -/
def P10419881492250840888.Spec : Prop :=
  ∀ n, P10419881492250840888.a n = A372397 (n + 1)

end A372397

/-! ## A372397.P8861534127383490769

`lt[1, A194081(n+1)-A194081(n)]`
-/

namespace A372397.P8861534127383490769
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194081 (n + 1) - A194081 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A372397.P8861534127383490769

namespace A372397

/-- `lt[1, A194081(n+1)-A194081(n)]` -/
def P8861534127383490769.Spec : Prop :=
  ∀ n, (P8861534127383490769.a n : ℤ) = A372397 (n + 1)

end A372397

/-! ## A372397.P11100330762928872963

`lt[1, runs[A005375(n)]]`
-/

namespace A372397.P11100330762928872963
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005375 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A372397.P11100330762928872963

namespace A372397

/-- `lt[1, runs[A005375(n)]]` -/
def P11100330762928872963.Spec : Prop :=
  ∀ n, (P11100330762928872963.a n : ℤ) = A372397 (n + 1)

end A372397

/-! ## A372397.P7539782668515379309

`∩[A005375(2*n+1), A005375(2*n)]`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A372397

/-- `∩[A005375(2*n+1), A005375(2*n)]` -/
def P7539782668515379309.Spec : Prop :=
  ∀ n, (P7539782668515379309.a n : ℤ) = A372397 (n + 1)

theorem P7539782668515379309.correct : P7539782668515379309.Spec := by
  intro n
  simp only [A372397, Nat.add_sub_cancel]

end A372397

/-! ## A372397.P6246044105852582356

`lt[A048718(n)%8, 1]+1`
-/

namespace A372397.P6246044105852582356
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A048718 n) 8

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A372397.P6246044105852582356

namespace A372397

/-- `lt[A048718(n)%8, 1]+1` -/
def P6246044105852582356.Spec : Prop :=
  ∀ n, (P6246044105852582356.a n : ℤ) = A372397 (n + 1)

end A372397

/-!
# A372398: Numbers occurring exactly twice in Hofstadter G/H-like sequence H_5 (A005376).

The programs for A372398, the canonical program `A372398.P16037860485214849621` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372398 has offset 1).

The definition of A372398 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2452 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A372398.P16037860485214849621

`lt[1, runs[A005376(n)]]`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A372398

/-- `lt[1, runs[A005376(n)]]` -/
def P16037860485214849621.Spec : Prop :=
  ∀ n, (P16037860485214849621.a n : ℤ) = A372398 (n + 1)

theorem P16037860485214849621.correct : P16037860485214849621.Spec := by
  intro n
  simp only [A372398, Nat.add_sub_cancel]

end A372398

/-! ## A372398.P7847074512172514851

`eq[3, A196198(runs[A005376(n)])]`
-/

namespace A372398.P7847074512172514851
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005376 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196198 (SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A372398.P7847074512172514851

namespace A372398

/-- `eq[3, A196198(runs[A005376(n)])]` -/
def P7847074512172514851.Spec : Prop :=
  ∀ n, (P7847074512172514851.a n : ℤ) = A372398 (n + 1)

end A372398

/-! ## A372398.P4074804405834299928

`eq[5, A096538(runs[A005376(n)])]`
-/

namespace A372398.P4074804405834299928
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005376 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096538 (SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A372398.P4074804405834299928

namespace A372398

/-- `eq[5, A096538(runs[A005376(n)])]` -/
def P4074804405834299928.Spec : Prop :=
  ∀ n, (P4074804405834299928.a n : ℤ) = A372398 (n + 1)

end A372398

/-! ## A372398.P7338859461803397484

`eq[5, A360989(runs[A005376(n)])]`
-/

namespace A372398.P7338859461803397484
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005376 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360989 (SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A372398.P7338859461803397484

namespace A372398

/-- `eq[5, A360989(runs[A005376(n)])]` -/
def P7338859461803397484.Spec : Prop :=
  ∀ n, (P7338859461803397484.a n : ℤ) = A372398 (n + 1)

end A372398

/-! ## A372398.P1135281220534367616

`eq[2, A323406(runs[A005376(n)]+1)]`
-/

namespace A372398.P1135281220534367616
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005376 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323406 (SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A372398.P1135281220534367616

namespace A372398

/-- `eq[2, A323406(runs[A005376(n)]+1)]` -/
def P1135281220534367616.Spec : Prop :=
  ∀ n, (P1135281220534367616.a n : ℤ) = A372398 (n + 1)

end A372398

/-! ## A372398.P5090596777604862422

`eq[4, A308345(runs[A005376(n)]+1)]`
-/

namespace A372398.P5090596777604862422
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005376 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308345 (SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A372398.P5090596777604862422

namespace A372398

/-- `eq[4, A308345(runs[A005376(n)]+1)]` -/
def P5090596777604862422.Spec : Prop :=
  ∀ n, (P5090596777604862422.a n : ℤ) = A372398 (n + 1)

end A372398

/-! ## A372398.P11384138383834303332

`eq[0, A324726(runs[A005376(n)])%2]`
-/

namespace A372398.P11384138383834303332
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005376 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A324726 (SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) n)) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A372398.P11384138383834303332

namespace A372398

/-- `eq[0, A324726(runs[A005376(n)])%2]` -/
def P11384138383834303332.Spec : Prop :=
  ∀ n, (P11384138383834303332.a n : ℤ) = A372398 (n + 1)

end A372398

