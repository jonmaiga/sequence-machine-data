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
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C031
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C044
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C048
import Seq.B000.C049
import Seq.B000.C050
import Seq.B000.C051
import Seq.B000.C053
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C013
import Seq.B001.C014
import Seq.B001.C015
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
import Seq.Opaque.C017
import Seq.Opaque.C018
import Seq.Opaque.C019
import Seq.Opaque.C020
import Seq.Opaque.C021
import Seq.Opaque.C022
import Seq.Opaque.C023
import Seq.Opaque.C024
import SequenceMachineLib.Triangle
import Tactics.keepers_merged_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A380401: Triangle read by rows: T(n,k) is the number of necklace permutations of a multiset whose multiplicities are given by the k-th partition of n in graded reflected lexicographic order.

The programs for A380401, there is no canonical definition to state claims against.
-/

/-! ## A380401.P7517751309594303296

`A318810(A334434(n))`
-/

namespace A380401.P7517751309594303296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318810 (A334434 n).toNat

end

end A380401.P7517751309594303296

/-!
# A380402: Number of proper prime powers (in A246547) that do not exceed primorial A002110(n).

The programs for A380402, there is no canonical definition to state claims against.
-/

/-! ## A380402.P10836639518798485517

`A380254(n)-(A380430(n)+1)`
-/

namespace A380402.P10836639518798485517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380254 n - (A380430 n + 1)

end

end A380402.P10836639518798485517

/-! ## A380402.P4196039810283119643

`A380404(n)-A000849(n)`
-/

namespace A380402.P4196039810283119643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380404 n - A000849 n

end

end A380402.P4196039810283119643

/-!
# A380403: Number of integers k that are neither squarefree nor prime powers (in A126706) and that do not exceed primorial A002110(n).

The programs for A380403, there is no canonical definition to state claims against.
-/

/-! ## A380403.P17404530836853981357

`A002110(n)-A380402(n)-A158341(n)-1`
-/

namespace A380403.P17404530836853981357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002110 n - A380402 n - A158341 n - 1

end

end A380403.P17404530836853981357

/-! ## A380403.P15322958424380797630

`A379771(A002110(n))`
-/

namespace A380403.P15322958424380797630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379771 (A002110 n).toNat

end

end A380403.P15322958424380797630

/-!
# A380404: Number of prime powers that do not exceed the primorial number A002110(n).

The programs for A380404, there is no canonical definition to state claims against.
-/

/-! ## A380404.P3636572584259374954

`A000849(n)+A380402(n)`
-/

namespace A380404.P3636572584259374954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000849 n + A380402 n

end

end A380404.P3636572584259374954

/-! ## A380404.P3229530311332535344

`A380402(n)+A048862(n)+n`
-/

namespace A380404.P3229530311332535344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380402 n + (A048862 n + (n : ℤ))

end

end A380404.P3229530311332535344

/-! ## A380404.P12764383739214475496

`A380402(n)+A057857(n)-A048863(n)`
-/

namespace A380404.P12764383739214475496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380402 n + (A057857 n - A048863 n)

end

end A380404.P12764383739214475496

/-!
# A380405: Squares k such that there are no primes between k and the nearest cube that is not k.

The programs for A380405, there is no canonical definition to state claims against.
-/

/-! ## A380405.P8978410421386021273

`ceil(sqrt(A380521(n+1)))²`
-/

namespace A380405.P8978410421386021273
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A380521 (n + 1) : ℝ)⌉ ^ 2

end

end A380405.P8978410421386021273

/-!
# A380406: E.g.f. satisfies A(x) = exp( 2 * x * exp(x) * A(x)^(1/2) ).

The programs for A380406, the canonical program `A380406.P14908137314699199778` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A380406 has offset 0).

The definition of A380406 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A380406.P14908137314699199778

`2*∑{#}[n, #^(n-#)*(#+2)^(#-1)*C(n, #)]`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A380406

/-- `2*∑{#}[n, #^(n-#)*(#+2)^(#-1)*C(n, #)]` -/
def P14908137314699199778.Spec : Prop :=
  ∀ n, P14908137314699199778.a n = (A380406 n : ℚ)

end A380406

/-! ## A380406.P13584608066297170315

`2^n*A273953(n)`
-/

namespace A380406.P13584608066297170315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A273953 n

end

end A380406.P13584608066297170315

namespace A380406

/-- `2^n*A273953(n)` -/
def P13584608066297170315.Spec : Prop :=
  ∀ n, P13584608066297170315.a n = A380406 n

end A380406

/-! ## A380406.P728540059997818906

`lcm(A000079(n), A273953(n))`
-/

namespace A380406.P728540059997818906
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A000079 n) (A273953 n)

end

end A380406.P728540059997818906

namespace A380406

/-- `lcm(A000079(n), A273953(n))` -/
def P728540059997818906.Spec : Prop :=
  ∀ n, (P728540059997818906.a n : ℤ) = A380406 n

end A380406

/-! ## A380406.P15852034688376461335

`A273953(n)*A296188(A000040(n+1))`
-/

namespace A380406.P15852034688376461335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273953 n * A296188 (A000040 (n + 1)).toNat

end

end A380406.P15852034688376461335

namespace A380406

/-- `A273953(n)*A296188(A000040(n+1))` -/
def P15852034688376461335.Spec : Prop :=
  ∀ n, P15852034688376461335.a n = A380406 n

end A380406

/-! ## A380406.P7793555326093299660

`A273953(n)*A300653(A361751(n+1))`
-/

namespace A380406.P7793555326093299660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273953 n * A300653 (A361751 (n + 1)).toNat

end

end A380406.P7793555326093299660

namespace A380406

/-- `A273953(n)*A300653(A361751(n+1))` -/
def P7793555326093299660.Spec : Prop :=
  ∀ n, P7793555326093299660.a n = A380406 n

end A380406

/-!
# A380407: E.g.f. satisfies A(x) = exp( 3 * x * exp(x) * A(x)^(1/3) ).

The programs for A380407, the canonical program `A380407.P16363752639277149452` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A380407 has offset 0).

The definition of A380407 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A380407.P16363752639277149452

`3*∑{#}[n, #^(n-#)*(#+3)^(#-1)*C(n, #)]`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A380407

/-- `3*∑{#}[n, #^(n-#)*(#+3)^(#-1)*C(n, #)]` -/
def P16363752639277149452.Spec : Prop :=
  ∀ n, P16363752639277149452.a n = (A380407 n : ℚ)

end A380407

/-!
# A380408: a(n) = Sum_{k>=0} floor(n/(2k)!).

The programs for A380408, there is no canonical definition to state claims against.
-/

/-! ## A380408.P8674571608807399354

`floor(n/2)+floor(n/24)+n`
-/

namespace A380408.P8674571608807399354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋ + (⌊(n : ℚ) / 24⌋ + (n : ℤ))

end

end A380408.P8674571608807399354

/-! ## A380408.P14083631374781442099

`floor(comp[∑[A042188(n)]]+n/2)`
-/

namespace A380408.P14083631374781442099
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042188 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℚ) + (n : ℚ) / 2⌋

end

end A380408.P14083631374781442099

/-! ## A380408.P3558958750179399607

`lt[-2, a(n-3)-1]` with `a(0)=0, a(1)=11, a(2)=-15, a(3)=9`
-/

namespace A380408.P3558958750179399607
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 11, -15, 9] fun n f2 =>
  f2 (n - 3) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A380408.P3558958750179399607

/-!
# A380409: Product of prime indices plus sum of prime factors.

The programs for A380409, the canonical program `A380409.P2904522340196299969` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A380409 has offset 1).

The definition of A380409 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A380409.P2904522340196299969

`A003963(n+1)+A001414(n+1)`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A380409

/-- `A003963(n+1)+A001414(n+1)` -/
def P2904522340196299969.Spec : Prop :=
  ∀ n, P2904522340196299969.a n = A380409 (n + 1)

theorem P2904522340196299969.correct : P2904522340196299969.Spec := by
  intro n
  simp only [A380409, Nat.add_sub_cancel]

end A380409

/-! ## A380409.P974616839440716013

`A003963(n+1)+∑{p}[n+1, #*val(n+1, #)]`
-/

namespace A380409.P974616839440716013
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (n + 1) + ((∑ p ∈ Nat.primeFactors (f1 n), p * SequenceMachineLib.valuation (n + 1) p : ℕ) : ℤ)

end

end A380409.P974616839440716013

namespace A380409

/-- `A003963(n+1)+∑{p}[n+1, #*val(n+1, #)]` -/
def P974616839440716013.Spec : Prop :=
  ∀ n, P974616839440716013.a n = A380409 (n + 1)

end A380409

/-! ## A380409.P1729537627594458374

`A003963(n+1)+Δ[A025281(n)]`
-/

namespace A380409.P1729537627594458374
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025281 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (n + 1) + (f1 (n + 1) - f1 n)

end

end A380409.P1729537627594458374

namespace A380409

/-- `A003963(n+1)+Δ[A025281(n)]` -/
def P1729537627594458374.Spec : Prop :=
  ∀ n, P1729537627594458374.a n = A380409 (n + 1)

end A380409

/-! ## A380409.P4641608695391010240

`A379681(n+1)+A331415(n+1)`
-/

namespace A380409.P4641608695391010240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379681 (n + 1) + A331415 (n + 1)

end

end A380409.P4641608695391010240

namespace A380409

/-- `A379681(n+1)+A331415(n+1)` -/
def P4641608695391010240.Spec : Prop :=
  ∀ n, P4641608695391010240.a n = A380409 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4641608695391010240.correct : P4641608695391010240.Spec := by
  intro n
  simp only [A380409, Nat.add_sub_cancel, A380409.P4641608695391010240.a, A380409.P2904522340196299969.a, A001414, A001414.P8293929508439252105.f1, A001414.P8293929508439252105.a, A003963, A003963.P6853423646423809573.a, A331415, A331415.P4846081659728035053.a, A379681, A379681.P11517682224062848711.a, A056239, A056239.P13287054745083951466.a, A156552, A156552.P8999755264744801691.a, A243499, A243499.P13821279400790425584.a, A000079, A000079.P10855139691139572931.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A023416, A023416.P8124303482289229133.a, A052126, A052126.P1944428405920482243.a, A053645, A053645.P13234994043849603743.a, A061395, A061395.P8431317036300486107.a, A108951, A108951.P1294613322156543690.a, A000120, A000120.P2816527436160941581.a, A006530, A006530.P7497384957521200611.a, A029837, A029837.P1050578713049589.a, A064989, A064989.P2068368621474667966.f1, A064989.P2068368621474667966.a, A070939, A070939.P14677302147902843740.a, A087207, A087207.P11502774318173954539.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A380409

/-! ## A380409.P6614122305053225408

`A003963(n+1)+sqrt(A074373(1+n))`
-/

namespace A380409.P6614122305053225408
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A003963 (n + 1) : ℝ) + Real.sqrt (A074373 (1 + n) : ℝ)

end

end A380409.P6614122305053225408

namespace A380409

/-- `A003963(n+1)+sqrt(A074373(1+n))` -/
def P6614122305053225408.Spec : Prop :=
  ∀ n, P6614122305053225408.a n = (A380409 (n + 1) : ℝ)

end A380409

/-! ## A380409.P534406199625112117

`A003963(n+1)+A036288(n+1)-1`
-/

namespace A380409.P534406199625112117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (n + 1) + (A036288 (n + 1) - 1)

end

end A380409.P534406199625112117

namespace A380409

/-- `A003963(n+1)+A036288(n+1)-1` -/
def P534406199625112117.Spec : Prop :=
  ∀ n, P534406199625112117.a n = A380409 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P534406199625112117.correct : P534406199625112117.Spec := by
  intro n
  simp only [A380409, Nat.add_sub_cancel, A380409.P534406199625112117.a, A380409.P2904522340196299969.a, A001414, A001414.P8293929508439252105.f1, A001414.P8293929508439252105.a, A003963, A003963.P6853423646423809573.a, A036288, A036288.P5869837535348566754.f1, A036288.P5869837535348566754.a, A156552, A156552.P8999755264744801691.a, A243499, A243499.P13821279400790425584.a, A000079, A000079.P10855139691139572931.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A023416, A023416.P8124303482289229133.a, A052126, A052126.P1944428405920482243.a, A053645, A053645.P13234994043849603743.a, A061395, A061395.P8431317036300486107.a, A000120, A000120.P2816527436160941581.a, A006530, A006530.P7497384957521200611.a, A029837, A029837.P1050578713049589.a, A070939, A070939.P14677302147902843740.a, A087207, A087207.P11502774318173954539.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A380409

/-! ## A380409.P15675462953465971601

`A003963(n+1)+A100006(n+1)-2`
-/

namespace A380409.P15675462953465971601
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (n + 1) + (A100006 (n + 1) - 2)

end

end A380409.P15675462953465971601

namespace A380409

/-- `A003963(n+1)+A100006(n+1)-2` -/
def P15675462953465971601.Spec : Prop :=
  ∀ n, P15675462953465971601.a n = A380409 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15675462953465971601.correct : P15675462953465971601.Spec := by
  intro n
  simp only [A380409, Nat.add_sub_cancel, A380409.P15675462953465971601.a, A380409.P2904522340196299969.a, A001414, A001414.P8293929508439252105.f1, A001414.P8293929508439252105.a, A003963, A003963.P6853423646423809573.a, A100006, A100006.P11597658631363148966.a, A156552, A156552.P8999755264744801691.a, A243499, A243499.P13821279400790425584.a, A000079, A000079.P10855139691139572931.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A023416, A023416.P8124303482289229133.a, A052126, A052126.P1944428405920482243.a, A053645, A053645.P13234994043849603743.a, A061395, A061395.P8431317036300486107.a, A000120, A000120.P2816527436160941581.a, A006530, A006530.P7497384957521200611.a, A029837, A029837.P1050578713049589.a, A070939, A070939.P14677302147902843740.a, A087207, A087207.P11502774318173954539.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A380409

/-! ## A380409.P15688503315279279862

`A003963(n+1)+A075254(n+1)-(n+1)`
-/

namespace A380409.P15688503315279279862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (n + 1) + (A075254 (n + 1) - (n + 1 : ℤ))

end

end A380409.P15688503315279279862

namespace A380409

/-- `A003963(n+1)+A075254(n+1)-(n+1)` -/
def P15688503315279279862.Spec : Prop :=
  ∀ n, P15688503315279279862.a n = A380409 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15688503315279279862.correct : P15688503315279279862.Spec := by
  intro n
  simp only [A380409, Nat.add_sub_cancel, A380409.P15688503315279279862.a, A380409.P2904522340196299969.a, A001414, A001414.P8293929508439252105.f1, A001414.P8293929508439252105.a, A003963, A003963.P6853423646423809573.a, A075254, A075254.P6422447875050144596.a, A156552, A156552.P8999755264744801691.a, A243499, A243499.P13821279400790425584.a, A000079, A000079.P10855139691139572931.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A023416, A023416.P8124303482289229133.a, A052126, A052126.P1944428405920482243.a, A053645, A053645.P13234994043849603743.a, A061395, A061395.P8431317036300486107.a, A000120, A000120.P2816527436160941581.a, A006530, A006530.P7497384957521200611.a, A029837, A029837.P1050578713049589.a, A070939, A070939.P14677302147902843740.a, A087207, A087207.P11502774318173954539.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A380409

/-! ## A380409.P8138707213197301977

`A003963(n+1)+1-A075255(n+1)+n`
-/

namespace A380409.P8138707213197301977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (n + 1) + (1 - A075255 (n + 1) + (n : ℤ))

end

end A380409.P8138707213197301977

namespace A380409

/-- `A003963(n+1)+1-A075255(n+1)+n` -/
def P8138707213197301977.Spec : Prop :=
  ∀ n, P8138707213197301977.a n = A380409 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8138707213197301977.correct : P8138707213197301977.Spec := by
  intro n
  simp only [A380409, Nat.add_sub_cancel, A380409.P8138707213197301977.a, A380409.P2904522340196299969.a, A001414, A001414.P8293929508439252105.f1, A001414.P8293929508439252105.a, A003963, A003963.P6853423646423809573.a, A075255, A075255.P12137973761347593222.a, A156552, A156552.P8999755264744801691.a, A243499, A243499.P13821279400790425584.a, A000079, A000079.P10855139691139572931.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A023416, A023416.P8124303482289229133.a, A052126, A052126.P1944428405920482243.a, A053645, A053645.P13234994043849603743.a, A061395, A061395.P8431317036300486107.a, A000120, A000120.P2816527436160941581.a, A006530, A006530.P7497384957521200611.a, A029837, A029837.P1050578713049589.a, A070939, A070939.P14677302147902843740.a, A087207, A087207.P11502774318173954539.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A380409

/-! ## A380409.P1739877887525412894

`A003963(n+1)+A059975(n+1)+A001222(n+1)`
-/

namespace A380409.P1739877887525412894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (n + 1) + (A059975 (n + 1) + A001222 (n + 1))

end

end A380409.P1739877887525412894

namespace A380409

/-- `A003963(n+1)+A059975(n+1)+A001222(n+1)` -/
def P1739877887525412894.Spec : Prop :=
  ∀ n, P1739877887525412894.a n = A380409 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1739877887525412894.correct : P1739877887525412894.Spec := by
  intro n
  simp only [A380409, Nat.add_sub_cancel, A380409.P1739877887525412894.a, A380409.P2904522340196299969.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A001414, A001414.P8293929508439252105.f1, A001414.P8293929508439252105.a, A003963, A003963.P6853423646423809573.a, A059975, A059975.P3594971538098503590.a, A156552, A156552.P8999755264744801691.a, A243499, A243499.P13821279400790425584.a, A000079, A000079.P10855139691139572931.a, A023416, A023416.P8124303482289229133.a, A052126, A052126.P1944428405920482243.a, A053645, A053645.P13234994043849603743.a, A061395, A061395.P8431317036300486107.a, A000120, A000120.P2816527436160941581.a, A006530, A006530.P7497384957521200611.a, A029837, A029837.P1050578713049589.a, A070939, A070939.P14677302147902843740.a, A087207, A087207.P11502774318173954539.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A380409

/-! ## A380409.P7563414012526005060

`A001414(n+1)+A380344(n+1)+A001414(n+1)`
-/

namespace A380409.P7563414012526005060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001414 (n + 1) + (A380344 (n + 1) + A001414 (n + 1))

end

end A380409.P7563414012526005060

namespace A380409

/-- `A001414(n+1)+A380344(n+1)+A001414(n+1)` -/
def P7563414012526005060.Spec : Prop :=
  ∀ n, P7563414012526005060.a n = A380409 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7563414012526005060.correct : P7563414012526005060.Spec := by
  intro n
  simp only [A380409, Nat.add_sub_cancel, A380409.P7563414012526005060.a, A380409.P2904522340196299969.a, A001414, A001414.P8293929508439252105.f1, A001414.P8293929508439252105.a, A003963, A003963.P6853423646423809573.a, A380344, A380344.P8003750175292629096.a, A156552, A156552.P8999755264744801691.a, A243499, A243499.P13821279400790425584.a, A000079, A000079.P10855139691139572931.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A023416, A023416.P8124303482289229133.a, A052126, A052126.P1944428405920482243.a, A053645, A053645.P13234994043849603743.a, A061395, A061395.P8431317036300486107.a, A000120, A000120.P2816527436160941581.a, A006530, A006530.P7497384957521200611.a, A029837, A029837.P1050578713049589.a, A070939, A070939.P14677302147902843740.a, A087207, A087207.P11502774318173954539.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A380409

/-! ## A380409.P450674576551425395

`A331415(n+1)+A056239(n+1)+A003963(n+1)`
-/

namespace A380409.P450674576551425395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331415 (n + 1) + (A056239 (n + 1) + A003963 (n + 1))

end

end A380409.P450674576551425395

namespace A380409

/-- `A331415(n+1)+A056239(n+1)+A003963(n+1)` -/
def P450674576551425395.Spec : Prop :=
  ∀ n, P450674576551425395.a n = A380409 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P450674576551425395.correct : P450674576551425395.Spec := by
  intro n
  simp only [A380409, Nat.add_sub_cancel, A380409.P450674576551425395.a, A380409.P2904522340196299969.a, A001414, A001414.P8293929508439252105.f1, A001414.P8293929508439252105.a, A003963, A003963.P6853423646423809573.a, A056239, A056239.P13287054745083951466.a, A331415, A331415.P4846081659728035053.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A108951, A108951.P1294613322156543690.a, A156552, A156552.P8999755264744801691.a, A243499, A243499.P13821279400790425584.a, A000079, A000079.P10855139691139572931.a, A023416, A023416.P8124303482289229133.a, A052126, A052126.P1944428405920482243.a, A053645, A053645.P13234994043849603743.a, A061395, A061395.P8431317036300486107.a, A064989, A064989.P2068368621474667966.f1, A064989.P2068368621474667966.a, A000120, A000120.P2816527436160941581.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A006530, A006530.P7497384957521200611.a, A008578, A008578.P3639467937083264764.a, A029837, A029837.P1050578713049589.a, A070939, A070939.P14677302147902843740.a, A087207, A087207.P11502774318173954539.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A380409

/-! ## A380409.P5332979098013382924

`A003963(n+1)+A003963(n+1)-A380344(n+1)`
-/

namespace A380409.P5332979098013382924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (n + 1) + (A003963 (n + 1) - A380344 (n + 1))

end

end A380409.P5332979098013382924

namespace A380409

/-- `A003963(n+1)+A003963(n+1)-A380344(n+1)` -/
def P5332979098013382924.Spec : Prop :=
  ∀ n, P5332979098013382924.a n = A380409 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5332979098013382924.correct : P5332979098013382924.Spec := by
  intro n
  simp only [A380409, Nat.add_sub_cancel, A380409.P5332979098013382924.a, A380409.P2904522340196299969.a, A001414, A001414.P8293929508439252105.f1, A001414.P8293929508439252105.a, A003963, A003963.P6853423646423809573.a, A380344, A380344.P8003750175292629096.a, A156552, A156552.P8999755264744801691.a, A243499, A243499.P13821279400790425584.a, A000079, A000079.P10855139691139572931.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A023416, A023416.P8124303482289229133.a, A052126, A052126.P1944428405920482243.a, A053645, A053645.P13234994043849603743.a, A061395, A061395.P8431317036300486107.a, A000120, A000120.P2816527436160941581.a, A006530, A006530.P7497384957521200611.a, A029837, A029837.P1050578713049589.a, A070939, A070939.P14677302147902843740.a, A087207, A087207.P11502774318173954539.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A380409

/-! ## A380409.P14888007352931272116

`A075254(n+1)+A380344(n+1)-A075255(n+1)`
-/

namespace A380409.P14888007352931272116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075254 (n + 1) + (A380344 (n + 1) - A075255 (n + 1))

end

end A380409.P14888007352931272116

namespace A380409

/-- `A075254(n+1)+A380344(n+1)-A075255(n+1)` -/
def P14888007352931272116.Spec : Prop :=
  ∀ n, P14888007352931272116.a n = A380409 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14888007352931272116.correct : P14888007352931272116.Spec := by
  intro n
  simp only [A380409, Nat.add_sub_cancel, A380409.P14888007352931272116.a, A380409.P2904522340196299969.a, A001414, A001414.P8293929508439252105.f1, A001414.P8293929508439252105.a, A003963, A003963.P6853423646423809573.a, A075254, A075254.P6422447875050144596.a, A075255, A075255.P12137973761347593222.a, A380344, A380344.P8003750175292629096.a, A156552, A156552.P8999755264744801691.a, A243499, A243499.P13821279400790425584.a, A000079, A000079.P10855139691139572931.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A023416, A023416.P8124303482289229133.a, A052126, A052126.P1944428405920482243.a, A053645, A053645.P13234994043849603743.a, A061395, A061395.P8431317036300486107.a, A000120, A000120.P2816527436160941581.a, A006530, A006530.P7497384957521200611.a, A029837, A029837.P1050578713049589.a, A070939, A070939.P14677302147902843740.a, A087207, A087207.P11502774318173954539.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A380409

/-! ## A380409.P17265065234688066385

`A023443(A036288(n+1))+A290103(n+1)*A290104(n+1)`
-/

namespace A380409.P17265065234688066385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A036288 (n + 1)).toNat + A290103 (n + 1) * A290104 (n + 1)

end

end A380409.P17265065234688066385

namespace A380409

/-- `A023443(A036288(n+1))+A290103(n+1)*A290104(n+1)` -/
def P17265065234688066385.Spec : Prop :=
  ∀ n, P17265065234688066385.a n = A380409 (n + 1)

end A380409

/-! ## A380409.P829974814511616866

`A324932(A324922(n+1)/(n+1))+A023443(A036288(n+1))`
-/

namespace A380409.P829974814511616866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324932 (SequenceMachineLib.roundAway ((A324922 (n + 1) : ℚ) / (n + 1 : ℚ))).toNat + A023443 (A036288 (n + 1)).toNat

end

end A380409.P829974814511616866

namespace A380409

/-- `A324932(A324922(n+1)/(n+1))+A023443(A036288(n+1))` -/
def P829974814511616866.Spec : Prop :=
  ∀ n, P829974814511616866.a n = A380409 (n + 1)

end A380409

/-!
# A380410: Numbers with greater product of prime indices than sum of prime factors.

The programs for A380410, there is no canonical definition to state claims against.
-/

/-! ## A380410.P17323352187474239144

`lt[0, A380344(n+1)]+1`
-/

namespace A380410.P17323352187474239144
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380344 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A380410.P17323352187474239144

/-! ## A380410.P1629866932288414364

`lt[A001414(n+1), A003963(n+1)]+1`
-/

namespace A380410.P1629866932288414364
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001414 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A380410.P1629866932288414364

/-!
# A380412: First term of the n-th differences of the strict partition numbers. Inverse zero-based binomial transform of A000009.

The programs for A380412, there is no canonical definition to state claims against.
-/

/-! ## A380412.P5474428955473138416

`(-1)^n*A293467(n)`
-/

namespace A380412.P5474428955473138416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A293467 n

end

end A380412.P5474428955473138416

/-! ## A380412.P11584172350804119377

`A320591(n)-a(n-1)` with `a(0)=1`
-/

namespace A380412.P11584172350804119377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A320591 n - a (n - 1)

end

end A380412.P11584172350804119377

/-! ## A380412.P9620414219392540936

`∑{#}[n, (-1)^(n-#)*C(n, #)*A000009(#)]`
-/

namespace A380412.P9620414219392540936
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A000009 k : ℚ)

end

end A380412.P9620414219392540936

/-! ## A380412.P10909914532322689542

`A293467(n)*A033999(n)`
-/

namespace A380412.P10909914532322689542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293467 n * A033999 n

end

end A380412.P10909914532322689542

/-! ## A380412.P835446356848016608

`A293467(n)/∑[A280560(n)]`
-/

namespace A380412.P835446356848016608
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280560 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A293467 n : ℚ) / ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ)

end

end A380412.P835446356848016608

/-!
# A380413: Terms appearing twice in A378086 (number of nonsquarefree numbers < prime(n)).

The programs for A380413, the canonical program `A380413.P10440904803708736813` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A380413 has offset 1).

The definition of A380413 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A068361, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A380413.P10440904803708736813

`A378086(A068361(n+1))`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A380413

/-- `A378086(A068361(n+1))` -/
def P10440904803708736813.Spec : Prop :=
  ∀ n, P10440904803708736813.a n = A380413 (n + 1)

theorem P10440904803708736813.correct : P10440904803708736813.Spec := by
  intro n
  simp only [A380413, Nat.add_sub_cancel]

end A380413

/-! ## A380413.P12595788949061567671

`A057627(A061351(n))`
-/

namespace A380413.P12595788949061567671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057627 (A061351 n).toNat

end

end A380413.P12595788949061567671

namespace A380413

/-- `A057627(A061351(n))` -/
def P12595788949061567671.Spec : Prop :=
  ∀ n, P12595788949061567671.a n = A380413 (n + 1)

end A380413

/-! ## A380413.P1968752947670702320

`eq[2, A236575(A028310(n))]`
-/

namespace A380413.P1968752947670702320
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236575 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A380413.P1968752947670702320

namespace A380413

/-- `eq[2, A236575(A028310(n))]` -/
def P1968752947670702320.Spec : Prop :=
  ∀ n, (P1968752947670702320.a n : ℤ) = A380413 (n + 1)

end A380413

/-! ## A380413.P7726560776612549155

`A124579(A378083(n+1))`
-/

namespace A380413.P7726560776612549155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124579 (A378083 (n + 1)).toNat

end

end A380413.P7726560776612549155

namespace A380413

/-- `A124579(A378083(n+1))` -/
def P7726560776612549155.Spec : Prop :=
  ∀ n, P7726560776612549155.a n = A380413 (n + 1)

end A380413

/-!
# A380416: Number of corona for a diamond of edge n with diamonds of side 1.

The programs for A380416, there is no canonical definition to state claims against.
-/

/-! ## A380416.P5366672356280739351

`2+(2+n)^4`
-/

namespace A380416.P5366672356280739351
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + (2 + n) ^ 4

end

end A380416.P5366672356280739351

/-! ## A380416.P4032201247166988062

`or(2, (2+n)²²)`
-/

namespace A380416.P4032201247166988062
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 2 (((2 + n) ^ 2) ^ 2)

end

end A380416.P4032201247166988062

/-! ## A380416.P15542744533639649825

`xor(2, (2+n)²²)`
-/

namespace A380416.P15542744533639649825
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 2 (((2 + n) ^ 2) ^ 2)

end

end A380416.P15542744533639649825

/-! ## A380416.P4088508120738190360

`record[or(2, (2-n)^4)]`
-/

namespace A380416.P4088508120738190360
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 2 ((2 - (n : ℤ)) ^ 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A380416.P4088508120738190360

/-! ## A380416.P5608447236273155822

`record[xor(2, (2-n)^4)]`
-/

namespace A380416.P5608447236273155822
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 2 ((2 - (n : ℤ)) ^ 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A380416.P5608447236273155822

/-!
# A380417: Split A377091 into sublists consisting of runs of terms with the same sign. Then a(n) = 1 if terms (in absolute value) in the n-th sublist form an arithmetic progression with common difference 1, 0 otherwise.

The programs for A380417, there is no canonical definition to state claims against.
-/

/-! ## A380417.P3234921158499375502

`(A380419(n+1)-A380418(n+1))^n`
-/

namespace A380417.P3234921158499375502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A380419 (n + 1) - A380418 (n + 1)) ^ n

end

end A380417.P3234921158499375502

/-! ## A380417.P15053758399041776167

`A380419(n+1)-(A380418(n+1)-A000007(n))`
-/

namespace A380417.P15053758399041776167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380419 (n + 1) - (A380418 (n + 1) - A000007 n)

end

end A380417.P15053758399041776167

/-! ## A380417.P922576059165741596

`char[A380420(1+n)-1]`
-/

namespace A380417.P922576059165741596
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380420 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A380417.P922576059165741596

/-! ## A380417.P18371517158249578608

`Δ[fp[A380420(n+1)]]`
-/

namespace A380417.P18371517158249578608
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380420 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A380417.P18371517158249578608

/-! ## A380417.P6398446218059629116

`A379078((A380418(n+1)+A380419(n+1))^n)`
-/

namespace A380417.P6398446218059629116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379078 ((A380418 (n + 1) + A380419 (n + 1)) ^ n).toNat

end

end A380417.P6398446218059629116

/-! ## A380417.P5765046987594980458

`and(A341810(n+1), A380419(n+1))`
-/

namespace A380417.P5765046987594980458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A341810 (n + 1)) (A380419 (n + 1))

end

end A380417.P5765046987594980458

/-! ## A380417.P16120750813479048507

`and(A255686(n+1), A380419(n+1))`
-/

namespace A380417.P16120750813479048507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A255686 (n + 1)) (A380419 (n + 1))

end

end A380417.P16120750813479048507

/-!
# A380418: Split A377091 into sublists consisting of runs of terms with the same sign. Then a(n) = 1 if terms (in absolute value) in the n-th sublist form an arithmetic progression with common difference -1, 0 otherwise.

The programs for A380418, there is no canonical definition to state claims against.
-/

/-! ## A380418.P16046181884895227335

`(A380419(n+1)-A380417(n+1))^n`
-/

namespace A380418.P16046181884895227335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A380419 (n + 1) - A380417 (n + 1)) ^ n

end

end A380418.P16046181884895227335

/-! ## A380418.P7907261858898188110

`A380419(n+1)-(A380417(n+1)-A000007(n))`
-/

namespace A380418.P7907261858898188110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380419 (n + 1) - (A380417 (n + 1) - A000007 n)

end

end A380418.P7907261858898188110

/-! ## A380418.P10654903327806683114

`char[A380422(1+n)-1]`
-/

namespace A380418.P10654903327806683114
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380422 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A380418.P10654903327806683114

/-! ## A380418.P4537045256491021845

`A010054(A001175(3*n+5)*A229969(2*n+5))`
-/

namespace A380418.P4537045256491021845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 (A001175 (3 * n + 5) * A229969 (2 * n + 5)).toNat

end

end A380418.P4537045256491021845

/-! ## A380418.P5887181945860519593

`A010054(A065770(n+1)*A251632(n))`
-/

namespace A380418.P5887181945860519593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 (A065770 (n + 1) * A251632 n).toNat

end

end A380418.P5887181945860519593

/-! ## A380418.P15975915559339166493

`char[A348518(8+a(n-2))]` with `a(0)=0, a(1)=2, a(2)=4`
-/

namespace A380418.P15975915559339166493
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 4] fun n f1 =>
  A348518 (8 + f1 (n - 2)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A380418.P15975915559339166493

/-! ## A380418.P7142882235366803674

`A010054(∑[A306413(n+1)])`
-/

namespace A380418.P7142882235366803674
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306413 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A380418.P7142882235366803674

/-! ## A380418.P8557717247890721907

`A129186(lcm(n, A345436(n+1)))`
-/

namespace A380418.P8557717247890721907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129186 (Int.lcm (n : ℤ) (A345436 (n + 1)))

end

end A380418.P8557717247890721907

/-! ## A380418.P11897669399319263258

`val(A015805(n+1), A105527(n+3)+1)`
-/

namespace A380418.P11897669399319263258
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A015805 (n + 1)).toNat (A105527 (n + 3) + 1).toNat

end

end A380418.P11897669399319263258

/-! ## A380418.P1959027159013375426

`A112526(or(A169918(n), A250122(n)))`
-/

namespace A380418.P1959027159013375426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112526 (Int.lor (A169918 n) (A250122 n)).toNat

end

end A380418.P1959027159013375426

/-!
# A380419: Split A377091 into sublists consisting of runs of terms with the same sign. Then a(n) = 1 if terms in the n-th sublist form an arithmetic progression with common difference 1 or -1, 0 otherwise.

The programs for A380419, there is no canonical definition to state claims against.
-/

/-! ## A380419.P12859428978757075847

`or(A380417(n+1), A380418(n+1))`
-/

namespace A380419.P12859428978757075847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A380417 (n + 1)) (A380418 (n + 1))

end

end A380419.P12859428978757075847

/-! ## A380419.P14264114918117561553

`A380417(n+1)+A380418(n+1)-A000007(n)`
-/

namespace A380419.P14264114918117561553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380417 (n + 1) + (A380418 (n + 1) - A000007 n)

end

end A380419.P14264114918117561553

/-! ## A380419.P4756488765570766848

`char[A380423(n+1)-1]`
-/

namespace A380419.P4756488765570766848
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380423 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A380419.P4756488765570766848

/-! ## A380419.P2132549496934227093

`Δ[fp[A380423(n+1)]]`
-/

namespace A380419.P2132549496934227093
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380423 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A380419.P2132549496934227093

/-! ## A380419.P478728693400560393

`A392743(A238188(n+1))`
-/

namespace A380419.P478728693400560393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392743 (A238188 (n + 1)).toNat

end

end A380419.P478728693400560393

/-!
# A380420: Positions of ones in A380417.

The programs for A380420, there is no canonical definition to state claims against.
-/

/-! ## A380420.P8784699122548192083

`lt[0, A380417(n+1)]+1`
-/

namespace A380420.P8784699122548192083
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380417 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A380420.P8784699122548192083

/-! ## A380420.P6463929118423475528

`filter[A116966(n), A380417(#)]`
-/

namespace A380420.P6463929118423475528
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116966 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380417 (f1 j).toNat = 1) n)

end

end A380420.P6463929118423475528

/-! ## A380420.P7653572390868600201

`filter[A038673(n+1), A380417(#)]`
-/

namespace A380420.P7653572390868600201
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038673 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380417 (f1 j).toNat = 1) n)

end

end A380420.P7653572390868600201

/-! ## A380420.P6466906804087669315

`filter[A065190(n+1), A380417(#)]`
-/

namespace A380420.P6466906804087669315
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065190 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380417 (f1 j).toNat = 1) n)

end

end A380420.P6466906804087669315

/-! ## A380420.P6615332785870786027

`filter[A069782(n+1), A380417(#)]`
-/

namespace A380420.P6615332785870786027
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069782 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380417 (f1 j).toNat = 1) n)

end

end A380420.P6615332785870786027

/-! ## A380420.P14673854150291270742

`filter[A080782(n+1), A380417(#)]`
-/

namespace A380420.P14673854150291270742
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080782 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380417 (f1 j).toNat = 1) n)

end

end A380420.P14673854150291270742

/-! ## A380420.P6178651825112427485

`filter[A109451(n+1), A380417(#)]`
-/

namespace A380420.P6178651825112427485
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109451 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380417 (f1 j).toNat = 1) n)

end

end A380420.P6178651825112427485

/-! ## A380420.P5211416155348857634

`filter[A114112(n+1), A380417(#)]`
-/

namespace A380420.P5211416155348857634
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114112 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380417 (f1 j).toNat = 1) n)

end

end A380420.P5211416155348857634

/-! ## A380420.P1881353781625770636

`filter[A127518(n+1), A380417(#)]`
-/

namespace A380420.P1881353781625770636
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127518 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380417 (f1 j).toNat = 1) n)

end

end A380420.P1881353781625770636

/-! ## A380420.P3634767409321182742

`filter[A131042(n+1), A380417(#)]`
-/

namespace A380420.P3634767409321182742
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131042 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380417 (f1 j).toNat = 1) n)

end

end A380420.P3634767409321182742

/-!
# A380421: a(n) is the inverse of 2^3 modulo prime(n).

The programs for A380421, the canonical program `A380421.P2214143849344174104` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A380421 has offset 2).

The definition of A380421 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2261 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A380421.P2214143849344174104

`A000326(A006254(n+1))%A000040(n+2)`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A380421

/-- `A000326(A006254(n+1))%A000040(n+2)` -/
def P2214143849344174104.Spec : Prop :=
  ∀ n, P2214143849344174104.a n = A380421 (n + 2)

theorem P2214143849344174104.correct : P2214143849344174104.Spec := by
  intro n
  simp only [A380421, Nat.add_sub_cancel]

end A380421

/-! ## A380421.P18223647762419153290

`A226786(p?[2*n+1])`
-/

namespace A380421.P18223647762419153290
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226786 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A380421.P18223647762419153290

namespace A380421

/-- `A226786(p?[2*n+1])` -/
def P18223647762419153290.Spec : Prop :=
  ∀ n, P18223647762419153290.a n = A380421 (n + 2)

end A380421

/-! ## A380421.P2588013068158521883

`A048154(A066885(n+2))`
-/

namespace A380421.P2588013068158521883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048154 (A066885 (n + 2)).toNat

end

end A380421.P2588013068158521883

namespace A380421

/-- `A048154(A066885(n+2))` -/
def P2588013068158521883.Spec : Prop :=
  ∀ n, P2588013068158521883.a n = A380421 (n + 2)

end A380421

/-!
# A380422: Positions of ones in A380418.

The programs for A380422, there is no canonical definition to state claims against.
-/

/-! ## A380422.P13062284783840683767

`lt[0, A380418(n+1)]+1`
-/

namespace A380422.P13062284783840683767
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380418 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A380422.P13062284783840683767

/-! ## A380422.P15123082873679468772

`filter[A072442(n), A380418(#)]`
-/

namespace A380422.P15123082873679468772
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072442 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380418 (f1 j).toNat = 1) n)

end

end A380422.P15123082873679468772

/-! ## A380422.P11441786615122016289

`filter[A116966(n), A380418(#)]`
-/

namespace A380422.P11441786615122016289
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116966 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380418 (f1 j).toNat = 1) n)

end

end A380422.P11441786615122016289

/-! ## A380422.P14090602321809031745

`filter[A133259(n), A380418(#)]`
-/

namespace A380422.P14090602321809031745
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133259 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380418 (f1 j).toNat = 1) n)

end

end A380422.P14090602321809031745

/-! ## A380422.P5305198040113955516

`filter[A183570(n), A380418(#)]`
-/

namespace A380422.P5305198040113955516
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183570 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380418 (f1 j).toNat = 1) n)

end

end A380422.P5305198040113955516

/-! ## A380422.P14474229340293315031

`filter[A263449(n), A380418(#)]`
-/

namespace A380422.P14474229340293315031
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263449 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380418 (f1 j).toNat = 1) n)

end

end A380422.P14474229340293315031

/-! ## A380422.P10087232644111302999

`filter[A263694(n), A380418(#)]`
-/

namespace A380422.P10087232644111302999
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263694 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380418 (f1 j).toNat = 1) n)

end

end A380422.P10087232644111302999

/-! ## A380422.P186856954769033833

`filter[A003619(n+1), A380418(#)]`
-/

namespace A380422.P186856954769033833
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003619 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380418 (f1 j).toNat = 1) n)

end

end A380422.P186856954769033833

/-! ## A380422.P2403801884090519184

`filter[A014681(n+1), A380418(#)]`
-/

namespace A380422.P2403801884090519184
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014681 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380418 (f1 j).toNat = 1) n)

end

end A380422.P2403801884090519184

/-! ## A380422.P9520539257674251667

`filter[A038459(n+1), A380418(#)]`
-/

namespace A380422.P9520539257674251667
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038459 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380418 (f1 j).toNat = 1) n)

end

end A380422.P9520539257674251667

/-!
# A380423: Positions of ones in A380419.

The programs for A380423, there is no canonical definition to state claims against.
-/

/-! ## A380423.P7281111930696352227

`lt[0, A380419(n+1)]+1`
-/

namespace A380423.P7281111930696352227
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380419 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A380423.P7281111930696352227

/-! ## A380423.P6042372021064480030

`eq[1, A380419(1+n)]+1`
-/

namespace A380423.P6042372021064480030
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380419 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A380423.P6042372021064480030

/-! ## A380423.P12988119203144533795

`filter[A069782(n+1), A380419(#)]`
-/

namespace A380423.P12988119203144533795
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069782 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380419 (f1 j).toNat = 1) n)

end

end A380423.P12988119203144533795

/-! ## A380423.P11623657826203125489

`filter[A262530(n+1), A380419(#)]`
-/

namespace A380423.P11623657826203125489
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262530 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380419 (f1 j).toNat = 1) n)

end

end A380423.P11623657826203125489

/-! ## A380423.P10266935499360817748

`filter[A296891(n+1), A380419(#)]`
-/

namespace A380423.P10266935499360817748
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296891 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380419 (f1 j).toNat = 1) n)

end

end A380423.P10266935499360817748

/-! ## A380423.P12052809881828198053

`filter[A296894(n+1), A380419(#)]`
-/

namespace A380423.P12052809881828198053
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296894 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380419 (f1 j).toNat = 1) n)

end

end A380423.P12052809881828198053

/-! ## A380423.P16129184139013091643

`filter[A296897(n+1), A380419(#)]`
-/

namespace A380423.P16129184139013091643
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296897 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380419 (f1 j).toNat = 1) n)

end

end A380423.P16129184139013091643

/-! ## A380423.P6829207758958498261

`filter[A296900(n+1), A380419(#)]`
-/

namespace A380423.P6829207758958498261
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296900 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380419 (f1 j).toNat = 1) n)

end

end A380423.P6829207758958498261

/-! ## A380423.P2379542847380266213

`filter[A296903(n+1), A380419(#)]`
-/

namespace A380423.P2379542847380266213
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296903 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380419 (f1 j).toNat = 1) n)

end

end A380423.P2379542847380266213

/-! ## A380423.P15350348565534983857

`filter[A305903(n+1), A380419(#)]`
-/

namespace A380423.P15350348565534983857
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305903 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380419 (f1 j).toNat = 1) n)

end

end A380423.P15350348565534983857

/-!
# A380425: E.g.f. A(x) satisfies A(x) = exp( 2 * x * A(x)^(1/2) * exp(x * A(x)^(1/2)) ).

The programs for A380425, the canonical program `A380425.P6254438331636431630` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A380425 has offset 0).

The definition of A380425 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A380425.P6254438331636431630

`2*∑{#}[n, #^(n-#)*(n+2)^(#-1)*C(n, #)]`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A380425

/-- `2*∑{#}[n, #^(n-#)*(n+2)^(#-1)*C(n, #)]` -/
def P6254438331636431630.Spec : Prop :=
  ∀ n, P6254438331636431630.a n = (A380425 n : ℚ)

end A380425

/-!
# A380426: E.g.f. A(x) satisfies A(x) = exp( 3 * x * A(x)^(1/3) * exp(x * A(x)^(1/3)) ).

The programs for A380426, the canonical program `A380426.P18225083049496446449` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A380426 has offset 0).

The definition of A380426 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A380426.P18225083049496446449

`3*∑{#}[n, #^(n-#)*(n+3)^(#-1)*C(n, #)]`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A380426

/-- `3*∑{#}[n, #^(n-#)*(n+3)^(#-1)*C(n, #)]` -/
def P18225083049496446449.Spec : Prop :=
  ∀ n, P18225083049496446449.a n = (A380426 n : ℚ)

end A380426

/-!
# A380427: E.g.f. A(x) satisfies A(x) = exp( -x/A(x) * exp(x/A(x)) ).

The programs for A380427, there is no canonical definition to state claims against.
-/

/-! ## A380427.P15287787461145422014

`1-A085343(A153546(n))`
-/

namespace A380427.P15287787461145422014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A085343 (A153546 n).toNat

end

end A380427.P15287787461145422014

/-!
# A380428: Numbers k for which nonnegative integers x and y exist such that k is the concatenation of x and y as well as k = (x + y)^2.

The programs for A380428, there is no canonical definition to state claims against.
-/

/-! ## A380428.P2916185444032500954

`A102766(record[A366713(n+2)-A000194(2*n)])`
-/

namespace A380428.P2916185444032500954
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366713 (n + 2) - A000194 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102766 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A380428.P2916185444032500954

/-!
# A380429: Ulam numbers sandwiched between twin prime numbers.

The programs for A380429, there is no canonical definition to state claims against.
-/

/-! ## A380429.P14251935195003258918

`∩[A014574(n+1), A382798(n+1)]`
-/

namespace A380429.P14251935195003258918
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014574 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382798 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A380429.P14251935195003258918

/-! ## A380429.P16351350813768725679

`∩[A056853(n+1), A382798(n+1)]`
-/

namespace A380429.P16351350813768725679
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056853 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382798 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A380429.P16351350813768725679

/-! ## A380429.P9674748101598275788

`∩[A217259(n+1), A382798(n+1)]`
-/

namespace A380429.P9674748101598275788
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217259 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382798 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A380429.P9674748101598275788

/-! ## A380429.P6882650406807531015

`∩[A002858(n+1), A014574(n+1)]`
-/

namespace A380429.P6882650406807531015
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002858 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014574 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A380429.P6882650406807531015

/-! ## A380429.P3707318510289732428

`∩[A002858(n+1), A217259(n+1)]`
-/

namespace A380429.P3707318510289732428
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002858 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217259 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A380429.P3707318510289732428

/-! ## A380429.P14291323821769739794

`∩[A242040(n+1), A382798(n+1)]`
-/

namespace A380429.P14291323821769739794
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382798 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A380429.P14291323821769739794

/-!
# A380430: Number of powerful numbers k that are not powers of primes (i.e., k is in A286708) that do not exceed the primorial number A002110(n).

The programs for A380430, there is no canonical definition to state claims against.
-/

/-! ## A380430.P12691361759214485408

`A380254(n)-A380402(n)-1`
-/

namespace A380430.P12691361759214485408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380254 n - A380402 n - 1

end

end A380430.P12691361759214485408

/-! ## A380430.P14556504012918525328

`A380254(n)-1-A380402(n)`
-/

namespace A380430.P14556504012918525328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380254 n - 1 - A380402 n

end

end A380430.P14556504012918525328

/-! ## A380430.P10906569630114484608

`A137722(A148972(n))`
-/

namespace A380430.P10906569630114484608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137722 (A148972 n).toNat

end

end A380430.P10906569630114484608

/-!
# A380431: Number of powerful numbers that are not powers of primes (i.e. are in A286708) that do not exceed 2^n.

The programs for A380431, there is no canonical definition to state claims against.
-/

/-! ## A380431.P7347765476139188455

`fp[log2(A286708(n+1))]`
-/

namespace A380431.P7347765476139188455
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A286708 (n + 1) : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A380431.P7347765476139188455

/-!
# A380433: Numbers that are a sum of both four and six consecutive prime numbers.

The programs for A380433, there is no canonical definition to state claims against.
-/

/-! ## A380433.P11274035976113755378

`∩[A034963(n+1), A127333(n+1)]`
-/

namespace A380433.P11274035976113755378
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034963 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127333 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A380433.P11274035976113755378

/-! ## A380433.P3997028054416066765

`∩[A127333(n+1), A007504(n+4)-A007504(n)]`
-/

namespace A380433.P3997028054416066765
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127333 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 (n + 4) - A007504 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A380433.P3997028054416066765

/-! ## A380433.P4844727654958266603

`∩[A127333(n+1), A034961(n+2)+A000040(n+1)]`
-/

namespace A380433.P4844727654958266603
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127333 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034961 (n + 2) + A000040 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A380433.P4844727654958266603

/-! ## A380433.P2806626971968800565

`∩[A034961(n+1)+A004139(n+2), A127333(n+1)]`
-/

namespace A380433.P2806626971968800565
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034961 (n + 1) + A004139 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127333 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A380433.P2806626971968800565

/-! ## A380433.P10724595254111355753

`∩[A096277(n+1)+A031131(n+2), A127333(n+1)]`
-/

namespace A380433.P10724595254111355753
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096277 (n + 1) + A031131 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127333 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A380433.P10724595254111355753

/-!
# A380435: Erase digit 0 from decimal expansion of n. Then repeatedly apply the number of divisor function (A000005) onto each digit until a stationary value is reached. a(n) is the final stationary value (if it is reached for all digits).

The programs for A380435, there is no canonical definition to state claims against.
-/

/-! ## A380435.P12755270773419430823

`A171818(A380375(1+n))`
-/

namespace A380435.P12755270773419430823
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171818 (A380375 (1 + n)).toNat

end

end A380435.P12755270773419430823

/-! ## A380435.P7093025236533198111

`A380375(A380375(A380375(n+1)))`
-/

namespace A380435.P7093025236533198111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380375 (A380375 (A380375 (n + 1)).toNat).toNat

end

end A380435.P7093025236533198111

/-! ## A380435.P17614949250606107392

`A171818(A004151(1+n))`
-/

namespace A380435.P17614949250606107392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171818 (A004151 (1 + n)).toNat

end

end A380435.P17614949250606107392

/-! ## A380435.P14475166627447841738

`A004719(A171818(n+1))`
-/

namespace A380435.P14475166627447841738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004719 (A171818 (n + 1)).toNat

end

end A380435.P14475166627447841738

/-!
# A380438: Integers k that are the product of 3 distinct primes, the smallest of which is larger than the 5th root of k: k = p*q*r, where p, q, r are primes and k^(1/5) < p < q < r.

The programs for A380438, there is no canonical definition to state claims against.
-/

/-! ## A380438.P13877765777885751768

`filter[A395899(n+1), A225183(#)]`
-/

namespace A380438.P13877765777885751768
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A395899 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A225183 (f1 j).toNat = 1) n)

end

end A380438.P13877765777885751768

/-!
# A380439: a(n) = 1 if A003557(n)^2 > n, otherwise 0, where A003557(n) is n divided by its squarefree kernel.

The programs for A380439, the canonical program `A380439.P12920491698543119439` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A380439 has offset 1).

The definition of A380439 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A380439.P12920491698543119439

`char[lt[∏{p}[n+1, #²], n]]`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A380439

/-- `char[lt[∏{p}[n+1, #²], n]]` -/
def P12920491698543119439.Spec : Prop :=
  ∀ n, (P12920491698543119439.a n : ℤ) = A380439 (n + 1)

theorem P12920491698543119439.correct : P12920491698543119439.Spec := by
  intro n
  simp only [A380439, Nat.add_sub_cancel]

end A380439

/-! ## A380439.P14902228505799819607

`Δ[fp[A059172(n+1)]]`
-/

namespace A380439.P14902228505799819607
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059172 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A380439.P14902228505799819607

namespace A380439

/-- `Δ[fp[A059172(n+1)]]` -/
def P14902228505799819607.Spec : Prop :=
  ∀ n, P14902228505799819607.a n = A380439 (n + 1)

end A380439

/-! ## A380439.P1384452131606969288

`char[A059172(1+n)-1]`
-/

namespace A380439.P1384452131606969288
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059172 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A380439.P1384452131606969288

namespace A380439

/-- `char[A059172(1+n)-1]` -/
def P1384452131606969288.Spec : Prop :=
  ∀ n, (P1384452131606969288.a n : ℤ) = A380439 (n + 1)

end A380439

/-! ## A380439.P7282161029024907696

`char[eq[0, A341592(1+n)]]`
-/

namespace A380439.P7282161029024907696
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341592 (1 + n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A380439.P7282161029024907696

namespace A380439

/-- `char[eq[0, A341592(1+n)]]` -/
def P7282161029024907696.Spec : Prop :=
  ∀ n, (P7282161029024907696.a n : ℤ) = A380439 (n + 1)

end A380439

/-! ## A380439.P4026429323807628663

`char[lt[A078615(n+1), n]]`
-/

namespace A380439.P4026429323807628663
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078615 (n + 1)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < (f3 j : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A380439.P4026429323807628663

namespace A380439

/-- `char[lt[A078615(n+1), n]]` -/
def P4026429323807628663.Spec : Prop :=
  ∀ n, (P4026429323807628663.a n : ℤ) = A380439 (n + 1)

end A380439

/-! ## A380439.P17139596522847551136

`char[lt[A007947(n+1)², n]]`
-/

namespace A380439.P17139596522847551136
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (n + 1) ^ 2

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < (f3 j : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A380439.P17139596522847551136

namespace A380439

/-- `char[lt[A007947(n+1)², n]]` -/
def P17139596522847551136.Spec : Prop :=
  ∀ n, (P17139596522847551136.a n : ℤ) = A380439 (n + 1)

end A380439

/-! ## A380439.P10758467214673136958

`A000007(A341592(n+1))`
-/

namespace A380439.P10758467214673136958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 (A341592 (n + 1)).toNat

end

end A380439.P10758467214673136958

namespace A380439

/-- `A000007(A341592(n+1))` -/
def P10758467214673136958.Spec : Prop :=
  ∀ n, P10758467214673136958.a n = A380439 (n + 1)

end A380439

/-! ## A380439.P12704157427481873132

`A380440(n+1)-A227291(n+1)`
-/

namespace A380439.P12704157427481873132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380440 (n + 1) - A227291 (n + 1)

end

end A380439.P12704157427481873132

namespace A380439

/-- `A380440(n+1)-A227291(n+1)` -/
def P12704157427481873132.Spec : Prop :=
  ∀ n, P12704157427481873132.a n = A380439 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12704157427481873132.correct : P12704157427481873132.Spec := by
  intro n
  simp only [A380439, Nat.add_sub_cancel, A380439.P12704157427481873132.a, A380439.P12920491698543119439.f3, A380439.P12920491698543119439.f2, A380439.P12920491698543119439.f4, A380439.P12920491698543119439.f1, A380439.P12920491698543119439.a, A227291, A227291.P15541895303528652524.a, A380440, A380440.P5442109127590069685.a, A000196, A000196.P15434771586934192083.a, A008966, A008966.P18444031257857153223.f1, A008966.P18444031257857153223.a, A010052, A010052.P917763524850441347.f1, A010052.P917763524850441347.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A380439

/-!
# A380440: a(n) = 1 if n has no squarefree divisor d such that d^2 > n, otherwise 0.

The programs for A380440, the canonical program `A380440.P5442109127590069685` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A380440 has offset 1).

The definition of A380440 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A380440.P15412742202236093916

`char[lt[∏{p}[n+1, #]-1, (n+1)/∏{p}[n+1, #]]]`
-/

namespace A380440.P15412742202236093916
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ p ∈ Nat.primeFactors (f3 n), p : ℕ) : ℤ) - 1

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f4 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f5 n), p : ℕ) : ℚ)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℚ) < f4 j) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A380440.P15412742202236093916

namespace A380440

/-- `char[lt[∏{p}[n+1, #]-1, (n+1)/∏{p}[n+1, #]]]` -/
def P15412742202236093916.Spec : Prop :=
  ∀ n, (P15412742202236093916.a n : ℤ) = A380440 (n + 1)

end A380440

/-! ## A380440.P15717289922408868567

`Δ[fp[A341645(n+1)]]`
-/

namespace A380440.P15717289922408868567
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341645 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A380440.P15717289922408868567

namespace A380440

/-- `Δ[fp[A341645(n+1)]]` -/
def P15717289922408868567.Spec : Prop :=
  ∀ n, P15717289922408868567.a n = A380440 (n + 1)

end A380440

/-! ## A380440.P13922204365557077701

`char[A341645(1+n)-1]`
-/

namespace A380440.P13922204365557077701
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341645 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A380440.P13922204365557077701

namespace A380440

/-- `char[A341645(1+n)-1]` -/
def P13922204365557077701.Spec : Prop :=
  ∀ n, (P13922204365557077701.a n : ℤ) = A380440 (n + 1)

end A380440

/-! ## A380440.P12888962593007256743

`char[eq[0, A341595(n+1)]]`
-/

namespace A380440.P12888962593007256743
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341595 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A380440.P12888962593007256743

namespace A380440

/-- `char[eq[0, A341595(n+1)]]` -/
def P12888962593007256743.Spec : Prop :=
  ∀ n, (P12888962593007256743.a n : ℤ) = A380440 (n + 1)

end A380440

/-! ## A380440.P14778250828356563558

`char[∪[A059172(n+1), n²]-1]`
-/

namespace A380440.P14778250828356563558
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059172 (n + 1)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = x) n : ℤ) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A380440.P14778250828356563558

namespace A380440

/-- `char[∪[A059172(n+1), n²]-1]` -/
def P14778250828356563558.Spec : Prop :=
  ∀ n, (P14778250828356563558.a n : ℤ) = A380440 (n + 1)

end A380440

/-! ## A380440.P17028206510687889656

`A000007(A341595(n+1))`
-/

namespace A380440.P17028206510687889656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 (A341595 (n + 1)).toNat

end

end A380440.P17028206510687889656

namespace A380440

/-- `A000007(A341595(n+1))` -/
def P17028206510687889656.Spec : Prop :=
  ∀ n, P17028206510687889656.a n = A380440 (n + 1)

end A380440

/-! ## A380440.P5442109127590069685

`A380439(n+1)+A227291(n+1)`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A380440

/-- `A380439(n+1)+A227291(n+1)` -/
def P5442109127590069685.Spec : Prop :=
  ∀ n, P5442109127590069685.a n = A380440 (n + 1)

theorem P5442109127590069685.correct : P5442109127590069685.Spec := by
  intro n
  simp only [A380440, Nat.add_sub_cancel]

end A380440

/-! ## A380440.P4744434271474183027

`char[n%A003557(n+1)²]`
-/

namespace A380440.P4744434271474183027
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n : ℤ) (A003557 (n + 1) ^ 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A380440.P4744434271474183027

namespace A380440

/-- `char[n%A003557(n+1)²]` -/
def P4744434271474183027.Spec : Prop :=
  ∀ n, (P4744434271474183027.a n : ℤ) = A380440 (n + 1)

end A380440

/-! ## A380440.P10294840821775581118

`A010054(A000430(n+4)*A341595(n+1))`
-/

namespace A380440.P10294840821775581118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 (A000430 (n + 4) * A341595 (n + 1)).toNat

end

end A380440.P10294840821775581118

namespace A380440

/-- `A010054(A000430(n+4)*A341595(n+1))` -/
def P10294840821775581118.Spec : Prop :=
  ∀ n, P10294840821775581118.a n = A380440 (n + 1)

end A380440

/-!
# A380441: Sum of the nonprimes dividing n and the number of distinct primes dividing n.

The programs for A380441, the canonical program `A380441.P1716721751457761727` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A380441 has offset 1).

The definition of A380441 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A380441.P3409231869935299548

`∑{d}[n+1, A005451(#)]`
-/

namespace A380441.P3409231869935299548
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A005451 d

end

end A380441.P3409231869935299548

namespace A380441

/-- `∑{d}[n+1, A005451(#)]` -/
def P3409231869935299548.Spec : Prop :=
  ∀ n, P3409231869935299548.a n = A380441 (n + 1)

end A380441

/-! ## A380441.P1716721751457761727

`A023890(n+1)+A001221(n+1)`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A380441

/-- `A023890(n+1)+A001221(n+1)` -/
def P1716721751457761727.Spec : Prop :=
  ∀ n, P1716721751457761727.a n = A380441 (n + 1)

theorem P1716721751457761727.correct : P1716721751457761727.Spec := by
  intro n
  simp only [A380441, Nat.add_sub_cancel]

end A380441

/-! ## A380441.P7646671255673569828

`A000203(n+1)-A008472(n+1)+A001221(n+1)`
-/

namespace A380441.P7646671255673569828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1) - A008472 (n + 1) + A001221 (n + 1)

end

end A380441.P7646671255673569828

namespace A380441

/-- `A000203(n+1)-A008472(n+1)+A001221(n+1)` -/
def P7646671255673569828.Spec : Prop :=
  ∀ n, P7646671255673569828.a n = A380441 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7646671255673569828.correct : P7646671255673569828.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A380441] [A380441.P7646671255673569828.a, A380441.P1716721751457761727.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A008472, A008472.P6567490011312877583.f1, A008472.P6567490011312877583.a, A023890, A023890.P4514850295399263827.a]

end A380441

/-! ## A380441.P7108389959748949422

`∑{p}[n+1, gcd(n, #)]+∑{d}[n+1, #]-∑{p}[1+n, #]`
-/

namespace A380441.P7108389959748949422
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ p ∈ Nat.primeFactors (f1 n), Nat.gcd n p : ℕ) : ℤ) + (((∑ d ∈ Nat.divisors (f2 n), d : ℕ) : ℤ) - ((∑ p ∈ Nat.primeFactors (f3 n), p : ℕ) : ℤ))

end

end A380441.P7108389959748949422

namespace A380441

/-- `∑{p}[n+1, gcd(n, #)]+∑{d}[n+1, #]-∑{p}[1+n, #]` -/
def P7108389959748949422.Spec : Prop :=
  ∀ n, P7108389959748949422.a n = A380441 (n + 1)

end A380441

/-! ## A380441.P5323474455963217241

`∑{d}[n+1, #]-A055631(n+1)`
-/

namespace A380441.P5323474455963217241
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ) - A055631 (n + 1)

end

end A380441.P5323474455963217241

namespace A380441

/-- `∑{d}[n+1, #]-A055631(n+1)` -/
def P5323474455963217241.Spec : Prop :=
  ∀ n, P5323474455963217241.a n = A380441 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5323474455963217241.correct : P5323474455963217241.Spec := by
  intro n
  simp only [A380441, Nat.add_sub_cancel, A380441.P5323474455963217241.f1, A380441.P5323474455963217241.a, A380441.P1716721751457761727.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A023890, A023890.P4514850295399263827.a, A055631, A055631.P8885936990558110793.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A008472, A008472.P6567490011312877583.f1, A008472.P6567490011312877583.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A380441

/-! ## A380441.P15019748958011963988

`A000203(n+1)-∑{p}[n+1, #-1]`
-/

namespace A380441.P15019748958011963988
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1) - ∑ p ∈ Nat.primeFactors (f1 n), ((p : ℤ) - 1)

end

end A380441.P15019748958011963988

namespace A380441

/-- `A000203(n+1)-∑{p}[n+1, #-1]` -/
def P15019748958011963988.Spec : Prop :=
  ∀ n, P15019748958011963988.a n = A380441 (n + 1)

end A380441

/-! ## A380441.P18036556214582181613

`A023890(n+1)+∑{e}[∏{p}[n+1, #], #]`
-/

namespace A380441.P18036556214582181613
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), p

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023890 (n + 1) + ((∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p : ℕ) : ℤ)

end

end A380441.P18036556214582181613

namespace A380441

/-- `A023890(n+1)+∑{e}[∏{p}[n+1, #], #]` -/
def P18036556214582181613.Spec : Prop :=
  ∀ n, P18036556214582181613.a n = A380441 (n + 1)

end A380441

/-! ## A380441.P1734360812131271592

`A083399(n+1)+A023891(n+1)`
-/

namespace A380441.P1734360812131271592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083399 (n + 1) + A023891 (n + 1)

end

end A380441.P1734360812131271592

namespace A380441

/-- `A083399(n+1)+A023891(n+1)` -/
def P1734360812131271592.Spec : Prop :=
  ∀ n, P1734360812131271592.a n = A380441 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1734360812131271592.correct : P1734360812131271592.Spec := by
  intro n
  simp only [A380441, Nat.add_sub_cancel, A380441.P1734360812131271592.a, A380441.P1716721751457761727.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A023890, A023890.P4514850295399263827.a, A023891, A023891.P8679455862173637145.a, A083399, A083399.P16148020281325742632.a, A000005, A000005.P16091521709108585461.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A008472, A008472.P6567490011312877583.f1, A008472.P6567490011312877583.a, A055212, A055212.P14412881054625885538.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A033273, A033273.P18420659424697249895.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A380441

/-! ## A380441.P7837088359455994030

`A399978(n+1)+A367175(n+1)`
-/

namespace A380441.P7837088359455994030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399978 (n + 1) + A367175 (n + 1)

end

end A380441.P7837088359455994030

namespace A380441

/-- `A399978(n+1)+A367175(n+1)` -/
def P7837088359455994030.Spec : Prop :=
  ∀ n, P7837088359455994030.a n = A380441 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7837088359455994030.correct : P7837088359455994030.Spec := by
  intro n
  simp only [A380441, Nat.add_sub_cancel, A380441.P7837088359455994030.a, A380441.P1716721751457761727.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A023890, A023890.P4514850295399263827.a, A367175, A367175.P9934287224977358039.a, A399978, A399978.P3565571226522649033.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A008472, A008472.P6567490011312877583.f1, A008472.P6567490011312877583.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A380441

/-! ## A380441.P11684656346349213455

`A000203(n+1)-A055631(n+1)`
-/

namespace A380441.P11684656346349213455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1) - A055631 (n + 1)

end

end A380441.P11684656346349213455

namespace A380441

/-- `A000203(n+1)-A055631(n+1)` -/
def P11684656346349213455.Spec : Prop :=
  ∀ n, P11684656346349213455.a n = A380441 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11684656346349213455.correct : P11684656346349213455.Spec := by
  intro n
  simp only [A380441, Nat.add_sub_cancel, A380441.P11684656346349213455.a, A380441.P1716721751457761727.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A023890, A023890.P4514850295399263827.a, A055631, A055631.P8885936990558110793.a, A008472, A008472.P6567490011312877583.f1, A008472.P6567490011312877583.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A380441

/-! ## A380441.P14480292657309808879

`A007503(n+1)-A349215(n+1)`
-/

namespace A380441.P14480292657309808879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007503 (n + 1) - A349215 (n + 1)

end

end A380441.P14480292657309808879

namespace A380441

/-- `A007503(n+1)-A349215(n+1)` -/
def P14480292657309808879.Spec : Prop :=
  ∀ n, P14480292657309808879.a n = A380441 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14480292657309808879.correct : P14480292657309808879.Spec := by
  intro n
  simp only [A380441, Nat.add_sub_cancel, A380441.P14480292657309808879.a, A380441.P1716721751457761727.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A007503, A007503.P13484425310514315912.a, A023890, A023890.P4514850295399263827.a, A349215, A349215.P7117496428552855771.a, A000005, A000005.P16091521709108585461.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A008472, A008472.P6567490011312877583.f1, A008472.P6567490011312877583.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A380441

/-! ## A380441.P9942012786302817834

`A380457(n+1)-A008472(n+1)`
-/

namespace A380441.P9942012786302817834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380457 (n + 1) - A008472 (n + 1)

end

end A380441.P9942012786302817834

namespace A380441

/-- `A380457(n+1)-A008472(n+1)` -/
def P9942012786302817834.Spec : Prop :=
  ∀ n, P9942012786302817834.a n = A380441 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9942012786302817834.correct : P9942012786302817834.Spec := by
  intro n
  simp only [A380441, Nat.add_sub_cancel, A380441.P9942012786302817834.a, A380441.P1716721751457761727.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A008472, A008472.P6567490011312877583.f1, A008472.P6567490011312877583.a, A023890, A023890.P4514850295399263827.a, A380457, A380457.P14810033455213116904.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A380441

/-! ## A380441.P5217506044771518331

`A155085(n+1)-A332775(n+1)`
-/

namespace A380441.P5217506044771518331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155085 (n + 1) - A332775 (n + 1)

end

end A380441.P5217506044771518331

namespace A380441

/-- `A155085(n+1)-A332775(n+1)` -/
def P5217506044771518331.Spec : Prop :=
  ∀ n, P5217506044771518331.a n = A380441 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5217506044771518331.correct : P5217506044771518331.Spec := by
  intro n
  simp only [A380441, Nat.add_sub_cancel, A380441.P5217506044771518331.a, A380441.P1716721751457761727.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A023890, A023890.P4514850295399263827.a, A155085, A155085.P2440965829929837208.a, A332775, A332775.P17459528584474244674.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A008472, A008472.P6567490011312877583.f1, A008472.P6567490011312877583.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A380441

/-! ## A380441.P15453838442713521431

`A001221(n+1)+A284117(n+1)+A178637(n+1)`
-/

namespace A380441.P15453838442713521431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (n + 1) + (A284117 (n + 1) + A178637 (n + 1))

end

end A380441.P15453838442713521431

namespace A380441

/-- `A001221(n+1)+A284117(n+1)+A178637(n+1)` -/
def P15453838442713521431.Spec : Prop :=
  ∀ n, P15453838442713521431.a n = A380441 (n + 1)

end A380441

/-!
# A380443: a(n) = numerator(b(n)), where b(n) = b(n/2)/2 for n even and 1 - b((n-1)/2)/2 for n odd with b(1) = 1.

The programs for A380443, the canonical program `A380443.P11461190223670850565` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A380443 has offset 1).

The definition of A380443 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8191 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A380443.P1222230099685441166

`ceil(A378299(n+1)/2)`
-/

namespace A380443.P1222230099685441166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A378299 (n + 1) : ℚ) / 2⌉

end

end A380443.P1222230099685441166

namespace A380443

/-- `ceil(A378299(n+1)/2)` -/
def P1222230099685441166.Spec : Prop :=
  ∀ n, P1222230099685441166.a n = A380443 (n + 1)

end A380443

/-! ## A380443.P6046421965012423555

`or(1, A006068(A030109(1+n)))`
-/

namespace A380443.P6046421965012423555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A006068 (A030109 (1 + n)).toNat)

end

end A380443.P6046421965012423555

namespace A380443

/-- `or(1, A006068(A030109(1+n)))` -/
def P6046421965012423555.Spec : Prop :=
  ∀ n, P6046421965012423555.a n = A380443 (n + 1)

end A380443

/-! ## A380443.P10104687097099657057

`A119608(A066194(n+2))`
-/

namespace A380443.P10104687097099657057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119608 (A066194 (n + 2)).toNat

end

end A380443.P10104687097099657057

namespace A380443

/-- `A119608(A066194(n+2))` -/
def P10104687097099657057.Spec : Prop :=
  ∀ n, P10104687097099657057.a n = A380443 (n + 1)

end A380443

/-! ## A380443.P11650417449220325619

`A004525(A378299(1+n))`
-/

namespace A380443.P11650417449220325619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A378299 (1 + n)).toNat

end

end A380443.P11650417449220325619

namespace A380443

/-- `A004525(A378299(1+n))` -/
def P11650417449220325619.Spec : Prop :=
  ∀ n, P11650417449220325619.a n = A380443 (n + 1)

end A380443

/-! ## A380443.P11461190223670850565

`A080079(or(1, A341916(n+1)))`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A380443

/-- `A080079(or(1, A341916(n+1)))` -/
def P11461190223670850565.Spec : Prop :=
  ∀ n, P11461190223670850565.a n = A380443 (n + 1)

theorem P11461190223670850565.correct : P11461190223670850565.Spec := by
  intro n
  simp only [A380443, Nat.add_sub_cancel]

end A380443

/-! ## A380443.P5968214672426524659

`A131271(n)-A092436(n+1)`
-/

namespace A380443.P5968214672426524659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131271 n - A092436 (n + 1)

end

end A380443.P5968214672426524659

namespace A380443

/-- `A131271(n)-A092436(n+1)` -/
def P5968214672426524659.Spec : Prop :=
  ∀ n, P5968214672426524659.a n = A380443 (n + 1)

end A380443

/-! ## A380443.P4409096826800445601

`A105670(A049773(n+1))`
-/

namespace A380443.P4409096826800445601
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105670 (A049773 (n + 1)).toNat

end

end A380443.P4409096826800445601

namespace A380443

/-- `A105670(A049773(n+1))` -/
def P4409096826800445601.Spec : Prop :=
  ∀ n, P4409096826800445601.a n = A380443 (n + 1)

end A380443

/-!
# A380444: Sum of the nonprimes dividing n and the squares of the primes dividing n.

The programs for A380444, the canonical program `A380444.P14151293279187532113` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A380444 has offset 1).

The definition of A380444 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A005063, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A380444.P14151293279187532113

`A023890(n+1)+A005063(n+1)`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A380444

/-- `A023890(n+1)+A005063(n+1)` -/
def P14151293279187532113.Spec : Prop :=
  ∀ n, P14151293279187532113.a n = A380444 (n + 1)

theorem P14151293279187532113.correct : P14151293279187532113.Spec := by
  intro n
  simp only [A380444, Nat.add_sub_cancel]

end A380444

/-! ## A380444.P8902146313720752095

`∑{d}[n+1, #*A089026(#)]`
-/

namespace A380444.P8902146313720752095
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d : ℤ) * A089026 d

end

end A380444.P8902146313720752095

namespace A380444

/-- `∑{d}[n+1, #*A089026(#)]` -/
def P8902146313720752095.Spec : Prop :=
  ∀ n, P8902146313720752095.a n = A380444 (n + 1)

end A380444

/-! ## A380444.P3474845306266740792

`A005063(n+1)+∑{d}[n+1, #]-∑{p}[1+n, #]`
-/

namespace A380444.P3474845306266740792
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005063 (n + 1) + (((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ) - ((∑ p ∈ Nat.primeFactors (f2 n), p : ℕ) : ℤ))

end

end A380444.P3474845306266740792

namespace A380444

/-- `A005063(n+1)+∑{d}[n+1, #]-∑{p}[1+n, #]` -/
def P3474845306266740792.Spec : Prop :=
  ∀ n, P3474845306266740792.a n = A380444 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3474845306266740792.correct : P3474845306266740792.Spec := by
  intro n
  simp only [A380444, Nat.add_sub_cancel, A380444.P3474845306266740792.f1, A380444.P3474845306266740792.f2, A380444.P3474845306266740792.a, A380444.P14151293279187532113.a, A005063, A005063.P14493524835340415593.f1, A005063.P14493524835340415593.a, A023890, A023890.P4514850295399263827.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A008472, A008472.P6567490011312877583.f1, A008472.P6567490011312877583.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A380444

/-! ## A380444.P1963470553995519763

`A005063(n+1)+∑{d}[n+1, A191558(#)]`
-/

namespace A380444.P1963470553995519763
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005063 (n + 1) + ∑ d ∈ Nat.divisors (f1 n), A191558 d

end

end A380444.P1963470553995519763

namespace A380444

/-- `A005063(n+1)+∑{d}[n+1, A191558(#)]` -/
def P1963470553995519763.Spec : Prop :=
  ∀ n, P1963470553995519763.a n = A380444 (n + 1)

end A380444

/-! ## A380444.P3922918642088738405

`A005063(n+1)+∑{d}[n+1, #]-A008475(∏{p}[n+1, #])`
-/

namespace A380444.P3922918642088738405
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005063 (n + 1) + (((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ) - A008475 (∏ p ∈ Nat.primeFactors (f2 n), p))

end

end A380444.P3922918642088738405

namespace A380444

/-- `A005063(n+1)+∑{d}[n+1, #]-A008475(∏{p}[n+1, #])` -/
def P3922918642088738405.Spec : Prop :=
  ∀ n, P3922918642088738405.a n = A380444 (n + 1)

end A380444

/-! ## A380444.P9737306699695516101

`A005063(n+1)+A280292(n+1)+A086665(n+1)`
-/

namespace A380444.P9737306699695516101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005063 (n + 1) + (A280292 (n + 1) + A086665 (n + 1))

end

end A380444.P9737306699695516101

namespace A380444

/-- `A005063(n+1)+A280292(n+1)+A086665(n+1)` -/
def P9737306699695516101.Spec : Prop :=
  ∀ n, P9737306699695516101.a n = A380444 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9737306699695516101.correct : P9737306699695516101.Spec := by
  intro n
  simp only [A380444, Nat.add_sub_cancel, A380444.P9737306699695516101.a, A380444.P14151293279187532113.a, A005063, A005063.P14493524835340415593.f1, A005063.P14493524835340415593.a, A023890, A023890.P4514850295399263827.a, A086665, A086665.P3185455482541912894.a, A280292, A280292.P17147228295463227534.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A001414, A001414.P8293929508439252105.f1, A001414.P8293929508439252105.a, A008472, A008472.P6567490011312877583.f1, A008472.P6567490011312877583.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A380444

/-! ## A380444.P2640443904308915086

`A005063(n+1)+A367175(n+1)+A008472(n+1)`
-/

namespace A380444.P2640443904308915086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005063 (n + 1) + (A367175 (n + 1) + A008472 (n + 1))

end

end A380444.P2640443904308915086

namespace A380444

/-- `A005063(n+1)+A367175(n+1)+A008472(n+1)` -/
def P2640443904308915086.Spec : Prop :=
  ∀ n, P2640443904308915086.a n = A380444 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2640443904308915086.correct : P2640443904308915086.Spec := by
  intro n
  simp only [A380444, Nat.add_sub_cancel, A380444.P2640443904308915086.a, A380444.P14151293279187532113.a, A005063, A005063.P14493524835340415593.f1, A005063.P14493524835340415593.a, A008472, A008472.P6567490011312877583.f1, A008472.P6567490011312877583.a, A023890, A023890.P4514850295399263827.a, A367175, A367175.P9934287224977358039.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A380444

/-! ## A380444.P825041616224471712

`A005063(n+1)+A206773(n+1)+A191558(n+1)`
-/

namespace A380444.P825041616224471712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005063 (n + 1) + (A206773 (n + 1) + A191558 (n + 1))

end

end A380444.P825041616224471712

namespace A380444

/-- `A005063(n+1)+A206773(n+1)+A191558(n+1)` -/
def P825041616224471712.Spec : Prop :=
  ∀ n, P825041616224471712.a n = A380444 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P825041616224471712.correct : P825041616224471712.Spec := by
  intro n
  simp only [A380444, Nat.add_sub_cancel, A380444.P825041616224471712.a, A380444.P14151293279187532113.a, A005063, A005063.P14493524835340415593.f1, A005063.P14493524835340415593.a, A023890, A023890.P4514850295399263827.a, A191558, A191558.P14009675995309042097.a, A206773, A206773.P1039150232301474807.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A001065, A001065.P4097147489331274860.a, A008472, A008472.P6567490011312877583.f1, A008472.P6567490011312877583.a, A061397, A061397.P17730824645895443051.a, A105221, A105221.P17719623874901943766.a, A000027, A000027.P10331202704469894836.a, A010051, A010051.P2964579406648181973.f1, A010051.P2964579406648181973.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A380444

/-! ## A380444.P441491459925488106

`A005063(n+1)+A284118(n+1)+A162296(n+1)`
-/

namespace A380444.P441491459925488106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005063 (n + 1) + (A284118 (n + 1) + A162296 (n + 1))

end

end A380444.P441491459925488106

namespace A380444

/-- `A005063(n+1)+A284118(n+1)+A162296(n+1)` -/
def P441491459925488106.Spec : Prop :=
  ∀ n, P441491459925488106.a n = A380444 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P441491459925488106.correct : P441491459925488106.Spec := by
  intro n
  simp only [A380444, Nat.add_sub_cancel, A380444.P441491459925488106.a, A380444.P14151293279187532113.a, A005063, A005063.P14493524835340415593.f1, A005063.P14493524835340415593.a, A023890, A023890.P4514850295399263827.a, A162296, A162296.P12828981685556826858.f1, A162296.P12828981685556826858.f2, A162296.P12828981685556826858.a, A284118, A284118.P3814757859129945566.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A008472, A008472.P6567490011312877583.f1, A008472.P6567490011312877583.a, A048250, A048250.P17960441032552816313.f1, A048250.P17960441032552816313.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A380444

/-! ## A380444.P6639548961459003223

`A005063(n+1)+A284117(n+1)+A178637(n+1)`
-/

namespace A380444.P6639548961459003223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005063 (n + 1) + (A284117 (n + 1) + A178637 (n + 1))

end

end A380444.P6639548961459003223

namespace A380444

/-- `A005063(n+1)+A284117(n+1)+A178637(n+1)` -/
def P6639548961459003223.Spec : Prop :=
  ∀ n, P6639548961459003223.a n = A380444 (n + 1)

end A380444

/-! ## A380444.P1973578692183159276

`A005063(n+1)+A000203(n+1)-A008472(n+1)`
-/

namespace A380444.P1973578692183159276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005063 (n + 1) + (A000203 (n + 1) - A008472 (n + 1))

end

end A380444.P1973578692183159276

namespace A380444

/-- `A005063(n+1)+A000203(n+1)-A008472(n+1)` -/
def P1973578692183159276.Spec : Prop :=
  ∀ n, P1973578692183159276.a n = A380444 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1973578692183159276.correct : P1973578692183159276.Spec := by
  intro n
  simp only [A380444, Nat.add_sub_cancel, A380444.P1973578692183159276.a, A380444.P14151293279187532113.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A005063, A005063.P14493524835340415593.f1, A005063.P14493524835340415593.a, A008472, A008472.P6567490011312877583.f1, A008472.P6567490011312877583.a, A023890, A023890.P4514850295399263827.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A380444

/-! ## A380444.P17262367306577868162

`A001157(n+1)+A023890(n+1)-A189120(n+1)`
-/

namespace A380444.P17262367306577868162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001157 (n + 1) + (A023890 (n + 1) - A189120 (n + 1))

end

end A380444.P17262367306577868162

namespace A380444

/-- `A001157(n+1)+A023890(n+1)-A189120(n+1)` -/
def P17262367306577868162.Spec : Prop :=
  ∀ n, P17262367306577868162.a n = A380444 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17262367306577868162.correct : P17262367306577868162.Spec := by
  intro n
  simp only [A380444, Nat.add_sub_cancel, A380444.P17262367306577868162.a, A380444.P14151293279187532113.a, A001157, A001157.P17878717581134609993.f1, A001157.P17878717581134609993.a, A005063, A005063.P14493524835340415593.f1, A005063.P14493524835340415593.a, A023890, A023890.P4514850295399263827.a, A189120, A189120.P13109880559421340591.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A008472, A008472.P6567490011312877583.f1, A008472.P6567490011312877583.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A380444

/-! ## A380444.P10240605625468210909

`A005063(n+1)+A380441(n+1)-A001221(n+1)`
-/

namespace A380444.P10240605625468210909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005063 (n + 1) + (A380441 (n + 1) - A001221 (n + 1))

end

end A380444.P10240605625468210909

namespace A380444

/-- `A005063(n+1)+A380441(n+1)-A001221(n+1)` -/
def P10240605625468210909.Spec : Prop :=
  ∀ n, P10240605625468210909.a n = A380444 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10240605625468210909.correct : P10240605625468210909.Spec := by
  intro n
  simp only [A380444, Nat.add_sub_cancel, A380444.P10240605625468210909.a, A380444.P14151293279187532113.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A005063, A005063.P14493524835340415593.f1, A005063.P14493524835340415593.a, A023890, A023890.P4514850295399263827.a, A380441, A380441.P1716721751457761727.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A008472, A008472.P6567490011312877583.f1, A008472.P6567490011312877583.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A380444

/-! ## A380444.P14457657101336581571

`A005063(n+1)+A351827(n+1)-A034387(n+1)`
-/

namespace A380444.P14457657101336581571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005063 (n + 1) + (A351827 (n + 1) - A034387 (n + 1))

end

end A380444.P14457657101336581571

namespace A380444

/-- `A005063(n+1)+A351827(n+1)-A034387(n+1)` -/
def P14457657101336581571.Spec : Prop :=
  ∀ n, P14457657101336581571.a n = A380444 (n + 1)

end A380444

/-! ## A380444.P6164331533070430060

`∑{d}[n+1, A103164(#)]`
-/

namespace A380444.P6164331533070430060
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A103164 d

end

end A380444.P6164331533070430060

namespace A380444

/-- `∑{d}[n+1, A103164(#)]` -/
def P6164331533070430060.Spec : Prop :=
  ∀ n, P6164331533070430060.a n = A380444 (n + 1)

end A380444

/-!
# A380445: a(n) = 10*binomial(n,5) + 6*binomial(n,4) + binomial(n,3) + binomial(n,2).

The programs for A380445, the canonical program `A380445.P13803431467737927979` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A380445 has offset 0).

The definition of A380445 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `10*C(n, 5)+6*C(n, 4)+C(n, 3)+C(n, 2)` (program `A380445.P13803431467737927979`, by `A380445.P13803431467737927979.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A380445.P1316994313478398869

`ogf((x^2-2x^3+7x^4+4x^5)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`
-/

namespace A380445.P1316994313478398869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 1, -2, 7, 4] [1, -6, 15, -20, 15, -6, 1] n

end

end A380445.P1316994313478398869

namespace A380445

/-- `ogf((x^2-2x^3+7x^4+4x^5)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P1316994313478398869.Spec : Prop :=
  ∀ n, P1316994313478398869.a n = A380445 n

/-- Found by the tactic `generating_function`. -/
theorem P1316994313478398869.correct : P1316994313478398869.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A380445, Nat.add_sub_cancel, A380445.P1316994313478398869.a, A380445.P13803431467737927979.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A380445

/-! ## A380445.P13803431467737927979

`10*C(n, 5)+6*C(n, 4)+C(n, 3)+C(n, 2)`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A380445

/-- `10*C(n, 5)+6*C(n, 4)+C(n, 3)+C(n, 2)` -/
def P13803431467737927979.Spec : Prop :=
  ∀ n, (P13803431467737927979.a n : ℤ) = A380445 n

theorem P13803431467737927979.correct : P13803431467737927979.Spec := by
  intro n
  simp only [A380445]

end A380445

/-! ## A380445.P7153693712856473084

`n*(n-1)*(n*(n*(n-6)+13)-4)/12`
-/

namespace A380445.P7153693712856473084
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) * ((n : ℤ) * ((n : ℤ) - 6) + 13) - 4) : ℚ) / 12

end

end A380445.P7153693712856473084

namespace A380445

/-- `n*(n-1)*(n*(n*(n-6)+13)-4)/12` -/
def P7153693712856473084.Spec : Prop :=
  ∀ n, P7153693712856473084.a n = (A380445 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P7153693712856473084.correct : P7153693712856473084.Spec := by
  intro n
  simp only [A380445, Nat.add_sub_cancel, A380445.P7153693712856473084.a, A380445.P13803431467737927979.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A380445

/-! ## A380445.P1693323203775039613

`A361474(n)-A007290(n)`
-/

namespace A380445.P1693323203775039613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361474 n - A007290 n

end

end A380445.P1693323203775039613

namespace A380445

/-- `A361474(n)-A007290(n)` -/
def P1693323203775039613.Spec : Prop :=
  ∀ n, P1693323203775039613.a n = A380445 n

/-- Found by the tactic `unfold_references`. -/
theorem P1693323203775039613.correct : P1693323203775039613.Spec := by
  intro n
  simp only [A380445, Nat.add_sub_cancel, A380445.P1693323203775039613.a, A380445.P13803431467737927979.a, A007290, A007290.P9295456119697579818.a, A361474, A361474.P7843649290353159687.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A380445

/-! ## A380445.P11246707102800265922

`(A008911(n)-A326247(n))*(n-1)-A007290(n)`
-/

namespace A380445.P11246707102800265922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A008911 n - A326247 n) * ((n : ℤ) - 1) - A007290 n

end

end A380445.P11246707102800265922

namespace A380445

/-- `(A008911(n)-A326247(n))*(n-1)-A007290(n)` -/
def P11246707102800265922.Spec : Prop :=
  ∀ n, P11246707102800265922.a n = A380445 n

end A380445

/-!
# A380446: Perfect powers k^m, m > 1, omega(k) > 1, such that A053669(k) > A006530(k), where omega = A001221.

The programs for A380446, there is no canonical definition to state claims against.
-/

/-! ## A380446.P18004090836273830421

`∪[A368682(n+1), A380452(n+1)]`
-/

namespace A380446.P18004090836273830421
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368682 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380452 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A380446.P18004090836273830421

/-! ## A380446.P10872303733138482274

`∪[A365308(n+1), A389312(n+1)]`
-/

namespace A380446.P10872303733138482274
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365308 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389312 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A380446.P10872303733138482274

/-! ## A380446.P291351076273079181

`∪[A368682(n+1), A389312(n+1)]`
-/

namespace A380446.P291351076273079181
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368682 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389312 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A380446.P291351076273079181

/-! ## A380446.P1706105377134760058

`∩[A304250(n+1), A369374(n+1)]`
-/

namespace A380446.P1706105377134760058
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304250 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369374 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A380446.P1706105377134760058

/-! ## A380446.P15442886912209138411

`∩[A304250(n+1), A363814(n+1)]`
-/

namespace A380446.P15442886912209138411
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304250 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363814 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A380446.P15442886912209138411

/-! ## A380446.P3899242397489140472

`∩[A124143(n+1), A363814(n+1)]`
-/

namespace A380446.P3899242397489140472
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124143 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363814 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A380446.P3899242397489140472

/-! ## A380446.P6378159705729231176

`∩[A124143(n+1), A369374(n+1)]`
-/

namespace A380446.P6378159705729231176
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124143 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369374 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A380446.P6378159705729231176

/-! ## A380446.P924961860078975708

`∩[A055932(n+1), A353238(n+1)]`
-/

namespace A380446.P924961860078975708
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055932 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353238 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A380446.P924961860078975708

/-! ## A380446.P13509919829663541643

`∩[A304250(n+1), A353238(n+1)]`
-/

namespace A380446.P13509919829663541643
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304250 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353238 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A380446.P13509919829663541643

/-! ## A380446.P6399435552737297865

`∩[A353238(n+1), A363814(n+1)]`
-/

namespace A380446.P6399435552737297865
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353238 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363814 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A380446.P6399435552737297865

/-! ## A380446.P12265228593975458965

`∩[A353238(n+1), A369374(n+1)]`
-/

namespace A380446.P12265228593975458965
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353238 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369374 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A380446.P12265228593975458965

/-! ## A380446.P12545160615965832515

`∩[A353238(n+1), A387901(n+1)]`
-/

namespace A380446.P12545160615965832515
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353238 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387901 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A380446.P12545160615965832515

/-! ## A380446.P12093341568830521792

`∩[A353238(n+1), A398301(n+1)]`
-/

namespace A380446.P12093341568830521792
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353238 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398301 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A380446.P12093341568830521792

/-! ## A380446.P2083879634946152589

`∩[A055932(n+1), A376119(n+1)]`
-/

namespace A380446.P2083879634946152589
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055932 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376119 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A380446.P2083879634946152589

/-! ## A380446.P13205380631853351296

`∩[A304250(n+1), A376119(n+1)]`
-/

namespace A380446.P13205380631853351296
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304250 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376119 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A380446.P13205380631853351296

/-! ## A380446.P11000776221019000775

`∩[A363814(n+1), A376119(n+1)]`
-/

namespace A380446.P11000776221019000775
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363814 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376119 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A380446.P11000776221019000775

/-! ## A380446.P10667302694398503857

`∩[A369374(n+1), A376119(n+1)]`
-/

namespace A380446.P10667302694398503857
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369374 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376119 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A380446.P10667302694398503857

/-! ## A380446.P16357927294348864805

`∩[A376119(n+1), A387901(n+1)]`
-/

namespace A380446.P16357927294348864805
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376119 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387901 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A380446.P16357927294348864805

/-! ## A380446.P4918327819595038416

`∩[A376119(n+1), A398301(n+1)]`
-/

namespace A380446.P4918327819595038416
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376119 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398301 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A380446.P4918327819595038416

/-! ## A380446.P3127182941883091541

`∩[A066312(n+1), A124143(n+1)]`
-/

namespace A380446.P3127182941883091541
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066312 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124143 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A380446.P3127182941883091541

/-!
# A380447: Number of primes dividing n plus n times the number of nonprimes dividing n.

The programs for A380447, the canonical program `A380447.P8742501224369410159` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A380447 has offset 1).

The definition of A380447 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A380447.P2644884864337784137

`∑{d}[n+1, A385313(#)]`
-/

namespace A380447.P2644884864337784137
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A385313 d

end

end A380447.P2644884864337784137

namespace A380447

/-- `∑{d}[n+1, A385313(#)]` -/
def P2644884864337784137.Spec : Prop :=
  ∀ n, P2644884864337784137.a n = A380447 (n + 1)

end A380447

/-! ## A380447.P8742501224369410159

`(n+1)*A000005(n+1)-n*A001221(n+1)`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A380447

/-- `(n+1)*A000005(n+1)-n*A001221(n+1)` -/
def P8742501224369410159.Spec : Prop :=
  ∀ n, P8742501224369410159.a n = A380447 (n + 1)

theorem P8742501224369410159.correct : P8742501224369410159.Spec := by
  intro n
  simp only [A380447, Nat.add_sub_cancel]

end A380447

/-! ## A380447.P5341474783857386168

`A033273(n+1)*n+Δ[A054519(n)]`
-/

namespace A380447.P5341474783857386168
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054519 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033273 (n + 1) * (n : ℤ) + (f1 (n + 1) - f1 n)

end

end A380447.P5341474783857386168

namespace A380447

/-- `A033273(n+1)*n+Δ[A054519(n)]` -/
def P5341474783857386168.Spec : Prop :=
  ∀ n, P5341474783857386168.a n = A380447 (n + 1)

end A380447

/-! ## A380447.P9983529688240837675

`A000005(n+1)+A033273(n+1)*n`
-/

namespace A380447.P9983529688240837675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1) + A033273 (n + 1) * (n : ℤ)

end

end A380447.P9983529688240837675

namespace A380447

/-- `A000005(n+1)+A033273(n+1)*n` -/
def P9983529688240837675.Spec : Prop :=
  ∀ n, P9983529688240837675.a n = A380447 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9983529688240837675.correct : P9983529688240837675.Spec := by
  intro n
  simp only [A380447, Nat.add_sub_cancel, A380447.P9983529688240837675.a, A380447.P8742501224369410159.a, A000005, A000005.P16091521709108585461.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A033273, A033273.P18420659424697249895.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A380447

/-! ## A380447.P14790488026934242460

`A038040(n+1)-A001221(n+1)*n`
-/

namespace A380447.P14790488026934242460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038040 (n + 1) - A001221 (n + 1) * (n : ℤ)

end

end A380447.P14790488026934242460

namespace A380447

/-- `A038040(n+1)-A001221(n+1)*n` -/
def P14790488026934242460.Spec : Prop :=
  ∀ n, P14790488026934242460.a n = A380447 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14790488026934242460.correct : P14790488026934242460.Spec := by
  intro n
  simp only [A380447, Nat.add_sub_cancel, A380447.P14790488026934242460.a, A380447.P8742501224369410159.a, A000005, A000005.P16091521709108585461.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A038040, A038040.P16512896840577774730.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A380447

/-!
# A380449: Sum of the divisors of n plus the number of nonprime divisors of n.

The programs for A380449, the canonical program `A380449.P8792025045371275510` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A380449 has offset 1).

The definition of A380449 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A380449.P3264231263315337990

`∑{d}[n+1, A113636(#)]`
-/

namespace A380449.P3264231263315337990
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A113636 d

end

end A380449.P3264231263315337990

namespace A380449

/-- `∑{d}[n+1, A113636(#)]` -/
def P3264231263315337990.Spec : Prop :=
  ∀ n, P3264231263315337990.a n = A380449 (n + 1)

end A380449

/-! ## A380449.P8792025045371275510

`A000203(n+1)+A033273(n+1)`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A380449

/-- `A000203(n+1)+A033273(n+1)` -/
def P8792025045371275510.Spec : Prop :=
  ∀ n, P8792025045371275510.a n = A380449 (n + 1)

theorem P8792025045371275510.correct : P8792025045371275510.Spec := by
  intro n
  simp only [A380449, Nat.add_sub_cancel]

end A380449

/-! ## A380449.P16794576206237773643

`A000203(n+1)+A000005(n+1)-A001221(n+1)`
-/

namespace A380449.P16794576206237773643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1) + A000005 (n + 1) - A001221 (n + 1)

end

end A380449.P16794576206237773643

namespace A380449

/-- `A000203(n+1)+A000005(n+1)-A001221(n+1)` -/
def P16794576206237773643.Spec : Prop :=
  ∀ n, P16794576206237773643.a n = A380449 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16794576206237773643.correct : P16794576206237773643.Spec := by
  intro n
  simp only [A380449, Nat.add_sub_cancel, A380449.P16794576206237773643.a, A380449.P8792025045371275510.a, A000005, A000005.P16091521709108585461.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A033273, A033273.P18420659424697249895.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A380449

/-! ## A380449.P2272270630708702918

`∑{d}[1+n, #+1]-∑{p}[n+1, gcd(n, #)]`
-/

namespace A380449.P2272270630708702918
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n), (d + 1) : ℕ) : ℤ) - ((∑ p ∈ Nat.primeFactors (f2 n), Nat.gcd n p : ℕ) : ℤ)

end

end A380449.P2272270630708702918

namespace A380449

/-- `∑{d}[1+n, #+1]-∑{p}[n+1, gcd(n, #)]` -/
def P2272270630708702918.Spec : Prop :=
  ∀ n, P2272270630708702918.a n = A380449 (n + 1)

end A380449

/-! ## A380449.P3898789654891720754

`A033273(n+1)+∑{d}[n+1, #]`
-/

namespace A380449.P3898789654891720754
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033273 (n + 1) + ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ)

end

end A380449.P3898789654891720754

namespace A380449

/-- `A033273(n+1)+∑{d}[n+1, #]` -/
def P3898789654891720754.Spec : Prop :=
  ∀ n, P3898789654891720754.a n = A380449 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3898789654891720754.correct : P3898789654891720754.Spec := by
  intro n
  simp only [A380449, Nat.add_sub_cancel, A380449.P3898789654891720754.f1, A380449.P3898789654891720754.a, A380449.P8792025045371275510.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A033273, A033273.P18420659424697249895.a, A000005, A000005.P16091521709108585461.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A380449

/-! ## A380449.P12794038979877271899

`∑{d}[n+1, 1+#]-A001221(n+1)`
-/

namespace A380449.P12794038979877271899
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n), (1 + d) : ℕ) : ℤ) - A001221 (n + 1)

end

end A380449.P12794038979877271899

namespace A380449

/-- `∑{d}[n+1, 1+#]-A001221(n+1)` -/
def P12794038979877271899.Spec : Prop :=
  ∀ n, P12794038979877271899.a n = A380449 (n + 1)

end A380449

/-! ## A380449.P15845906364793065144

`A007503(n+1)-∑{p}[n+1, gcd(n, #)]`
-/

namespace A380449.P15845906364793065144
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007503 (n + 1) - ((∑ p ∈ Nat.primeFactors (f1 n), Nat.gcd n p : ℕ) : ℤ)

end

end A380449.P15845906364793065144

namespace A380449

/-- `A007503(n+1)-∑{p}[n+1, gcd(n, #)]` -/
def P15845906364793065144.Spec : Prop :=
  ∀ n, P15845906364793065144.a n = A380449 (n + 1)

end A380449

/-! ## A380449.P2200934792221346372

`A088580(n+1)+A055212(n+1)`
-/

namespace A380449.P2200934792221346372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088580 (n + 1) + A055212 (n + 1)

end

end A380449.P2200934792221346372

namespace A380449

/-- `A088580(n+1)+A055212(n+1)` -/
def P2200934792221346372.Spec : Prop :=
  ∀ n, P2200934792221346372.a n = A380449 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2200934792221346372.correct : P2200934792221346372.Spec := by
  intro n
  simp only [A380449, Nat.add_sub_cancel, A380449.P2200934792221346372.a, A380449.P8792025045371275510.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A033273, A033273.P18420659424697249895.a, A055212, A055212.P14412881054625885538.a, A088580, A088580.P3089093194242277422.a, A000005, A000005.P16091521709108585461.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A380449

/-! ## A380449.P17512288876343762028

`A349215(n+1)+A023890(n+1)`
-/

namespace A380449.P17512288876343762028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349215 (n + 1) + A023890 (n + 1)

end

end A380449.P17512288876343762028

namespace A380449

/-- `A349215(n+1)+A023890(n+1)` -/
def P17512288876343762028.Spec : Prop :=
  ∀ n, P17512288876343762028.a n = A380449 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17512288876343762028.correct : P17512288876343762028.Spec := by
  intro n
  simp only [A380449, Nat.add_sub_cancel, A380449.P17512288876343762028.a, A380449.P8792025045371275510.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A023890, A023890.P4514850295399263827.a, A033273, A033273.P18420659424697249895.a, A349215, A349215.P7117496428552855771.a, A000005, A000005.P16091521709108585461.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A008472, A008472.P6567490011312877583.f1, A008472.P6567490011312877583.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A380449

/-! ## A380449.P12730659669511185090

`A351519(n+1)+A152991(n+1)`
-/

namespace A380449.P12730659669511185090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351519 (n + 1) + A152991 (n + 1)

end

end A380449.P12730659669511185090

namespace A380449

/-- `A351519(n+1)+A152991(n+1)` -/
def P12730659669511185090.Spec : Prop :=
  ∀ n, P12730659669511185090.a n = A380449 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12730659669511185090.correct : P12730659669511185090.Spec := by
  intro n
  simp only [A380449, Nat.add_sub_cancel, A380449.P12730659669511185090.a, A380449.P8792025045371275510.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A033273, A033273.P18420659424697249895.a, A152991, A152991.P96755729766492902.a, A351519, A351519.P5058596728449047522.a, A000005, A000005.P16091521709108585461.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A380449

/-! ## A380449.P110892068594429627

`A378993(n+1)+A163163(n+1)`
-/

namespace A380449.P110892068594429627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378993 (n + 1) + A163163 (n + 1)

end

end A380449.P110892068594429627

namespace A380449

/-- `A378993(n+1)+A163163(n+1)` -/
def P110892068594429627.Spec : Prop :=
  ∀ n, P110892068594429627.a n = A380449 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P110892068594429627.correct : P110892068594429627.Spec := by
  intro n
  simp only [A380449, Nat.add_sub_cancel, A380449.P110892068594429627.a, A380449.P8792025045371275510.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A033273, A033273.P18420659424697249895.a, A163163, A163163.P5673829929796067677.a, A378993, A378993.P12473165963195423861.a, A000005, A000005.P16091521709108585461.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A380449

/-! ## A380449.P15901146141382398143

`A007503(n+1)-A001221(n+1)`
-/

namespace A380449.P15901146141382398143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007503 (n + 1) - A001221 (n + 1)

end

end A380449.P15901146141382398143

namespace A380449

/-- `A007503(n+1)-A001221(n+1)` -/
def P15901146141382398143.Spec : Prop :=
  ∀ n, P15901146141382398143.a n = A380449 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15901146141382398143.correct : P15901146141382398143.Spec := by
  intro n
  simp only [A380449, Nat.add_sub_cancel, A380449.P15901146141382398143.a, A380449.P8792025045371275510.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A007503, A007503.P13484425310514315912.a, A033273, A033273.P18420659424697249895.a, A000005, A000005.P16091521709108585461.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A380449

/-! ## A380449.P14170207035711653607

`A233541(n+1)-A057859(n+1)`
-/

namespace A380449.P14170207035711653607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233541 (n + 1) - A057859 (n + 1)

end

end A380449.P14170207035711653607

namespace A380449

/-- `A233541(n+1)-A057859(n+1)` -/
def P14170207035711653607.Spec : Prop :=
  ∀ n, P14170207035711653607.a n = A380449 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14170207035711653607.correct : P14170207035711653607.Spec := by
  intro n
  simp only [A380449, Nat.add_sub_cancel, A380449.P14170207035711653607.a, A380449.P8792025045371275510.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A033273, A033273.P18420659424697249895.a, A057859, A057859.P5441024818850006693.a, A233541, A233541.P8613134617587554925.a, A000005, A000005.P16091521709108585461.a, A000010, A000010.P4673923239450215316.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A003557, A003557.P6364735403900941810.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A380449

/-! ## A380449.P17704692454161960178

`A348219(n+1)+A386438(n+1)-A001221(n+1)`
-/

namespace A380449.P17704692454161960178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348219 (n + 1) + (A386438 (n + 1) - A001221 (n + 1))

end

end A380449.P17704692454161960178

namespace A380449

/-- `A348219(n+1)+A386438(n+1)-A001221(n+1)` -/
def P17704692454161960178.Spec : Prop :=
  ∀ n, P17704692454161960178.a n = A380449 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17704692454161960178.correct : P17704692454161960178.Spec := by
  intro n
  simp only [A380449, Nat.add_sub_cancel, A380449.P17704692454161960178.a, A380449.P8792025045371275510.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A033273, A033273.P18420659424697249895.a, A348219, A348219.P15428353027639764716.a, A386438, A386438.P6678444631215707728.a, A000005, A000005.P16091521709108585461.a, A007503, A007503.P13484425310514315912.a, A069359, A069359.P17776763206282082862.f1, A069359.P17776763206282082862.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A380449

/-!
# A380450: Number of integers k such that prime(n) - primorial(k) is prime.

The programs for A380450, there is no canonical definition to state claims against.
-/

/-! ## A380450.P4694639403632784601

`A175933(A000040(n+1))`
-/

namespace A380450.P4694639403632784601
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175933 (A000040 (n + 1)).toNat

end

end A380450.P4694639403632784601

/-! ## A380450.P3113659738188806684

`A023518(A289275(n+1))`
-/

namespace A380450.P3113659738188806684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023518 (A289275 (n + 1)).toNat

end

end A380450.P3113659738188806684

/-! ## A380450.P9743512726498411058

`A319661(A226405(n+1))`
-/

namespace A380450.P9743512726498411058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319661 (A226405 (n + 1)).toNat

end

end A380450.P9743512726498411058

/-! ## A380450.P13611655081242005065

`A082858(A103630(n+1))`
-/

namespace A380450.P13611655081242005065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082858 (A103630 (n + 1)).toNat

end

end A380450.P13611655081242005065

/-! ## A380450.P13807890196093510851

`A400930(A110031(n+1))`
-/

namespace A380450.P13807890196093510851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400930 (A110031 (n + 1)).toNat

end

end A380450.P13807890196093510851

/-!
# A380451: Number of disjoint-path coverings for 2 X n rectangular grids, admitting zero-length paths.

The programs for A380451, the canonical program `A380451.P1299921514057331248` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A380451 has offset 1).

The definition of A380451 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A380451.P8498933711111224055

`ogf((2+x-2x^2+x^3)/(1-7x+4x^2+x^3-x^4))`
-/

namespace A380451.P8498933711111224055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 1, -2, 1] [1, -7, 4, 1, -1] n

end

end A380451.P8498933711111224055

namespace A380451

/-- `ogf((2+x-2x^2+x^3)/(1-7x+4x^2+x^3-x^4))` -/
def P8498933711111224055.Spec : Prop :=
  ∀ n, P8498933711111224055.a n = A380451 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P8498933711111224055.correct : P8498933711111224055.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A380451, Nat.add_sub_cancel, A380451.P8498933711111224055.a, A380451.P1299921514057331248.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A380451

/-! ## A380451.P1299921514057331248

`7*a(n-1)-4*a(n-2)-a(n-3)+a(n-4)` with `a(0)=2, a(1)=15, a(2)=95, a(3)=604`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A380451

/-- `7*a(n-1)-4*a(n-2)-a(n-3)+a(n-4)` -/
def P1299921514057331248.Spec : Prop :=
  ∀ n, P1299921514057331248.a n = A380451 (n + 1)

theorem P1299921514057331248.correct : P1299921514057331248.Spec := by
  intro n
  simp only [A380451, Nat.add_sub_cancel]

end A380451

/-!
# A380452: Perfect powers k^m, m > 1, omega(k) > 1, such that A053669(k) > A006530(k) that are not also products of primorials, where omega = A001221.

The programs for A380452, there is no canonical definition to state claims against.
-/

/-! ## A380452.P5723069569371891220

`∪[A389374(n+1), A389682(n+1)]`
-/

namespace A380452.P5723069569371891220
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389374 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389682 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A380452.P5723069569371891220

/-! ## A380452.P18093447851188163604

`∩[A304250(n+1), A369420(n+1)]`
-/

namespace A380452.P18093447851188163604
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304250 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369420 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A380452.P18093447851188163604

/-! ## A380452.P3910175726672127203

`∩[A369420(n+1), A380446(n+1)]`
-/

namespace A380452.P3910175726672127203
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369420 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380446 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A380452.P3910175726672127203

/-! ## A380452.P13017802265831091288

`∩[A369420(n+1), A389312(n+1)]`
-/

namespace A380452.P13017802265831091288
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369420 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389312 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A380452.P13017802265831091288

/-! ## A380452.P14916374306470636574

`∩[A056808(n+1), A304250(n+1)]`
-/

namespace A380452.P14916374306470636574
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056808 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304250 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A380452.P14916374306470636574

/-! ## A380452.P6600393352780402991

`∩[A056808(n+1), A380446(n+1)]`
-/

namespace A380452.P6600393352780402991
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056808 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380446 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A380452.P6600393352780402991

/-! ## A380452.P9167882738071188011

`∩[A056808(n+1), A389312(n+1)]`
-/

namespace A380452.P9167882738071188011
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056808 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389312 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A380452.P9167882738071188011

/-! ## A380452.P15209373273214499476

`∩[A056808(n+1), A124143(n+1)]`
-/

namespace A380452.P15209373273214499476
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056808 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124143 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A380452.P15209373273214499476

/-! ## A380452.P14286125375571221694

`∩[A124143(n+1), A369420(n+1)]`
-/

namespace A380452.P14286125375571221694
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124143 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369420 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A380452.P14286125375571221694

/-! ## A380452.P6367266595815114129

`∩[A056808(n+1), A353238(n+1)]`
-/

namespace A380452.P6367266595815114129
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056808 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353238 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A380452.P6367266595815114129

/-! ## A380452.P6402205885300370992

`∩[A353238(n+1), A369420(n+1)]`
-/

namespace A380452.P6402205885300370992
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353238 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369420 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A380452.P6402205885300370992

/-! ## A380452.P10478727961102044007

`∩[A056808(n+1), A376119(n+1)]`
-/

namespace A380452.P10478727961102044007
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056808 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376119 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A380452.P10478727961102044007

/-! ## A380452.P17140371531696754133

`∩[A369420(n+1), A376119(n+1)]`
-/

namespace A380452.P17140371531696754133
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369420 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376119 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A380452.P17140371531696754133

/-! ## A380452.P2591049987441017465

`∩[A056808(n+1), A366854(n+1)]`
-/

namespace A380452.P2591049987441017465
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056808 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366854 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A380452.P2591049987441017465

/-! ## A380452.P18061981273398895567

`∩[A056808(n+1), A389864(n+1)]`
-/

namespace A380452.P18061981273398895567
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056808 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389864 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A380452.P18061981273398895567

/-! ## A380452.P11519439939278444968

`∩[A366854(n+1), A369420(n+1)]`
-/

namespace A380452.P11519439939278444968
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366854 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369420 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A380452.P11519439939278444968

/-! ## A380452.P14106229636136270615

`∩[A369420(n+1), A389864(n+1)]`
-/

namespace A380452.P14106229636136270615
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369420 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389864 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A380452.P14106229636136270615

/-! ## A380452.P6014994680591740327

`∩[A056808(n+1), A391416(n+1)]`
-/

namespace A380452.P6014994680591740327
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056808 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391416 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A380452.P6014994680591740327

/-! ## A380452.P17671077541257234034

`∩[A369420(n+1), A391416(n+1)]`
-/

namespace A380452.P17671077541257234034
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369420 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391416 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A380452.P17671077541257234034

/-! ## A380452.P8723510583601028844

`∩[A056808(n+1), A075090(n+1)]`
-/

namespace A380452.P8723510583601028844
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056808 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075090 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A380452.P8723510583601028844

/-!
# A380454: a(n) = 1 if the product of exponents in its prime factorization is greater than 3, otherwise 0.

The programs for A380454, the canonical program `A380454.P17620072490413482272` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A380454 has offset 1).

The definition of A380454 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A359471, A359472, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A380454.P17620072490413482272

`1-(A359471(n+1)+A359472(n+1))`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A380454

/-- `1-(A359471(n+1)+A359472(n+1))` -/
def P17620072490413482272.Spec : Prop :=
  ∀ n, P17620072490413482272.a n = A380454 (n + 1)

theorem P17620072490413482272.correct : P17620072490413482272.Spec := by
  intro n
  simp only [A380454, Nat.add_sub_cancel]

end A380454

/-! ## A380454.P10035695613582667492

`C(3%∏{e}[1+n, #], 3)`
-/

namespace A380454.P10035695613582667492
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (3 % (∏ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p)) 3

end

end A380454.P10035695613582667492

namespace A380454

/-- `C(3%∏{e}[1+n, #], 3)` -/
def P10035695613582667492.Spec : Prop :=
  ∀ n, (P10035695613582667492.a n : ℤ) = A380454 (n + 1)

end A380454

/-! ## A380454.P14135141239061124202

`A000520(∏{e}[n+1, #])`
-/

namespace A380454.P14135141239061124202
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000520 (∏ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p)

end

end A380454.P14135141239061124202

namespace A380454

/-- `A000520(∏{e}[n+1, #])` -/
def P14135141239061124202.Spec : Prop :=
  ∀ n, P14135141239061124202.a n = A380454 (n + 1)

end A380454

/-! ## A380454.P2104592209992555316

`char[lt[1, A347439(n+1)]]`
-/

namespace A380454.P2104592209992555316
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347439 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A380454.P2104592209992555316

namespace A380454

/-- `char[lt[1, A347439(n+1)]]` -/
def P2104592209992555316.Spec : Prop :=
  ∀ n, (P2104592209992555316.a n : ℤ) = A380454 (n + 1)

end A380454

/-! ## A380454.P18348446397796554617

`char[lt[2, A046951(n+1)]]`
-/

namespace A380454.P18348446397796554617
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046951 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A380454.P18348446397796554617

namespace A380454

/-- `char[lt[2, A046951(n+1)]]` -/
def P18348446397796554617.Spec : Prop :=
  ∀ n, (P18348446397796554617.a n : ℤ) = A380454 (n + 1)

end A380454

/-! ## A380454.P12344483493449612526

`A244118(C(3, ∏{e}[n+1, #]))`
-/

namespace A380454.P12344483493449612526
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244118 (Nat.choose 3 (∏ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p))

end

end A380454.P12344483493449612526

namespace A380454

/-- `A244118(C(3, ∏{e}[n+1, #]))` -/
def P12344483493449612526.Spec : Prop :=
  ∀ n, P12344483493449612526.a n = A380454 (n + 1)

end A380454

/-! ## A380454.P10245606024186193737

`A364693(A046951(n+1)²)`
-/

namespace A380454.P10245606024186193737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364693 (A046951 (n + 1) ^ 2).toNat

end

end A380454.P10245606024186193737

namespace A380454

/-- `A364693(A046951(n+1)²)` -/
def P10245606024186193737.Spec : Prop :=
  ∀ n, P10245606024186193737.a n = A380454 (n + 1)

end A380454

/-! ## A380454.P754292012806900871

`round(∑{#}[n, floor((n+1)/(#+1)²)-floor(n/(#+1)²)]/6)`
-/

namespace A380454.P754292012806900871
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((∑ k ∈ Finset.range (f1 n + 1), (⌊(n + 1 : ℚ) / ((k + 1) ^ 2 : ℚ)⌋ - ⌊(n : ℚ) / ((k + 1) ^ 2 : ℚ)⌋) : ℤ) : ℚ) / 6)

end

end A380454.P754292012806900871

namespace A380454

/-- `round(∑{#}[n, floor((n+1)/(#+1)²)-floor(n/(#+1)²)]/6)` -/
def P754292012806900871.Spec : Prop :=
  ∀ n, P754292012806900871.a n = A380454 (n + 1)

end A380454

/-! ## A380454.P17317640555098134459

`col(2%∑{#}[n, floor((n+1)/(#+1)²)-floor(n/(#+1)²)])`
-/

namespace A380454.P17317640555098134459
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (Int.tmod 2 (∑ k ∈ Finset.range (f1 n + 1), (⌊(n + 1 : ℚ) / ((k + 1) ^ 2 : ℚ)⌋ - ⌊(n : ℚ) / ((k + 1) ^ 2 : ℚ)⌋))).toNat

end

end A380454.P17317640555098134459

namespace A380454

/-- `col(2%∑{#}[n, floor((n+1)/(#+1)²)-floor(n/(#+1)²)])` -/
def P17317640555098134459.Spec : Prop :=
  ∀ n, (P17317640555098134459.a n : ℤ) = A380454 (n + 1)

end A380454

/-! ## A380454.P15451995600750847222

`floor(log(A344417(n+1)))`
-/

namespace A380454.P15451995600750847222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.log (A344417 (n + 1) : ℝ)⌋

end

end A380454.P15451995600750847222

namespace A380454

/-- `floor(log(A344417(n+1)))` -/
def P15451995600750847222.Spec : Prop :=
  ∀ n, P15451995600750847222.a n = A380454 (n + 1)

end A380454

/-!
# A380456: Perfect powers k^m, m > 1, omega(k) > 1, such that A053669(k) < A006530(k), where omega = A001221.

The programs for A380456, there is no canonical definition to state claims against.
-/

/-! ## A380456.P598174572446022909

`∪[A365745(n+1), A390180(n+1)]`
-/

namespace A380456.P598174572446022909
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365745 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390180 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A380456.P598174572446022909

/-! ## A380456.P16496840611163112787

`∩[A001597(1+n), A369417(n+1)]`
-/

namespace A380456.P16496840611163112787
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001597 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369417 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A380456.P16496840611163112787

/-! ## A380456.P13119386681444577

`∩[A131605(n+1), A369417(n+1)]`
-/

namespace A380456.P13119386681444577
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131605 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369417 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A380456.P13119386681444577

/-! ## A380456.P15809460106705083315

`∩[A369417(n+1), A377702(n+1)]`
-/

namespace A380456.P15809460106705083315
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369417 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377702 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A380456.P15809460106705083315

/-! ## A380456.P3234598332013406907

`∩[A369417(n+1), A387620(n+1)]`
-/

namespace A380456.P3234598332013406907
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369417 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387620 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A380456.P3234598332013406907

/-! ## A380456.P5126373560608055373

`∩[A369417(n+1), A396856(n+1)]`
-/

namespace A380456.P5126373560608055373
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369417 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396856 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A380456.P5126373560608055373

/-! ## A380456.P3084301062773273742

`∩[A001597(n+1), A368089(n+1)]`
-/

namespace A380456.P3084301062773273742
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001597 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368089 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A380456.P3084301062773273742

/-! ## A380456.P5368108390007271933

`∩[A002760(n+1), A368089(n+1)]`
-/

namespace A380456.P5368108390007271933
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002760 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368089 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A380456.P5368108390007271933

/-! ## A380456.P12192123278670984765

`filter[A368089(n+1), A075802(#)]`
-/

namespace A380456.P12192123278670984765
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368089 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A075802 (f1 j).toNat = 1) n)

end

end A380456.P12192123278670984765

/-! ## A380456.P4004022559389822951

`filter[A369417(n+1), A075802(#)]`
-/

namespace A380456.P4004022559389822951
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369417 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A075802 (f1 j).toNat = 1) n)

end

end A380456.P4004022559389822951

/-!
# A380457: Sum of divisors of n plus the number of distinct prime divisors of n: a(n) = sigma(n) + omega(n).

The programs for A380457, the canonical program `A380457.P14810033455213116904` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A380457 has offset 1).

The definition of A380457 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000203(n+1)+A001221(n+1)` (program `A380457.P14810033455213116904`, by `A380457.P14810033455213116904.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A380457.P14246501976834037998

`∑{d}[n+1, A014683(#)]`
-/

namespace A380457.P14246501976834037998
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A014683 d

end

end A380457.P14246501976834037998

namespace A380457

/-- `∑{d}[n+1, A014683(#)]` -/
def P14246501976834037998.Spec : Prop :=
  ∀ n, P14246501976834037998.a n = A380457 (n + 1)

end A380457

/-! ## A380457.P14810033455213116904

`A000203(n+1)+A001221(n+1)`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A380457

/-- `A000203(n+1)+A001221(n+1)` -/
def P14810033455213116904.Spec : Prop :=
  ∀ n, P14810033455213116904.a n = A380457 (n + 1)

theorem P14810033455213116904.correct : P14810033455213116904.Spec := by
  intro n
  simp only [A380457, Nat.add_sub_cancel]

end A380457

/-! ## A380457.P14148662564197915778

`∑{p}[n+1, gcd(n, #)]+∑{d}[n+1, #]`
-/

namespace A380457.P14148662564197915778
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), Nat.gcd n p + ∑ d ∈ Nat.divisors (f2 n), d

end

end A380457.P14148662564197915778

namespace A380457

/-- `∑{p}[n+1, gcd(n, #)]+∑{d}[n+1, #]` -/
def P14148662564197915778.Spec : Prop :=
  ∀ n, (P14148662564197915778.a n : ℤ) = A380457 (n + 1)

end A380457

/-! ## A380457.P770246484299134453

`∑{e}[∏{p}[n+1, #], #]+∑{d}[n+1, #]`
-/

namespace A380457.P770246484299134453
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), p

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p + ∑ d ∈ Nat.divisors (f3 n), d

end

end A380457.P770246484299134453

namespace A380457

/-- `∑{e}[∏{p}[n+1, #], #]+∑{d}[n+1, #]` -/
def P770246484299134453.Spec : Prop :=
  ∀ n, (P770246484299134453.a n : ℤ) = A380457 (n + 1)

end A380457

/-! ## A380457.P9617930961279509500

`∑{p}[n+1, ceil(1/#)]+∑{d}[n+1, #]`
-/

namespace A380457.P9617930961279509500
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), ⌈1 / (p : ℚ)⌉ + ((∑ d ∈ Nat.divisors (f2 n), d : ℕ) : ℤ)

end

end A380457.P9617930961279509500

namespace A380457

/-- `∑{p}[n+1, ceil(1/#)]+∑{d}[n+1, #]` -/
def P9617930961279509500.Spec : Prop :=
  ∀ n, P9617930961279509500.a n = A380457 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9617930961279509500.correct : P9617930961279509500.Spec := by
  intro n
  simp only [A380457, Nat.add_sub_cancel, A380457.P9617930961279509500.f1, A380457.P9617930961279509500.f2, A380457.P9617930961279509500.a, A380457.P14810033455213116904.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A380457

/-! ## A380457.P13172710713454080915

`∑{e}[n+1, ceil(1/#)]+∑{d}[n+1, #]`
-/

namespace A380457.P13172710713454080915
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), ⌈1 / (Nat.factorization (f1 n) p : ℚ)⌉ + ((∑ d ∈ Nat.divisors (f2 n), d : ℕ) : ℤ)

end

end A380457.P13172710713454080915

namespace A380457

/-- `∑{e}[n+1, ceil(1/#)]+∑{d}[n+1, #]` -/
def P13172710713454080915.Spec : Prop :=
  ∀ n, P13172710713454080915.a n = A380457 (n + 1)

end A380457

/-! ## A380457.P4596311897555501625

`∑{d}[n+1, #]+floor(∑{p}[n+1, root(2, #)])`
-/

namespace A380457.P4596311897555501625
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ) + ⌊∑ p ∈ Nat.primeFactors (f2 n), (2 : ℝ) ^ (1 / (p : ℝ))⌋

end

end A380457.P4596311897555501625

namespace A380457

/-- `∑{d}[n+1, #]+floor(∑{p}[n+1, root(2, #)])` -/
def P4596311897555501625.Spec : Prop :=
  ∀ n, P4596311897555501625.a n = A380457 (n + 1)

end A380457

/-! ## A380457.P7043344126527835190

`∑{d}[n+1, #]+ceil(∑{p}[n+1, root(γ, #)])`
-/

namespace A380457.P7043344126527835190
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ) + ⌈∑ p ∈ Nat.primeFactors (f2 n), Real.eulerMascheroniConstant ^ (1 / (p : ℝ))⌉

end

end A380457.P7043344126527835190

namespace A380457

/-- `∑{d}[n+1, #]+ceil(∑{p}[n+1, root(γ, #)])` -/
def P7043344126527835190.Spec : Prop :=
  ∀ n, P7043344126527835190.a n = A380457 (n + 1)

end A380457

/-! ## A380457.P1473501711237549367

`∑{p}[n+1, #+1]+∑{d}[n+1, #]-∑{p}[1+n, #]`
-/

namespace A380457.P1473501711237549367
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ p ∈ Nat.primeFactors (f1 n), (p + 1) : ℕ) : ℤ) + (((∑ d ∈ Nat.divisors (f2 n), d : ℕ) : ℤ) - ((∑ p ∈ Nat.primeFactors (f3 n), p : ℕ) : ℤ))

end

end A380457.P1473501711237549367

namespace A380457

/-- `∑{p}[n+1, #+1]+∑{d}[n+1, #]-∑{p}[1+n, #]` -/
def P1473501711237549367.Spec : Prop :=
  ∀ n, P1473501711237549367.a n = A380457 (n + 1)

end A380457

/-! ## A380457.P311402089983070750

`A001221(n+1)+∑{d}[n+1, #]`
-/

namespace A380457.P311402089983070750
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (n + 1) + ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ)

end

end A380457.P311402089983070750

namespace A380457

/-- `A001221(n+1)+∑{d}[n+1, #]` -/
def P311402089983070750.Spec : Prop :=
  ∀ n, P311402089983070750.a n = A380457 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P311402089983070750.correct : P311402089983070750.Spec := by
  intro n
  simp only [A380457, Nat.add_sub_cancel, A380457.P311402089983070750.f1, A380457.P311402089983070750.a, A380457.P14810033455213116904.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A380457

/-! ## A380457.P6161657238079643213

`∑{d}[n+1, #]+log2(A034444(n+1))`
-/

namespace A380457.P6161657238079643213
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℝ) + Real.logb 2 (A034444 (n + 1) : ℝ)

end

end A380457.P6161657238079643213

namespace A380457

/-- `∑{d}[n+1, #]+log2(A034444(n+1))` -/
def P6161657238079643213.Spec : Prop :=
  ∀ n, P6161657238079643213.a n = (A380457 (n + 1) : ℝ)

end A380457

/-! ## A380457.P10321724551378832336

`∑{e}[∏{p}[n+1, #], #]+Δ[A160664(n)]`
-/

namespace A380457.P10321724551378832336
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), p

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160664 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p : ℕ) : ℤ) + (f3 (n + 1) - f3 n)

end

end A380457.P10321724551378832336

namespace A380457

/-- `∑{e}[∏{p}[n+1, #], #]+Δ[A160664(n)]` -/
def P10321724551378832336.Spec : Prop :=
  ∀ n, P10321724551378832336.a n = A380457 (n + 1)

end A380457

/-! ## A380457.P13602103914938163929

`A000203(n+1)+∑{p}[n+1, gcd(n, #)]`
-/

namespace A380457.P13602103914938163929
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1) + ((∑ p ∈ Nat.primeFactors (f1 n), Nat.gcd n p : ℕ) : ℤ)

end

end A380457.P13602103914938163929

namespace A380457

/-- `A000203(n+1)+∑{p}[n+1, gcd(n, #)]` -/
def P13602103914938163929.Spec : Prop :=
  ∀ n, P13602103914938163929.a n = A380457 (n + 1)

end A380457

/-! ## A380457.P1194591490614610094

`∑{d}[n+1, #]-∑{p}[n+1, A008683(#)]`
-/

namespace A380457.P1194591490614610094
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ) - ∑ p ∈ Nat.primeFactors (f2 n), A008683 p

end

end A380457.P1194591490614610094

namespace A380457

/-- `∑{d}[n+1, #]-∑{p}[n+1, A008683(#)]` -/
def P1194591490614610094.Spec : Prop :=
  ∀ n, P1194591490614610094.a n = A380457 (n + 1)

end A380457

/-! ## A380457.P4985909735853788539

`A001221(n+1)+Δ[A160664(n)]`
-/

namespace A380457.P4985909735853788539
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160664 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (n + 1) + (f1 (n + 1) - f1 n)

end

end A380457.P4985909735853788539

namespace A380457

/-- `A001221(n+1)+Δ[A160664(n)]` -/
def P4985909735853788539.Spec : Prop :=
  ∀ n, P4985909735853788539.a n = A380457 (n + 1)

end A380457

/-! ## A380457.P2241579947719343227

`A057859(n+1)+A051612(n+1)`
-/

namespace A380457.P2241579947719343227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057859 (n + 1) + A051612 (n + 1)

end

end A380457.P2241579947719343227

namespace A380457

/-- `A057859(n+1)+A051612(n+1)` -/
def P2241579947719343227.Spec : Prop :=
  ∀ n, P2241579947719343227.a n = A380457 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2241579947719343227.correct : P2241579947719343227.Spec := by
  intro n
  simp only [A380457, Nat.add_sub_cancel, A380457.P2241579947719343227.a, A380457.P14810033455213116904.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A051612, A051612.P4135239823752248514.a, A057859, A057859.P5441024818850006693.a, A000010, A000010.P4673923239450215316.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A380457

/-! ## A380457.P765820182972963196

`A163523(n+1)+A065608(n+1)`
-/

namespace A380457.P765820182972963196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163523 (n + 1) + A065608 (n + 1)

end

end A380457.P765820182972963196

namespace A380457

/-- `A163523(n+1)+A065608(n+1)` -/
def P765820182972963196.Spec : Prop :=
  ∀ n, P765820182972963196.a n = A380457 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P765820182972963196.correct : P765820182972963196.Spec := by
  intro n
  simp only [A380457, Nat.add_sub_cancel, A380457.P765820182972963196.a, A380457.P14810033455213116904.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A065608, A065608.P12445239359989980431.a, A163523, A163523.P17500706477665394313.a, A000005, A000005.P16091521709108585461.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A380457

/-! ## A380457.P963039744227588582

`A229109(n+1)+A001065(n+1)`
-/

namespace A380457.P963039744227588582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229109 (n + 1) + A001065 (n + 1)

end

end A380457.P963039744227588582

namespace A380457

/-- `A229109(n+1)+A001065(n+1)` -/
def P963039744227588582.Spec : Prop :=
  ∀ n, P963039744227588582.a n = A380457 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P963039744227588582.correct : P963039744227588582.Spec := by
  intro n
  simp only [A380457, Nat.add_sub_cancel, A380457.P963039744227588582.a, A380457.P14810033455213116904.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A001065, A001065.P4097147489331274860.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A229109, A229109.P7396241872602068631.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A380457

/-! ## A380457.P2951218405752544469

`A380441(n+1)+A008472(n+1)`
-/

namespace A380457.P2951218405752544469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380441 (n + 1) + A008472 (n + 1)

end

end A380457.P2951218405752544469

namespace A380457

/-- `A380441(n+1)+A008472(n+1)` -/
def P2951218405752544469.Spec : Prop :=
  ∀ n, P2951218405752544469.a n = A380457 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2951218405752544469.correct : P2951218405752544469.Spec := by
  intro n
  simp only [A380457, Nat.add_sub_cancel, A380457.P2951218405752544469.a, A380457.P14810033455213116904.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A008472, A008472.P6567490011312877583.f1, A008472.P6567490011312877583.a, A380441, A380441.P1716721751457761727.a, A023890, A023890.P4514850295399263827.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A380457

/-! ## A380457.P1994562638895481814

`A399978(n+1)+A023890(n+1)`
-/

namespace A380457.P1994562638895481814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399978 (n + 1) + A023890 (n + 1)

end

end A380457.P1994562638895481814

namespace A380457

/-- `A399978(n+1)+A023890(n+1)` -/
def P1994562638895481814.Spec : Prop :=
  ∀ n, P1994562638895481814.a n = A380457 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1994562638895481814.correct : P1994562638895481814.Spec := by
  intro n
  simp only [A380457, Nat.add_sub_cancel, A380457.P1994562638895481814.a, A380457.P14810033455213116904.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A023890, A023890.P4514850295399263827.a, A399978, A399978.P3565571226522649033.a, A008472, A008472.P6567490011312877583.f1, A008472.P6567490011312877583.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A380457

/-!
# A380458: Characteristic function of A337533 (union of {1} with nonsquares whose square part's square root is in the sequence).

The programs for A380458, the canonical program `A380458.P7180702667062546524` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A380458 has offset 1).

The definition of A380458 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A267116, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A380458.P7180702667062546524

`A209229(1+A267116(n+1))`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A380458

/-- `A209229(1+A267116(n+1))` -/
def P7180702667062546524.Spec : Prop :=
  ∀ n, P7180702667062546524.a n = A380458 (n + 1)

theorem P7180702667062546524.correct : P7180702667062546524.Spec := by
  intro n
  simp only [A380458, Nat.add_sub_cancel]

end A380458

/-! ## A380458.P1753665172692317488

`Δ[fp[A337533(n+1)]]`
-/

namespace A380458.P1753665172692317488
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337533 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A380458.P1753665172692317488

namespace A380458

/-- `Δ[fp[A337533(n+1)]]` -/
def P1753665172692317488.Spec : Prop :=
  ∀ n, P1753665172692317488.a n = A380458 (n + 1)

end A380458

/-! ## A380458.P85317353808613573

`char[A337533(1+n)-1]`
-/

namespace A380458.P85317353808613573
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337533 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A380458.P85317353808613573

namespace A380458

/-- `char[A337533(1+n)-1]` -/
def P85317353808613573.Spec : Prop :=
  ∀ n, (P85317353808613573.a n : ℤ) = A380458 (n + 1)

end A380458

/-! ## A380458.P16509446863977444278

`A036987(A267116(n+1))`
-/

namespace A380458.P16509446863977444278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036987 (A267116 (n + 1)).toNat

end

end A380458.P16509446863977444278

namespace A380458

/-- `A036987(A267116(n+1))` -/
def P16509446863977444278.Spec : Prop :=
  ∀ n, P16509446863977444278.a n = A380458 (n + 1)

end A380458

/-! ## A380458.P10801869500860462140

`A341629(A293442(n+1))`
-/

namespace A380458.P10801869500860462140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341629 (A293442 (n + 1)).toNat

end

end A380458.P10801869500860462140

namespace A380458

/-- `A341629(A293442(n+1))` -/
def P10801869500860462140.Spec : Prop :=
  ∀ n, P10801869500860462140.a n = A380458 (n + 1)

end A380458

/-! ## A380458.P10794771268736715146

`1-A005087(A267116(n+1)+1)`
-/

namespace A380458.P10794771268736715146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A005087 (A267116 (n + 1) + 1).toNat

end

end A380458.P10794771268736715146

namespace A380458

/-- `1-A005087(A267116(n+1)+1)` -/
def P10794771268736715146.Spec : Prop :=
  ∀ n, P10794771268736715146.a n = A380458 (n + 1)

end A380458

/-! ## A380458.P587895832774947884

`A008683(n+1)^A267445(A267116(n+1))`
-/

namespace A380458.P587895832774947884
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008683 (n + 1) : ℚ) ^ (A267445 (A267116 (n + 1)).toNat : ℤ)

end

end A380458.P587895832774947884

namespace A380458

/-- `A008683(n+1)^A267445(A267116(n+1))` -/
def P587895832774947884.Spec : Prop :=
  ∀ n, P587895832774947884.a n = (A380458 (n + 1) : ℚ)

end A380458

/-! ## A380458.P5155780120101005543

`char[comp[A337534(n+1)-1]]`
-/

namespace A380458.P5155780120101005543
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337534 (n + 1) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A380458.P5155780120101005543

namespace A380458

/-- `char[comp[A337534(n+1)-1]]` -/
def P5155780120101005543.Spec : Prop :=
  ∀ n, (P5155780120101005543.a n : ℤ) = A380458 (n + 1)

end A380458

/-! ## A380458.P17300648795458921869

`A286561(A293442(A293515(A293442(A293514(n+1)))))`
-/

namespace A380458.P17300648795458921869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286561 (A293442 (A293515 (A293442 (A293514 (n + 1)).toNat).toNat).toNat).toNat

end

end A380458.P17300648795458921869

namespace A380458

/-- `A286561(A293442(A293515(A293442(A293514(n+1)))))` -/
def P17300648795458921869.Spec : Prop :=
  ∀ n, P17300648795458921869.a n = A380458 (n + 1)

end A380458

/-! ## A380458.P10904247819299743208

`A195376(A111220(n+1))`
-/

namespace A380458.P10904247819299743208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195376 (A111220 (n + 1)).toNat

end

end A380458.P10904247819299743208

namespace A380458

/-- `A195376(A111220(n+1))` -/
def P10904247819299743208.Spec : Prop :=
  ∀ n, P10904247819299743208.a n = A380458 (n + 1)

end A380458

/-!
# A380461: Number of edge covers of fan graph F_{2,n}.

The programs for A380461, the canonical program `A380461.P16570049536452660435` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A380461 has offset 1).

The definition of A380461 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A380461.P16570049536452660435

`ogf((1+5x+2x^2)/(1-11x+24x^2+21x^3-33x^4-34x^5-8x^6))`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A380461

/-- `ogf((1+5x+2x^2)/(1-11x+24x^2+21x^3-33x^4-34x^5-8x^6))` -/
def P16570049536452660435.Spec : Prop :=
  ∀ n, P16570049536452660435.a n = A380461 (n + 1)

theorem P16570049536452660435.correct : P16570049536452660435.Spec := by
  intro n
  simp only [A380461, Nat.add_sub_cancel]

end A380461

/-!
# A380463: Partial sums of floor(n^2/13).

The programs for A380463, the canonical program `A380463.P8107257363111476203` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A380463 has offset 0).

The definition of A380463 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A380463.P8107257363111476203

`ogf((x^4-x^5+x^6+x^9-x^10+x^11)/(1-3x+3x^2-x^3-x^13+3x^14-3x^15+x^16))`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A380463

/-- `ogf((x^4-x^5+x^6+x^9-x^10+x^11)/(1-3x+3x^2-x^3-x^13+3x^14-3x^15+x^16))` -/
def P8107257363111476203.Spec : Prop :=
  ∀ n, P8107257363111476203.a n = A380463 n

theorem P8107257363111476203.correct : P8107257363111476203.Spec := by
  intro n
  simp only [A380463]

end A380463

/-! ## A380463.P17587869149114463108

`∑[floor(n²/13)]`
-/

namespace A380463.P17587869149114463108
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n ^ 2 : ℚ) / 13⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A380463.P17587869149114463108

namespace A380463

/-- `∑[floor(n²/13)]` -/
def P17587869149114463108.Spec : Prop :=
  ∀ n, P17587869149114463108.a n = A380463 n

end A380463

/-! ## A380463.P17550283871441145957

`A347697(A005043(n))`
-/

namespace A380463.P17550283871441145957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347697 (A005043 n).toNat

end

end A380463.P17550283871441145957

namespace A380463

/-- `A347697(A005043(n))` -/
def P17550283871441145957.Spec : Prop :=
  ∀ n, P17550283871441145957.a n = A380463 n

end A380463

/-! ## A380463.P16806317500843003268

`A340203(A302016(n))`
-/

namespace A380463.P16806317500843003268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340203 (A302016 n).toNat

end

end A380463.P16806317500843003268

namespace A380463

/-- `A340203(A302016(n))` -/
def P16806317500843003268.Spec : Prop :=
  ∀ n, P16806317500843003268.a n = A380463 n

end A380463

/-!
# A380467: a(n) = 1 if A380459(n) has no divisors of form p^p, otherwise 0.

The programs for A380467, there is no canonical definition to state claims against.
-/

/-! ## A380467.P9040408637254520369

`A008966(n+1)-A380469(n+1)`
-/

namespace A380467.P9040408637254520369
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008966 (n + 1) - A380469 (n + 1)

end

end A380467.P9040408637254520369

/-! ## A380467.P4296309053392640022

`Δ[fp[A380468(n+1)]]`
-/

namespace A380467.P4296309053392640022
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380468 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A380467.P4296309053392640022

/-! ## A380467.P6672150285578231153

`floor(1/A380528(1+n))`
-/

namespace A380467.P6672150285578231153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊1 / (A380528 (1 + n) : ℚ)⌋

end

end A380467.P6672150285578231153

/-! ## A380467.P5827375911482560567

`char[A380468(1+n)-1]`
-/

namespace A380467.P5827375911482560567
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380468 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A380467.P5827375911482560567

/-! ## A380467.P240370743606350155

`col(C(2, A380528(n+1)))`
-/

namespace A380467.P240370743606350155
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (Nat.choose 2 (A380528 (n + 1)).toNat)

end

end A380467.P240370743606350155

/-! ## A380467.P4603714302842532212

`and(1, 6^A400157(n+1))`
-/

namespace A380467.P4603714302842532212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (SequenceMachineLib.roundAway ((6 : ℚ) ^ (A400157 (n + 1) : ℤ)))

end

end A380467.P4603714302842532212

/-! ## A380467.P14238969241814386479

`A003849(A380528(n+1))`
-/

namespace A380467.P14238969241814386479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003849 (A380528 (n + 1)).toNat

end

end A380467.P14238969241814386479

/-! ## A380467.P4268096454648538635

`A380477(A005451(n+1))`
-/

namespace A380467.P4268096454648538635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380477 (A005451 (n + 1)).toNat

end

end A380467.P4268096454648538635

/-! ## A380467.P17347644180820895016

`A008966(A380528(n+1)²)`
-/

namespace A380467.P17347644180820895016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008966 (A380528 (n + 1) ^ 2).toNat

end

end A380467.P17347644180820895016

/-! ## A380467.P3963359981437830341

`2-A380528(A380528(n+1)²)`
-/

namespace A380467.P3963359981437830341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A380528 (A380528 (n + 1) ^ 2).toNat

end

end A380467.P3963359981437830341

/-! ## A380467.P4457661104912904713

`A380477(n+1)+A010051(n+1)`
-/

namespace A380467.P4457661104912904713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380477 (n + 1) + A010051 (n + 1)

end

end A380467.P4457661104912904713

/-! ## A380467.P10656356711319316998

`A380477(n+1)+A063524(A003415(n+1))`
-/

namespace A380467.P10656356711319316998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380477 (n + 1) + A063524 (A003415 (n + 1)).toNat

end

end A380467.P10656356711319316998

/-! ## A380467.P5674402122829979854

`A063524(A380477(n+1)+A349394(n+1))`
-/

namespace A380467.P5674402122829979854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063524 (A380477 (n + 1) + A349394 (n + 1)).toNat

end

end A380467.P5674402122829979854

/-! ## A380467.P1388078476959208237

`A380477(n+1)+A063524(A349619(n+1))`
-/

namespace A380467.P1388078476959208237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380477 (n + 1) + A063524 (A349619 (n + 1)).toNat

end

end A380467.P1388078476959208237

/-! ## A380467.P18249415255621401998

`A359550(A380459(A380528(n+1)²))`
-/

namespace A380467.P18249415255621401998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359550 (A380459 (A380528 (n + 1) ^ 2).toNat).toNat

end

end A380467.P18249415255621401998

/-!
# A380468: Numbers k such that A380459(k) has no divisors of the form p^p, for any prime p.

The programs for A380468, there is no canonical definition to state claims against.
-/

/-! ## A380468.P17176218398975063897

`filter[A005117(1+n), A380467(#)]`
-/

namespace A380468.P17176218398975063897
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005117 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380467 (f1 j).toNat = 1) n)

end

end A380468.P17176218398975063897

/-! ## A380468.P12328326676083359622

`filter[A358673(n+1), A380467(#)]`
-/

namespace A380468.P12328326676083359622
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358673 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380467 (f1 j).toNat = 1) n)

end

end A380468.P12328326676083359622

/-! ## A380468.P4113970586455053351

`filter[A380525(n+1), A380467(#)]`
-/

namespace A380468.P4113970586455053351
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380525 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380467 (f1 j).toNat = 1) n)

end

end A380468.P4113970586455053351

/-! ## A380468.P182354372578033416

`∪[A000040(n+1), A380478(n+1)]`
-/

namespace A380468.P182354372578033416
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380478 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A380468.P182354372578033416

/-! ## A380468.P6298825376735909838

`record[(n+1)/A380528(n+1)]`
-/

namespace A380468.P6298825376735909838
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A380528 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A380468.P6298825376735909838

/-! ## A380468.P16350077761553384666

`filter[A005117(n+1), A380528(#)]`
-/

namespace A380468.P16350077761553384666
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005117 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380528 (f1 j).toNat = 1) n)

end

end A380468.P16350077761553384666

/-! ## A380468.P5724787654860568524

`record[(2-A380528(A380528(n+1)²))*A007947(n+1)]`
-/

namespace A380468.P5724787654860568524
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - A380528 (A380528 (n + 1) ^ 2).toNat) * A007947 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A380468.P5724787654860568524

/-! ## A380468.P6201287586361076108

`eq[1, A380467(n+1)]+1`
-/

namespace A380468.P6201287586361076108
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380467 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A380468.P6201287586361076108

/-! ## A380468.P8331567150143214203

`eq[1, A380528(n+1)]+1`
-/

namespace A380468.P8331567150143214203
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380528 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A380468.P8331567150143214203

/-! ## A380468.P2819030678883262777

`filter[A096157(n+1), A380467(#)]`
-/

namespace A380468.P2819030678883262777
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096157 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380467 (f1 j).toNat = 1) n)

end

end A380468.P2819030678883262777

/-! ## A380468.P12203484691167596281

`filter[A400160(n+1), A008966(#)]`
-/

namespace A380468.P12203484691167596281
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400160 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A008966 (f1 j).toNat = 1) n)

end

end A380468.P12203484691167596281

/-! ## A380468.P4269334412786799963

`∩[A005117(n+1), A400160(n+1)]`
-/

namespace A380468.P4269334412786799963
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005117 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400160 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A380468.P4269334412786799963

/-! ## A380468.P17759654794752032001

`filter[A064594(n+1), A380467(#)]`
-/

namespace A380468.P17759654794752032001
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064594 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380467 (f1 j).toNat = 1) n)

end

end A380468.P17759654794752032001

/-! ## A380468.P18157853194426195582

`filter[A167207(n+1), A380467(#)]`
-/

namespace A380468.P18157853194426195582
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167207 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380467 (f1 j).toNat = 1) n)

end

end A380468.P18157853194426195582

/-! ## A380468.P14157231656257541617

`filter[A072774(n+1), A380467(#)]`
-/

namespace A380468.P14157231656257541617
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072774 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380467 (f1 j).toNat = 1) n)

end

end A380468.P14157231656257541617

/-! ## A380468.P10660102196241832854

`filter[A210490(n+1), A380467(#)]`
-/

namespace A380468.P10660102196241832854
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210490 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380467 (f1 j).toNat = 1) n)

end

end A380468.P10660102196241832854

/-! ## A380468.P2380292932228420869

`filter[A065200(n+1), A380467(#)]`
-/

namespace A380468.P2380292932228420869
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065200 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380467 (f1 j).toNat = 1) n)

end

end A380468.P2380292932228420869

/-! ## A380468.P15473595951307165850

`filter[A304678(n+1), A380467(#)]`
-/

namespace A380468.P15473595951307165850
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304678 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380467 (f1 j).toNat = 1) n)

end

end A380468.P15473595951307165850

/-! ## A380468.P8243944417531706370

`filter[A193304(n+1), A380467(#)]`
-/

namespace A380468.P8243944417531706370
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193304 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380467 (f1 j).toNat = 1) n)

end

end A380468.P8243944417531706370

/-!
# A380469: a(n) = 1 if n is squarefree, but A380459(n) has a factor of the form p^p, otherwise 0.

The programs for A380469, there is no canonical definition to state claims against.
-/

/-! ## A380469.P16761562556919160484

`A008966(n+1)*(1-A380467(n+1))`
-/

namespace A380469.P16761562556919160484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008966 (n + 1) * (1 - A380467 (n + 1))

end

end A380469.P16761562556919160484

/-! ## A380469.P12564443968690380845

`Δ[fp[A380470(n+1)]]`
-/

namespace A380469.P12564443968690380845
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380470 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A380469.P12564443968690380845

/-! ## A380469.P2125367916154212027

`char[A380470(1+n)-1]`
-/

namespace A380469.P2125367916154212027
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380470 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A380469.P2125367916154212027

/-! ## A380469.P1276209627018204110

`round(1/∏{e}[n+1, -#²])²-A380467(n+1)`
-/

namespace A380469.P1276209627018204110
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (1 / ((∏ p ∈ Nat.primeFactors (f1 n), (-(Nat.factorization (f1 n) p ^ 2 : ℤ)) : ℤ) : ℚ)) ^ 2 - A380467 (n + 1)

end

end A380469.P1276209627018204110

/-! ## A380469.P503386464850782662

`A008966(n+1)-A380467(n+1)`
-/

namespace A380469.P503386464850782662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008966 (n + 1) - A380467 (n + 1)

end

end A380469.P503386464850782662

/-! ## A380469.P17486299398644823457

`A354819(n+1)-A380477(n+1)`
-/

namespace A380469.P17486299398644823457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354819 (n + 1) - A380477 (n + 1)

end

end A380469.P17486299398644823457

/-! ## A380469.P3063545381795131867

`A008683(n+1)²-A380467(n+1)`
-/

namespace A380469.P3063545381795131867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (n + 1) ^ 2 - A380467 (n + 1)

end

end A380469.P3063545381795131867

/-! ## A380469.P228669010060517440

`A380467(gcd(n+1, ∑{p}[n+1, ((n+1)/#)²]))-A380467(n+1)`
-/

namespace A380469.P228669010060517440
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380467 (Int.gcd (n + 1 : ℤ) (SequenceMachineLib.roundAway (∑ p ∈ Nat.primeFactors (f1 n), ((n + 1 : ℚ) / (p : ℚ)) ^ 2))) - A380467 (n + 1)

end

end A380469.P228669010060517440

/-! ## A380469.P17269872903572614879

`A380467(A328400(n+1))-A380467(n+1)`
-/

namespace A380469.P17269872903572614879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380467 (A328400 (n + 1)).toNat - A380467 (n + 1)

end

end A380469.P17269872903572614879

/-! ## A380469.P14415680249051681085

`A000007(C(A000188(n+1), A380528(n+1)))`
-/

namespace A380469.P14415680249051681085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 (Nat.choose (A000188 (n + 1)).toNat (A380528 (n + 1)).toNat)

end

end A380469.P14415680249051681085

/-!
# A380470: Numbers k that are squarefree, but A380459(k) is not in A048103.

The programs for A380470, there is no canonical definition to state claims against.
-/

/-! ## A380470.P2277060361269184702

`lt[0, A380469(n+1)]+1`
-/

namespace A380470.P2277060361269184702
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380469 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A380470.P2277060361269184702

/-! ## A380470.P17239421727952363640

`filter[floor(n/7)+n+1, A380469(#)]`
-/

namespace A380470.P17239421727952363640
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 7⌋ + (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380469 (f1 j).toNat = 1) n)

end

end A380470.P17239421727952363640

/-! ## A380470.P6169230425289611216

`A144338(lt[1, A380529(n+1)])`
-/

namespace A380470.P6169230425289611216
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380529 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144338 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A380470.P6169230425289611216

/-! ## A380470.P5529190980311523440

`eq[1, A380469(A028310(n))]`
-/

namespace A380470.P5529190980311523440
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380469 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A380470.P5529190980311523440

/-! ## A380470.P17602608477898734514

`A153152(eq[1, A380469(n+1)])`
-/

namespace A380470.P17602608477898734514
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380469 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153152 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A380470.P17602608477898734514

/-!
# A380472: a(n) = gcd_{primes P >= prime(n+1)} Product_{i=1..n} (P^2-i^2).

The programs for A380472, the canonical program `A380472.P11181608947732336394` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A380472 has offset 0).

The definition of A380472 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A380472.P11181608947732336394

`(2*n+2)!*(3/4-(-1)^n/4)`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A380472

/-- `(2*n+2)!*(3/4-(-1)^n/4)` -/
def P11181608947732336394.Spec : Prop :=
  ∀ n, P11181608947732336394.a n = (A380472 n : ℚ)

end A380472

/-! ## A380472.P5668970417570355638

`(n+1)*(2*n+1)!*gcd(n+1, n-1)`
-/

namespace A380472.P5668970417570355638
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * Nat.factorial (2 * n + 1) * Int.gcd (n + 1 : ℤ) ((n : ℤ) - 1)

end

end A380472.P5668970417570355638

namespace A380472

/-- `(n+1)*(2*n+1)!*gcd(n+1, n-1)` -/
def P5668970417570355638.Spec : Prop :=
  ∀ n, (P5668970417570355638.a n : ℤ) = A380472 n

end A380472

/-! ## A380472.P13608797190516432607

`(1+n%2)*A002674(n+1)`
-/

namespace A380472.P13608797190516432607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((1 + n % 2 : ℕ) : ℤ) * A002674 (n + 1)

end

end A380472.P13608797190516432607

namespace A380472

/-- `(1+n%2)*A002674(n+1)` -/
def P13608797190516432607.Spec : Prop :=
  ∀ n, P13608797190516432607.a n = A380472 n

end A380472

/-! ## A380472.P1252520090044717069

`(2*n+1)!*(n+1)*A040354(3*n+2)`
-/

namespace A380472.P1252520090044717069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (2 * n + 1) * (n + 1) : ℤ) * A040354 (3 * n + 2)

end

end A380472.P1252520090044717069

namespace A380472

/-- `(2*n+1)!*(n+1)*A040354(3*n+2)` -/
def P1252520090044717069.Spec : Prop :=
  ∀ n, P1252520090044717069.a n = A380472 n

end A380472

/-! ## A380472.P8314499562309674818

`A077012(A139592(1+n))`
-/

namespace A380472.P8314499562309674818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077012 (A139592 (1 + n)).toNat

end

end A380472.P8314499562309674818

namespace A380472

/-- `A077012(A139592(1+n))` -/
def P8314499562309674818.Spec : Prop :=
  ∀ n, P8314499562309674818.a n = A380472 n

end A380472

/-!
# A380473: Numbers k neither squarefree nor prime power (i.e., in A126706) such that A119288(k) <= A003557(k) < A053669(k) < A006530(k).

The programs for A380473, there is no canonical definition to state claims against.
-/

/-! ## A380473.P8308961214273637190

`∩[A364998(n+1), A386294(n+1)]`
-/

namespace A380473.P8308961214273637190
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364998 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386294 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A380473.P8308961214273637190

/-! ## A380473.P15854011959920890156

`∩[A364998(n+1), A368089(n+1)]`
-/

namespace A380473.P15854011959920890156
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364998 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368089 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A380473.P15854011959920890156

/-! ## A380473.P8175280336269393835

`∩[A073492(n+1), A364998(n+1)]`
-/

namespace A380473.P8175280336269393835
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073492 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364998 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A380473.P8175280336269393835

/-! ## A380473.P11805300784854997114

`∩[A080259(n+1), A364998(n+1)]`
-/

namespace A380473.P11805300784854997114
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080259 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364998 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A380473.P11805300784854997114

/-!
# A380474: Numbers k such that A380459(k) has no divisors of the form p^p, while A003415(k) has such a divisor or is 0.

The programs for A380474, there is no canonical definition to state claims against.
-/

/-! ## A380474.P10150497493802089629

`∩[A088686(n+1), A369007(n+1)]`
-/

namespace A380474.P10150497493802089629
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088686 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369007 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A380474.P10150497493802089629

/-! ## A380474.P6249072642658797060

`∩[A341031(n+1), A369007(n+1)]`
-/

namespace A380474.P6249072642658797060
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341031 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369007 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A380474.P6249072642658797060

/-! ## A380474.P10721189679511759101

`∩[A082003(n+1), A369007(n+1)]`
-/

namespace A380474.P10721189679511759101
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082003 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369007 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A380474.P10721189679511759101

/-!
# A380475: a(n) is the least term in A380468 that has exactly n prime factors.

The programs for A380475, there is no canonical definition to state claims against.
-/

/-! ## A380475.P14375641142644460729

`record[∏{p}[(row(n)+1)*(5^n-1), #]]`
-/

namespace A380475.P14375641142644460729
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triRow n + 1 : ℤ) * ((5 ^ n : ℤ) - 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n).natAbs, p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A380475.P14375641142644460729

/-!
# A380477: a(n) = 1 if n is not a prime, and A380459(n) has no divisors of form p^p, otherwise 0.

The programs for A380477, there is no canonical definition to state claims against.
-/

/-! ## A380477.P6543176204051468637

`A380467(n+1)-A010051(n+1)`
-/

namespace A380477.P6543176204051468637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380467 (n + 1) - A010051 (n + 1)

end

end A380477.P6543176204051468637

/-! ## A380477.P11408442354988326875

`Δ[fp[A380478(n+1)]]`
-/

namespace A380477.P11408442354988326875
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380478 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A380477.P11408442354988326875

/-! ## A380477.P7538285663181325306

`char[A380478(1+n)-1]`
-/

namespace A380477.P7538285663181325306
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380478 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A380477.P7538285663181325306

/-! ## A380477.P12280223649793185568

`A380467(n+1)-C(C(2, ∑{e}[n+1, #]), 2)`
-/

namespace A380477.P12280223649793185568
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380467 (n + 1) - (Nat.choose (Nat.choose 2 (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p)) 2 : ℤ)

end

end A380477.P12280223649793185568

/-! ## A380477.P11901346593211586161

`A266070(n)*A380467(n+1)`
-/

namespace A380477.P11901346593211586161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266070 n * A380467 (n + 1)

end

end A380477.P11901346593211586161

/-! ## A380477.P5827243367137366219

`A354819(n+1)-A380469(n+1)`
-/

namespace A380477.P5827243367137366219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354819 (n + 1) - A380469 (n + 1)

end

end A380477.P5827243367137366219

/-! ## A380477.P13024988492068179984

`A005171(n+1)*A380467(n+1)`
-/

namespace A380477.P13024988492068179984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005171 (n + 1) * A380467 (n + 1)

end

end A380477.P13024988492068179984

/-! ## A380477.P14069574388432190681

`(1-A349394(n+1))*A380467(n+1)`
-/

namespace A380477.P14069574388432190681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A349394 (n + 1)) * A380467 (n + 1)

end

end A380477.P14069574388432190681

/-! ## A380477.P15684363526217789779

`A380467(A093007(n+1))`
-/

namespace A380477.P15684363526217789779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380467 (A093007 (n + 1)).toNat

end

end A380477.P15684363526217789779

/-! ## A380477.P10255230775343933042

`and(A343291(n), A380467(n+1))`
-/

namespace A380477.P10255230775343933042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A343291 n) (A380467 (n + 1))

end

end A380477.P10255230775343933042

/-! ## A380477.P6606842176671591318

`and(A133546(n+1), A380467(n+1))`
-/

namespace A380477.P6606842176671591318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A133546 (n + 1)) (A380467 (n + 1))

end

end A380477.P6606842176671591318

/-! ## A380477.P2920371646259781360

`and(A026765(n), A380467(n+1))`
-/

namespace A380477.P2920371646259781360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A026765 n) (A380467 (n + 1))

end

end A380477.P2920371646259781360

/-! ## A380477.P13944026706316912203

`and(A129986(n), A380467(n+1))`
-/

namespace A380477.P13944026706316912203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A129986 n) (A380467 (n + 1))

end

end A380477.P13944026706316912203

/-! ## A380477.P12515728125581066658

`and(A129986(n), A380524(n+1))`
-/

namespace A380477.P12515728125581066658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A129986 n) (A380524 (n + 1))

end

end A380477.P12515728125581066658

/-! ## A380477.P15291448374791716408

`and(A373392(n), A380467(n+1))`
-/

namespace A380477.P15291448374791716408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A373392 n) (A380467 (n + 1))

end

end A380477.P15291448374791716408

/-! ## A380477.P12392724044638642469

`and(A373245(n), A380467(n+1))`
-/

namespace A380477.P12392724044638642469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A373245 n) (A380467 (n + 1))

end

end A380477.P12392724044638642469

/-! ## A380477.P6747382608062707764

`and(A307557(n), A380467(n+1))`
-/

namespace A380477.P6747382608062707764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A307557 n) (A380467 (n + 1))

end

end A380477.P6747382608062707764

/-! ## A380477.P10896383419044075417

`and(A165137(n), A353629(n+1))`
-/

namespace A380477.P10896383419044075417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A165137 n) (A353629 (n + 1))

end

end A380477.P10896383419044075417

/-!
# A380478: Nonprime numbers k such that A380459(k) has no divisors of form p^p.

The programs for A380478, there is no canonical definition to state claims against.
-/

/-! ## A380478.P14136939737808067546

`filter[A005117(n+1), A380477(#)]`
-/

namespace A380478.P14136939737808067546
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005117 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380477 (f1 j).toNat = 1) n)

end

end A380478.P14136939737808067546

/-! ## A380478.P328424396704055913

`filter[A305810(n+1), A380477(#)]`
-/

namespace A380478.P328424396704055913
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305810 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380477 (f1 j).toNat = 1) n)

end

end A380478.P328424396704055913

/-! ## A380478.P15178127826629469398

`filter[A305894(n+1), A380477(#)]`
-/

namespace A380478.P15178127826629469398
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305894 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380477 (f1 j).toNat = 1) n)

end

end A380478.P15178127826629469398

/-! ## A380478.P16136906164998983001

`filter[A305904(n+1), A380477(#)]`
-/

namespace A380478.P16136906164998983001
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305904 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380477 (f1 j).toNat = 1) n)

end

end A380478.P16136906164998983001

/-! ## A380478.P7069630950366317076

`filter[A305903(n+1), A380477(#)]`
-/

namespace A380478.P7069630950366317076
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305903 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380477 (f1 j).toNat = 1) n)

end

end A380478.P7069630950366317076

/-! ## A380478.P8795065855358676793

`filter[A305800(n+1), A380477(#)]`
-/

namespace A380478.P8795065855358676793
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305800 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380477 (f1 j).toNat = 1) n)

end

end A380478.P8795065855358676793

/-! ## A380478.P3014103070243976655

`filter[A305801(n+1), A380477(#)]`
-/

namespace A380478.P3014103070243976655
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305801 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380477 (f1 j).toNat = 1) n)

end

end A380478.P3014103070243976655

/-! ## A380478.P16222339310838502190

`filter[A305900(n+1), A380477(#)]`
-/

namespace A380478.P16222339310838502190
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305900 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380477 (f1 j).toNat = 1) n)

end

end A380478.P16222339310838502190

/-! ## A380478.P12089471482044384448

`filter[A319704(n+1), A380477(#)]`
-/

namespace A380478.P12089471482044384448
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319704 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380477 (f1 j).toNat = 1) n)

end

end A380478.P12089471482044384448

/-! ## A380478.P1418466524469976421

`filter[A319707(n+1), A380477(#)]`
-/

namespace A380478.P1418466524469976421
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319707 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380477 (f1 j).toNat = 1) n)

end

end A380478.P1418466524469976421

/-! ## A380478.P1670508821232337228

`filter[A305890(n+1), A380477(#)]`
-/

namespace A380478.P1670508821232337228
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305890 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380477 (f1 j).toNat = 1) n)

end

end A380478.P1670508821232337228

/-! ## A380478.P9146033978129647146

`filter[A305976(n+1), A380477(#)]`
-/

namespace A380478.P9146033978129647146
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305976 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380477 (f1 j).toNat = 1) n)

end

end A380478.P9146033978129647146

/-! ## A380478.P8040392275975869172

`filter[A305979(n+1), A380477(#)]`
-/

namespace A380478.P8040392275975869172
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305979 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380477 (f1 j).toNat = 1) n)

end

end A380478.P8040392275975869172

/-! ## A380478.P1214562841670459276

`filter[A379053(n+1), A380477(#)]`
-/

namespace A380478.P1214562841670459276
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379053 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380477 (f1 j).toNat = 1) n)

end

end A380478.P1214562841670459276

/-! ## A380478.P5686229512640657621

`filter[A380468(n+1), A005171(#)]`
-/

namespace A380478.P5686229512640657621
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380468 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A380478.P5686229512640657621

/-! ## A380478.P6314630400211092085

`filter[A380468(n+1), A217586(#)]`
-/

namespace A380478.P6314630400211092085
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380468 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A217586 (f1 j).toNat = 1) n)

end

end A380478.P6314630400211092085

/-! ## A380478.P12632883987957297898

`filter[A332900(n+1), A380477(#)]`
-/

namespace A380478.P12632883987957297898
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332900 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380477 (f1 j).toNat = 1) n)

end

end A380478.P12632883987957297898

/-! ## A380478.P1050093772872863899

`filter[A300827(n+1), A380477(#)]`
-/

namespace A380478.P1050093772872863899
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300827 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380477 (f1 j).toNat = 1) n)

end

end A380478.P1050093772872863899

/-! ## A380478.P11215095912836176095

`filter[A305902(n+1), A380477(#)]`
-/

namespace A380478.P11215095912836176095
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305902 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380477 (f1 j).toNat = 1) n)

end

end A380478.P11215095912836176095

/-! ## A380478.P17628633885944865506

`eq[1, A380477(n+1)]+1`
-/

namespace A380478.P17628633885944865506
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380477 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A380478.P17628633885944865506

/-!
# A380479: Number of prime factors (with repetition) in Product_{d|n} A276086(n/d)^A349394(d).

The programs for A380479, there is no canonical definition to state claims against.
-/

/-! ## A380479.P10579483475434926179

`A001222(A380459(n+1))`
-/

namespace A380479.P10579483475434926179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A380459 (n + 1)).toNat

end

end A380479.P10579483475434926179

/-! ## A380479.P1930277791918755534

`∑{e}[A380459(1+n), #]`
-/

namespace A380479.P1930277791918755534
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380459 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A380479.P1930277791918755534

/-! ## A380479.P7116278841261740666

`∑{d}[A380459(n+1), A069513(#)]`
-/

namespace A380479.P7116278841261740666
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380459 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A069513 d

end

end A380479.P7116278841261740666

/-! ## A380479.P198299902457832233

`A324848(A394740(n)+A380459(n+1))`
-/

namespace A380479.P198299902457832233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324848 (A394740 n + A380459 (n + 1)).toNat

end

end A380479.P198299902457832233

/-!
# A380480: The maximal exponent in the prime factorization of Product_{d|n} A276086(n/d)^A349394(d).

The programs for A380480, there is no canonical definition to state claims against.
-/

/-! ## A380480.P10186398984277170156

`A051903(A380459(n+1))`
-/

namespace A380480.P10186398984277170156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051903 (A380459 (n + 1)).toNat

end

end A380480.P10186398984277170156

/-! ## A380480.P18116434340033014122

`A381952(A380459(n+1))*A386472(n+1)`
-/

namespace A380480.P18116434340033014122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381952 (A380459 (n + 1)).toNat * A386472 (n + 1)

end

end A380480.P18116434340033014122

/-! ## A380480.P13622642254696668988

`A088388(A380459(n+1)%A020464(n+1))`
-/

namespace A380480.P13622642254696668988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088388 (Int.tmod (A380459 (n + 1)) (A020464 (n + 1))).toNat

end

end A380480.P13622642254696668988

/-! ## A380480.P13374139846486556134

`val(A278254(A380459(n+1)+A326683(n)), 4)`
-/

namespace A380480.P13374139846486556134
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A278254 (A380459 (n + 1) + A326683 n).toNat).toNat 4

end

end A380480.P13374139846486556134

/-! ## A380480.P8436325333834201956

`A001822(A056189(n+1))`
-/

namespace A380480.P8436325333834201956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001822 (A056189 (n + 1)).toNat

end

end A380480.P8436325333834201956

/-!
# A380481: Number of partitions of n into distinct parts less than n and not a multiple of 3.

The programs for A380481, there is no canonical definition to state claims against.
-/

/-! ## A380481.P16263237478638353502

`A003105(n)-A011655(n)`
-/

namespace A380481.P16263237478638353502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003105 n - A011655 n

end

end A380481.P16263237478638353502

/-! ## A380481.P15608061549941988415

`A003105(n)-n²%3`
-/

namespace A380481.P15608061549941988415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003105 n - ((n ^ 2 % 3 : ℕ) : ℤ)

end

end A380481.P15608061549941988415

/-! ## A380481.P2180972614084389136

`A003105(n)-A102283(n)²`
-/

namespace A380481.P2180972614084389136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003105 n - A102283 n ^ 2

end

end A380481.P2180972614084389136

/-! ## A380481.P965353728958681683

`A003105(n)-char[A001651(n+1)]`
-/

namespace A380481.P965353728958681683
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001651 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003105 n - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A380481.P965353728958681683

/-! ## A380481.P1802180484182451551

`A003105(n)-A116543(3*ceil(n/3)-n)`
-/

namespace A380481.P1802180484182451551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003105 n - A116543 (3 * ⌈(n : ℚ) / 3⌉ - (n : ℤ)).toNat

end

end A380481.P1802180484182451551

/-! ## A380481.P1892978207885526197

`A003105(n)-A097325(A169805(n))`
-/

namespace A380481.P1892978207885526197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003105 n - A097325 (A169805 n).toNat

end

end A380481.P1892978207885526197

/-! ## A380481.P7473806151659089308

`A003105(n)-Δ[A004396(n+1)]`
-/

namespace A380481.P7473806151659089308
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004396 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003105 n - (f1 (n + 1) - f1 n)

end

end A380481.P7473806151659089308

/-! ## A380481.P1298950364084305036

`A003105(n)-char[A309252(n+1)]`
-/

namespace A380481.P1298950364084305036
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309252 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003105 n - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A380481.P1298950364084305036

/-! ## A380481.P4415832210624360479

`A003105(n)-A133513(A038500(2*n+3))`
-/

namespace A380481.P4415832210624360479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003105 n - A133513 (A038500 (2 * n + 3)).toNat

end

end A380481.P4415832210624360479

/-! ## A380481.P11514922253719167543

`A003105(n)-A088911(2*(n+2))`
-/

namespace A380481.P11514922253719167543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003105 n - A088911 (2 * (n + 2))

end

end A380481.P11514922253719167543

/-! ## A380481.P3688981524750579615

`A003105(n)-A102283(n²)`
-/

namespace A380481.P3688981524750579615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003105 n - A102283 (n ^ 2)

end

end A380481.P3688981524750579615

/-! ## A380481.P801844116204770286

`A003105(n)-A168182(n²)`
-/

namespace A380481.P801844116204770286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003105 n - A168182 (n ^ 2)

end

end A380481.P801844116204770286

/-!
# A380484: a(n) = 1 if n is congruent to {0, 1, 2, 3, 4, 5} mod 30, otherwise 0.

The programs for A380484, the canonical program `A380484.P430126235261906034` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A380484 has offset 0).

The definition of A380484 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A380484.P430126235261906034

`A079998(floor(n/6))`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A380484

/-- `A079998(floor(n/6))` -/
def P430126235261906034.Spec : Prop :=
  ∀ n, P430126235261906034.a n = A380484 n

theorem P430126235261906034.correct : P430126235261906034.Spec := by
  intro n
  simp only [A380484]

end A380484

/-!
# A380485: Numbers congruent to {0, 1, 2, 3, 4, 5} mod 30.

The programs for A380485, the canonical program `A380485.P5591123027622909691` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A380485 has offset 1).

The definition of A380485 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A380485.anchor (n : ℕ) (hn : 1 ≤ n) : A380485 n = (Nat.nth (fun k => k % 30 ∈ ({0, 1, 2, 3, 4, 5} : Finset ℕ)) (n - 1) : ℤ)` in `Proof.A380.A380485`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A380485.P1212804661698137978

`ogf((x+x^2+x^3+x^4+x^5+25x^6)/(1-x-x^6+x^7))`
-/

namespace A380485.P1212804661698137978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 1, 1, 1, 1, 25] [1, -1, 0, 0, 0, 0, -1, 1] n

end

end A380485.P1212804661698137978

namespace A380485

/-- `ogf((x+x^2+x^3+x^4+x^5+25x^6)/(1-x-x^6+x^7))` -/
def P1212804661698137978.Spec : Prop :=
  ∀ n, P1212804661698137978.a n = A380485 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P1212804661698137978.correct : P1212804661698137978.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A380485, Nat.add_sub_cancel, A380485.P1212804661698137978.a, A380485.P5591123027622909691.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 6 = m + 1 by omega, show m + 1 < m + 7 by omega, show m + 7 - 7 = m by omega, show m < m + 7 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 7) _ _ (by simp)]
        simp only [show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 6 = m + 1 by omega, show m + 1 < m + 7 by omega, show m + 7 - 7 = m by omega, show m < m + 7 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A380485

/-! ## A380485.P5591123027622909691

`a(n-1)+a(n-6)-a(n-7)` with `a(0)=0, a(1)=1, a(2)=2, a(3)=3, a(4)=4, a(5)=5, a(6)=30`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A380485

/-- `a(n-1)+a(n-6)-a(n-7)` -/
def P5591123027622909691.Spec : Prop :=
  ∀ n, P5591123027622909691.a n = A380485 (n + 1)

theorem P5591123027622909691.correct : P5591123027622909691.Spec := by
  intro n
  simp only [A380485, Nat.add_sub_cancel]

end A380485

/-! ## A380485.P14252702180912010881

`record[n*A380484(n)]`
-/

namespace A380485.P14252702180912010881
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A380484 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A380485.P14252702180912010881

namespace A380485

/-- `record[n*A380484(n)]` -/
def P14252702180912010881.Spec : Prop :=
  ∀ n, P14252702180912010881.a n = A380485 (n + 1)

end A380485

/-! ## A380485.P12042690304343478242

`5*n-4*A010875(n)`
-/

namespace A380485.P12042690304343478242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (5 * n : ℤ) - 4 * A010875 n

end

end A380485.P12042690304343478242

namespace A380485

/-- `5*n-4*A010875(n)` -/
def P12042690304343478242.Spec : Prop :=
  ∀ n, P12042690304343478242.a n = A380485 (n + 1)

end A380485

/-! ## A380485.P778603901092455585

`filter[A391164(n), A380484(#)]`
-/

namespace A380485.P778603901092455585
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391164 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380484 (f1 j).toNat = 1) n)

end

end A380485.P778603901092455585

namespace A380485

/-- `filter[A391164(n), A380484(#)]` -/
def P778603901092455585.Spec : Prop :=
  ∀ n, P778603901092455585.a n = A380485 (n + 1)

end A380485

/-! ## A380485.P13496026552502349170

`comp[A380486(n+1)]`
-/

namespace A380485.P13496026552502349170
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380486 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A380485.P13496026552502349170

namespace A380485

/-- `comp[A380486(n+1)]` -/
def P13496026552502349170.Spec : Prop :=
  ∀ n, (P13496026552502349170.a n : ℤ) = A380485 (n + 1)

end A380485

/-! ## A380485.P15798362861701017770

`filter[A272576(n), A380484(#)]`
-/

namespace A380485.P15798362861701017770
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272576 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380484 (f1 j).toNat = 1) n)

end

end A380485.P15798362861701017770

namespace A380485

/-- `filter[A272576(n), A380484(#)]` -/
def P15798362861701017770.Spec : Prop :=
  ∀ n, P15798362861701017770.a n = A380485 (n + 1)

end A380485

/-! ## A380485.P8404026851941722814

`fp[∑[A380484(n)]]`
-/

namespace A380485.P8404026851941722814
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380484 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A380485.P8404026851941722814

namespace A380485

/-- `fp[∑[A380484(n)]]` -/
def P8404026851941722814.Spec : Prop :=
  ∀ n, (P8404026851941722814.a n : ℤ) = A380485 (n + 1)

end A380485

/-! ## A380485.P15964077814639446248

`filter[A103205(n), A380484(#)]`
-/

namespace A380485.P15964077814639446248
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103205 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380484 (f1 j).toNat = 1) n)

end

end A380485.P15964077814639446248

namespace A380485

/-- `filter[A103205(n), A380484(#)]` -/
def P15964077814639446248.Spec : Prop :=
  ∀ n, P15964077814639446248.a n = A380485 (n + 1)

end A380485

/-! ## A380485.P15304385842799625559

`filter[A118763(n), A380484(#)]`
-/

namespace A380485.P15304385842799625559
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118763 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380484 (f1 j).toNat = 1) n)

end

end A380485.P15304385842799625559

namespace A380485

/-- `filter[A118763(n), A380484(#)]` -/
def P15304385842799625559.Spec : Prop :=
  ∀ n, P15304385842799625559.a n = A380485 (n + 1)

end A380485

/-! ## A380485.P16821895033646965793

`filter[A398280(n), A380484(#)]`
-/

namespace A380485.P16821895033646965793
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398280 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380484 (f1 j).toNat = 1) n)

end

end A380485.P16821895033646965793

namespace A380485

/-- `filter[A398280(n), A380484(#)]` -/
def P16821895033646965793.Spec : Prop :=
  ∀ n, P16821895033646965793.a n = A380485 (n + 1)

end A380485

/-! ## A380485.P12413447620320676332

`eq[A010885(n), A274206(n+1)]`
-/

namespace A380485.P12413447620320676332
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010885 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274206 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A380485.P12413447620320676332

namespace A380485

/-- `eq[A010885(n), A274206(n+1)]` -/
def P12413447620320676332.Spec : Prop :=
  ∀ n, (P12413447620320676332.a n : ℤ) = A380485 (n + 1)

end A380485

/-! ## A380485.P7773189881808004877

`eq[A065186(n+1), A131793(n+1)]`
-/

namespace A380485.P7773189881808004877
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065186 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131793 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A380485.P7773189881808004877

namespace A380485

/-- `eq[A065186(n+1), A131793(n+1)]` -/
def P7773189881808004877.Spec : Prop :=
  ∀ n, (P7773189881808004877.a n : ℤ) = A380485 (n + 1)

end A380485

/-! ## A380485.P12294192444802823632

`filter[A320870(n), A380484(#)]`
-/

namespace A380485.P12294192444802823632
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320870 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380484 (f1 j).toNat = 1) n)

end

end A380485.P12294192444802823632

namespace A380485

/-- `filter[A320870(n), A380484(#)]` -/
def P12294192444802823632.Spec : Prop :=
  ∀ n, P12294192444802823632.a n = A380485 (n + 1)

end A380485

/-!
# A380486: Numbers not congruent to {0, 1, 2, 3, 4, 5} mod 30.

The programs for A380486, the canonical program `A380486.P15577961548286210421` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A380486 has offset 1).

The definition of A380486 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A380486.P15577961548286210421

`6*∑[char[24*n]]+n`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A380486

/-- `6*∑[char[24*n]]+n` -/
def P15577961548286210421.Spec : Prop :=
  ∀ n, (P15577961548286210421.a n : ℤ) = A380486 (n + 1)

theorem P15577961548286210421.correct : P15577961548286210421.Spec := by
  intro n
  simp only [A380486, Nat.add_sub_cancel]

end A380486

/-! ## A380486.P17373014073115594024

`comp[A380485(1+n)]`
-/

namespace A380486.P17373014073115594024
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380485 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A380486.P17373014073115594024

namespace A380486

/-- `comp[A380485(1+n)]` -/
def P17373014073115594024.Spec : Prop :=
  ∀ n, (P17373014073115594024.a n : ℤ) = A380486 (n + 1)

end A380486

/-! ## A380486.P11386795618838687720

`comp[n*A380484(n)]`
-/

namespace A380486.P11386795618838687720
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A380484 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A380486.P11386795618838687720

namespace A380486

/-- `comp[n*A380484(n)]` -/
def P11386795618838687720.Spec : Prop :=
  ∀ n, (P11386795618838687720.a n : ℤ) = A380486 (n + 1)

end A380486

/-! ## A380486.P7032338317907248921

`comp[A079998(floor(n/6))*n]`
-/

namespace A380486.P7032338317907248921
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079998 ⌊(n : ℚ) / 6⌋.toNat * (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A380486.P7032338317907248921

namespace A380486

/-- `comp[A079998(floor(n/6))*n]` -/
def P7032338317907248921.Spec : Prop :=
  ∀ n, (P7032338317907248921.a n : ℤ) = A380486 (n + 1)

end A380486

/-! ## A380486.P9849420648617513882

`comp[record[A380485(A328399(n))]]`
-/

namespace A380486.P9849420648617513882
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380485 (A328399 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A380486.P9849420648617513882

namespace A380486

/-- `comp[record[A380485(A328399(n))]]` -/
def P9849420648617513882.Spec : Prop :=
  ∀ n, (P9849420648617513882.a n : ℤ) = A380486 (n + 1)

end A380486

/-! ## A380486.P2903508405975762919

`lt[A145466(A152467(n)), 1]`
-/

namespace A380486.P2903508405975762919
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145466 (A152467 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A380486.P2903508405975762919

namespace A380486

/-- `lt[A145466(A152467(n)), 1]` -/
def P2903508405975762919.Spec : Prop :=
  ∀ n, (P2903508405975762919.a n : ℤ) = A380486 (n + 1)

end A380486

/-! ## A380486.P15634514638541359504

`eq[A167858(n), A380484(n)]`
-/

namespace A380486.P15634514638541359504
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167858 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380484 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A380486.P15634514638541359504

namespace A380486

/-- `eq[A167858(n), A380484(n)]` -/
def P15634514638541359504.Spec : Prop :=
  ∀ n, (P15634514638541359504.a n : ℤ) = A380486 (n + 1)

end A380486

/-! ## A380486.P3025461313034100707

`eq[A181405(n+1), A380484(n)]`
-/

namespace A380486.P3025461313034100707
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181405 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380484 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A380486.P3025461313034100707

namespace A380486

/-- `eq[A181405(n+1), A380484(n)]` -/
def P3025461313034100707.Spec : Prop :=
  ∀ n, (P3025461313034100707.a n : ℤ) = A380486 (n + 1)

end A380486

/-! ## A380486.P1577728294684616243

`eq[A186681(n+1), A380484(n)]`
-/

namespace A380486.P1577728294684616243
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186681 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380484 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A380486.P1577728294684616243

namespace A380486

/-- `eq[A186681(n+1), A380484(n)]` -/
def P1577728294684616243.Spec : Prop :=
  ∀ n, (P1577728294684616243.a n : ℤ) = A380486 (n + 1)

end A380486

/-! ## A380486.P4796184460114104810

`eq[A186683(n+1), A380484(n)]`
-/

namespace A380486.P4796184460114104810
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186683 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380484 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A380486.P4796184460114104810

namespace A380486

/-- `eq[A186683(n+1), A380484(n)]` -/
def P4796184460114104810.Spec : Prop :=
  ∀ n, (P4796184460114104810.a n : ℤ) = A380486 (n + 1)

end A380486

/-! ## A380486.P11200935627659124418

`eq[A226797(n+1), A380484(n)]`
-/

namespace A380486.P11200935627659124418
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226797 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380484 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A380486.P11200935627659124418

namespace A380486

/-- `eq[A226797(n+1), A380484(n)]` -/
def P11200935627659124418.Spec : Prop :=
  ∀ n, (P11200935627659124418.a n : ℤ) = A380486 (n + 1)

end A380486

/-! ## A380486.P14815408744634139631

`eq[A242765(n+1), A380484(n)]`
-/

namespace A380486.P14815408744634139631
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242765 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380484 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A380486.P14815408744634139631

namespace A380486

/-- `eq[A242765(n+1), A380484(n)]` -/
def P14815408744634139631.Spec : Prop :=
  ∀ n, (P14815408744634139631.a n : ℤ) = A380486 (n + 1)

end A380486

/-! ## A380486.P2791456815746101464

`eq[A299529(n+1), A380484(n)]`
-/

namespace A380486.P2791456815746101464
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299529 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380484 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A380486.P2791456815746101464

namespace A380486

/-- `eq[A299529(n+1), A380484(n)]` -/
def P2791456815746101464.Spec : Prop :=
  ∀ n, (P2791456815746101464.a n : ℤ) = A380486 (n + 1)

end A380486

/-! ## A380486.P2778671845791964008

`eq[A299530(n+1), A380484(n)]`
-/

namespace A380486.P2778671845791964008
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299530 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380484 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A380486.P2778671845791964008

namespace A380486

/-- `eq[A299530(n+1), A380484(n)]` -/
def P2778671845791964008.Spec : Prop :=
  ∀ n, (P2778671845791964008.a n : ℤ) = A380486 (n + 1)

end A380486

/-! ## A380486.P4741033293310528085

`comp[filter[A118763(n), A380484(#)]]`
-/

namespace A380486.P4741033293310528085
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118763 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => A380484 (f2 j).toNat = 1) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A380486.P4741033293310528085

namespace A380486

/-- `comp[filter[A118763(n), A380484(#)]]` -/
def P4741033293310528085.Spec : Prop :=
  ∀ n, (P4741033293310528085.a n : ℤ) = A380486 (n + 1)

end A380486

/-! ## A380486.P8546850437114128262

`lt[6, A306289(14*floor(n/6)+1)]`
-/

namespace A380486.P8546850437114128262
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306289 (14 * ⌊(n : ℚ) / 6⌋ + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A380486.P8546850437114128262

namespace A380486

/-- `lt[6, A306289(14*floor(n/6)+1)]` -/
def P8546850437114128262.Spec : Prop :=
  ∀ n, (P8546850437114128262.a n : ℤ) = A380486 (n + 1)

end A380486

/-!
# A380487: Numbers such that the sum of prime factors without repetition divides the product of prime factors without repetition and each division yields a greater quotient.

The programs for A380487, there is no canonical definition to state claims against.
-/

/-! ## A380487.P8999012008558735675

`eq[n, A019565(A069004(n+1))]`
-/

namespace A380487.P8999012008558735675
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019565 (A069004 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A380487.P8999012008558735675

/-!
# A380488: Array read by descending antidiagonals where row n holds the lexicographically earliest sequence of distinct positive integers such that T(n,k) is a multiple of the sum of base n digits of T(n,k-1), starting from T(n,1) = 1.

The programs for A380488, there is no canonical definition to state claims against.
-/

/-! ## A380488.P9802761288657618737

`A099375(n)-A071178(A225117(n))`
-/

namespace A380488.P9802761288657618737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099375 n - A071178 (A225117 n).toNat

end

end A380488.P9802761288657618737

/-! ## A380488.P5800805303096725145

`A344880(A022176(n))+A208727(n+1)`
-/

namespace A380488.P5800805303096725145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344880 (A022176 n).toNat + A208727 (n + 1)

end

end A380488.P5800805303096725145

/-! ## A380488.P6965076780456616110

`A399862(n+1)+A097806(A172342(n))`
-/

namespace A380488.P6965076780456616110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399862 (n + 1) + A097806 (A172342 n).toNat

end

end A380488.P6965076780456616110

/-! ## A380488.P9052511917706249150

`A399862(n+1)+A336391(A000079(n))`
-/

namespace A380488.P9052511917706249150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399862 (n + 1) + A336391 (A000079 n).toNat

end

end A380488.P9052511917706249150

/-! ## A380488.P12159648484590363012

`A152072(n+1)-A178780(A078121(n))`
-/

namespace A380488.P12159648484590363012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152072 (n + 1) - A178780 (A078121 n).toNat

end

end A380488.P12159648484590363012

/-!
# A380490: Replace prime digits of n by 0's.

The programs for A380490, there is no canonical definition to state claims against.
-/

/-! ## A380490.P2399126724340395625

`A038548(A038549(n+1))-A085563(n+1)`
-/

namespace A380490.P2399126724340395625
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038548 (A038549 (n + 1)).toNat - A085563 (n + 1)

end

end A380490.P2399126724340395625

/-! ## A380490.P4310125304922286860

`A326846(A000079(n+1))-A085563(n+1)`
-/

namespace A380490.P4310125304922286860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326846 (A000079 (n + 1)).toNat - A085563 (n + 1)

end

end A380490.P4310125304922286860

/-! ## A380490.P9616433250110916956

`A243347(A243347(n+1))-A085563(n+1)`
-/

namespace A380490.P9616433250110916956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243347 (A243347 (n + 1)).toNat - A085563 (n + 1)

end

end A380490.P9616433250110916956

/-! ## A380490.P14258491172242378333

`A001222(A020714(n))-∑{digits}[n+1, A211396(#)]`
-/

namespace A380490.P14258491172242378333
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A020714 n).toNat - ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A211396 x).sum

end

end A380490.P14258491172242378333

/-! ## A380490.P2855990237228535771

`A000120(A126646(n))-A085563(n+1)`
-/

namespace A380490.P2855990237228535771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A126646 n).toNat - A085563 (n + 1)

end

end A380490.P2855990237228535771

/-!
# A380491: a(n) = n! * Sum_{k=0..n} binomial(2*n-3,k)/(n-k)!.

The programs for A380491, there is no canonical definition to state claims against.
-/

/-! ## A380491.P11856814113496908601

`A005185(A356811(n))-n`
-/

namespace A380491.P11856814113496908601
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005185 (A356811 n).toNat - (n : ℤ)

end

end A380491.P11856814113496908601

/-!
# A380492: a(n) = n! * Sum_{k=0..n} binomial(2*n-2,k)/(n-k)!.

The programs for A380492, there is no canonical definition to state claims against.
-/

/-! ## A380492.P18193787578461205123

`A088699(A117625(n))`
-/

namespace A380492.P18193787578461205123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088699 (A117625 n).toNat

end

end A380492.P18193787578461205123

/-! ## A380492.P10653936534122108472

`A293985(2*n²)`
-/

namespace A380492.P10653936534122108472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293985 (2 * n ^ 2)

end

end A380492.P10653936534122108472

/-! ## A380492.P12006093898155163248

`A176120(A051890(n)-1)`
-/

namespace A380492.P12006093898155163248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176120 (A051890 n - 1).toNat

end

end A380492.P12006093898155163248

/-!
# A380493: a(n) = n! * Sum_{k=0..n} binomial(2*n+3,k)/(n-k)!.

The programs for A380493, the canonical program `A380493.P2456499570056099164` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A380493 has offset 0).

The definition of A380493 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A380493.P2456499570056099164

`n!*∑{#}[n, C(2*n+3, #)/(n-#)!]`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A380493

/-- `n!*∑{#}[n, C(2*n+3, #)/(n-#)!]` -/
def P2456499570056099164.Spec : Prop :=
  ∀ n, P2456499570056099164.a n = (A380493 n : ℚ)

end A380493

/-! ## A380493.P2450495973289974300

`A088699(A081267(n+1))`
-/

namespace A380493.P2450495973289974300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088699 (A081267 (n + 1)).toNat

end

end A380493.P2450495973289974300

namespace A380493

/-- `A088699(A081267(n+1))` -/
def P2450495973289974300.Spec : Prop :=
  ∀ n, P2450495973289974300.a n = A380493 n

end A380493

/-! ## A380493.P12671986242922612428

`A293985(A090288(n+1))`
-/

namespace A380493.P12671986242922612428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293985 (A090288 (n + 1)).toNat

end

end A380493.P12671986242922612428

namespace A380493

/-- `A293985(A090288(n+1))` -/
def P12671986242922612428.Spec : Prop :=
  ∀ n, P12671986242922612428.a n = A380493 n

end A380493

/-! ## A380493.P8542927875837423527

`A176120(A054000(n+2))`
-/

namespace A380493.P8542927875837423527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176120 (A054000 (n + 2)).toNat

end

end A380493.P8542927875837423527

namespace A380493

/-- `A176120(A054000(n+2))` -/
def P8542927875837423527.Spec : Prop :=
  ∀ n, P8542927875837423527.a n = A380493 n

end A380493

/-!
# A380495: Lexicographically earliest infinite sequence of positive integers such that consecutive occurrences of k are separated by k distinct values and each subsequence enclosed by consecutive equal values is distinct.

The programs for A380495, there is no canonical definition to state claims against.
-/

/-! ## A380495.P8642722140454385861

`A001222(A378963(3*n+4)-A156254(n+5))`
-/

namespace A380495.P8642722140454385861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A378963 (3 * n + 4) - A156254 (n + 5)).toNat

end

end A380495.P8642722140454385861

/-!
# A380496: Lenstra excess of the n-th odd prime.

The programs for A380496, there is no canonical definition to state claims against.
-/

/-! ## A380496.P4967775135668776768

`A000290(A000073(n))%A119704(n+3)`
-/

namespace A380496.P4967775135668776768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000290 (A000073 n).toNat) (A119704 (n + 3))

end

end A380496.P4967775135668776768

/-!
# A380497: Euler transform of primorial numbers.

The programs for A380497, there is no canonical definition to state claims against.
-/

/-! ## A380497.P6330092064843243584

`A349095(A150728(n))`
-/

namespace A380497.P6330092064843243584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349095 (A150728 n).toNat

end

end A380497.P6330092064843243584

/-!
# A380498: Inverse Euler transform of primorial numbers.

The programs for A380498, there is no canonical definition to state claims against.
-/

/-! ## A380498.P2676993821812307183

`A007614(A291103(n+1))+A002293(n)`
-/

namespace A380498.P2676993821812307183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007614 (A291103 (n + 1)).toNat + A002293 n

end

end A380498.P2676993821812307183

