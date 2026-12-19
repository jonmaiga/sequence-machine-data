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
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C034
import Seq.B000.C035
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
import Seq.B000.C047
import Seq.B000.C048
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
import Seq.B001.C012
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
import Seq.B003.C003
import Seq.B003.C004
import Seq.B003.C005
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
import Seq.Opaque.C024
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A143900: Number of simple graphs on n labeled nodes containing at least one cycle subgraph, also row sums of A143899.

The programs for A143900, there is no canonical definition to state claims against.
-/

/-! ## A143900.P5479414742817831696

`A006125(n)-A001858(n)`
-/

namespace A143900.P5479414742817831696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006125 n - A001858 n

end

end A143900.P5479414742817831696

/-! ## A143900.P10137048701008682238

`2^((n²-n)/2)-A144304(∑[n]+n)`
-/

namespace A143900.P10137048701008682238
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (2 : ℝ) ^ (((n ^ 2 : ℤ) - (n : ℤ) : ℚ) / 2 : ℝ) - (A144304 (∑ j ∈ Finset.range (n + 1), f1 j + n) : ℝ)

end

end A143900.P10137048701008682238

/-! ## A143900.P16179761949346481232

`∏[A011782(n)]-A001858(n)`
-/

namespace A143900.P16179761949346481232
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j - A001858 n

end

end A143900.P16179761949346481232

/-! ## A143900.P5988569107530640840

`A000079(A161680(n))-A001858(n)`
-/

namespace A143900.P5988569107530640840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A161680 n).toNat - A001858 n

end

end A143900.P5988569107530640840

/-! ## A143900.P12590561274060792691

`A011782(A152947(n+1))-A001858(n)`
-/

namespace A143900.P12590561274060792691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 (A152947 (n + 1)).toNat - A001858 n

end

end A143900.P12590561274060792691

/-!
# A143901: Rectangular array R by antidiagonals: R(m,n) = floor((m*n+1)/2).

The programs for A143901, the canonical program `A143901.P9016660140119622348` is in `Seq.B000.C025`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A143901 has offset 1).

The definition of A143901 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(((col(n)+1)*(row(n)-col(n)+1)+1)/2)` (program `A143901.P9016660140119622348`, by `A143901.P9016660140119622348.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A143901.P9016660140119622348

`floor(((col(n)+1)*(row(n)-col(n)+1)+1)/2)`

The canonical program, it is in `Seq.B000.C025`.
-/

namespace A143901

/-- `floor(((col(n)+1)*(row(n)-col(n)+1)+1)/2)` -/
def P9016660140119622348.Spec : Prop :=
  ∀ n, P9016660140119622348.a n = A143901 (n + 1)

theorem P9016660140119622348.correct : P9016660140119622348.Spec := by
  intro n
  simp only [A143901, Nat.add_sub_cancel]

end A143901

/-! ## A143901.P10141720195434488764

`floor(((row(n)-col(n)+1)*(col(n)+1)+1)/2)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A143901.P10141720195434488764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1) * (SequenceMachineLib.triCol n + 1 : ℤ) + 1 : ℚ) / 2⌋

end

end A143901.P10141720195434488764

namespace A143901

/-- `floor(((row(n)-col(n)+1)*(col(n)+1)+1)/2)` -/
def P10141720195434488764.Spec : Prop :=
  ∀ n, P10141720195434488764.a n = A143901 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P10141720195434488764.correct : P10141720195434488764.Spec := by
  intro n
  simp only [A143901, Nat.add_sub_cancel, A143901.P10141720195434488764.a, A143901.P9016660140119622348.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A143901

/-! ## A143901.P16814604821880030946

`ceil((col(n)+1)*(row(n)-col(n)+1)/2)`
-/

namespace A143901.P16814604821880030946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((SequenceMachineLib.triCol n + 1 : ℤ) * ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1) : ℚ) / 2⌉

end

end A143901.P16814604821880030946

namespace A143901

/-- `ceil((col(n)+1)*(row(n)-col(n)+1)/2)` -/
def P16814604821880030946.Spec : Prop :=
  ∀ n, P16814604821880030946.a n = A143901 (n + 1)

end A143901

/-! ## A143901.P14769264080167584020

`round((col(n)+1)*(row(n)+1-col(n))/2)`
-/

namespace A143901.P14769264080167584020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((SequenceMachineLib.triCol n + 1 : ℤ) * ((SequenceMachineLib.triRow n + 1 : ℤ) - (SequenceMachineLib.triCol n : ℤ)) : ℚ) / 2)

end

end A143901.P14769264080167584020

namespace A143901

/-- `round((col(n)+1)*(row(n)+1-col(n))/2)` -/
def P14769264080167584020.Spec : Prop :=
  ∀ n, P14769264080167584020.a n = A143901 (n + 1)

end A143901

/-! ## A143901.P12353677997150197209

`floor(A059036(n)/2)+1`
-/

namespace A143901.P12353677997150197209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A059036 n : ℚ) / 2⌋ + 1

end

end A143901.P12353677997150197209

namespace A143901

/-- `floor(A059036(n)/2)+1` -/
def P12353677997150197209.Spec : Prop :=
  ∀ n, P12353677997150197209.a n = A143901 (n + 1)

end A143901

/-! ## A143901.P1243481767476748683

`ceil(A003991(n+1)/2)`
-/

namespace A143901.P1243481767476748683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A003991 (n + 1) : ℚ) / 2⌉

end

end A143901.P1243481767476748683

namespace A143901

/-- `ceil(A003991(n+1)/2)` -/
def P1243481767476748683.Spec : Prop :=
  ∀ n, P1243481767476748683.a n = A143901 (n + 1)

end A143901

/-! ## A143901.P8425734696830141073

`ceil(A098352(n+1)/8)`
-/

namespace A143901.P8425734696830141073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A098352 (n + 1) : ℚ) / 8⌉

end

end A143901.P8425734696830141073

namespace A143901

/-- `ceil(A098352(n+1)/8)` -/
def P8425734696830141073.Spec : Prop :=
  ∀ n, P8425734696830141073.a n = A143901 (n + 1)

end A143901

/-! ## A143901.P11025361310881928116

`round(A003991(-xor(n, -1))/2)`
-/

namespace A143901.P11025361310881928116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A003991 (-Int.xor (n : ℤ) (-1)).toNat : ℚ) / 2)

end

end A143901.P11025361310881928116

namespace A143901

/-- `round(A003991(-xor(n, -1))/2)` -/
def P11025361310881928116.Spec : Prop :=
  ∀ n, P11025361310881928116.a n = A143901 (n + 1)

end A143901

/-! ## A143901.P14181144003328344501

`round(A003991(ϕ²-(ϕ-n))/2)`
-/

namespace A143901.P14181144003328344501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A003991 (SequenceMachineLib.roundAway (Real.goldenRatio ^ 2 - (Real.goldenRatio - (n : ℝ)))).toNat : ℚ) / 2)

end

end A143901.P14181144003328344501

namespace A143901

/-- `round(A003991(ϕ²-(ϕ-n))/2)` -/
def P14181144003328344501.Spec : Prop :=
  ∀ n, P14181144003328344501.a n = A143901 (n + 1)

end A143901

/-! ## A143901.P4158323402409680248

`A008619(A059036(n))`
-/

namespace A143901.P4158323402409680248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A059036 n).toNat

end

end A143901.P4158323402409680248

namespace A143901

/-- `A008619(A059036(n))` -/
def P4158323402409680248.Spec : Prop :=
  ∀ n, P4158323402409680248.a n = A143901 (n + 1)

end A143901

/-! ## A143901.P11978416090808566299

`A065033(A003991(n+1))`
-/

namespace A143901.P11978416090808566299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 (A003991 (n + 1)).toNat

end

end A143901.P11978416090808566299

namespace A143901

/-- `A065033(A003991(n+1))` -/
def P11978416090808566299.Spec : Prop :=
  ∀ n, P11978416090808566299.a n = A143901 (n + 1)

end A143901

/-! ## A143901.P11766323177327309566

`A110654(A059036(n)+1)`
-/

namespace A143901.P11766323177327309566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (A059036 n + 1).toNat

end

end A143901.P11766323177327309566

namespace A143901

/-- `A110654(A059036(n)+1)` -/
def P11766323177327309566.Spec : Prop :=
  ∀ n, P11766323177327309566.a n = A143901 (n + 1)

end A143901

/-! ## A143901.P11389373027057349591

`A004526(A003991(n+1)+1)`
-/

namespace A143901.P11389373027057349591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A003991 (n + 1) + 1).toNat

end

end A143901.P11389373027057349591

namespace A143901

/-- `A004526(A003991(n+1)+1)` -/
def P11389373027057349591.Spec : Prop :=
  ∀ n, P11389373027057349591.a n = A143901 (n + 1)

end A143901

/-! ## A143901.P1478474921987664782

`A123108(A003991(n+1)+1)`
-/

namespace A143901.P1478474921987664782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123108 (A003991 (n + 1) + 1).toNat

end

end A143901.P1478474921987664782

namespace A143901

/-- `A123108(A003991(n+1)+1)` -/
def P1478474921987664782.Spec : Prop :=
  ∀ n, P1478474921987664782.a n = A143901 (n + 1)

end A143901

/-! ## A143901.P6381213126515602952

`A080513(A059036(n)+1)-1`
-/

namespace A143901.P6381213126515602952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080513 (A059036 n + 1).toNat - 1

end

end A143901.P6381213126515602952

namespace A143901

/-- `A080513(A059036(n)+1)-1` -/
def P6381213126515602952.Spec : Prop :=
  ∀ n, P6381213126515602952.a n = A143901 (n + 1)

end A143901

/-! ## A143901.P11834975800325927642

`A028242(xor(1, A003991(n+1)))`
-/

namespace A143901.P11834975800325927642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028242 (Int.xor 1 (A003991 (n + 1))).toNat

end

end A143901.P11834975800325927642

namespace A143901

/-- `A028242(xor(1, A003991(n+1)))` -/
def P11834975800325927642.Spec : Prop :=
  ∀ n, P11834975800325927642.a n = A143901 (n + 1)

end A143901

/-! ## A143901.P7782932592233870545

`ceil((A049627(n)+A049615(n))/2)`
-/

namespace A143901.P7782932592233870545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A049627 n + A049615 n : ℚ) / 2⌉

end

end A143901.P7782932592233870545

namespace A143901

/-- `ceil((A049627(n)+A049615(n))/2)` -/
def P7782932592233870545.Spec : Prop :=
  ∀ n, P7782932592233870545.a n = A143901 (n + 1)

end A143901

/-! ## A143901.P16260021563952439267

`A003991(n+1)-A143902(n+1)`
-/

namespace A143901.P16260021563952439267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003991 (n + 1) - A143902 (n + 1)

end

end A143901.P16260021563952439267

namespace A143901

/-- `A003991(n+1)-A143902(n+1)` -/
def P16260021563952439267.Spec : Prop :=
  ∀ n, P16260021563952439267.a n = A143901 (n + 1)

end A143901

/-! ## A143901.P15130406097541515813

`floor(A005843(A003991(n+1)+1)/4)`
-/

namespace A143901.P15130406097541515813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A005843 (A003991 (n + 1) + 1).toNat : ℚ) / 4⌋

end

end A143901.P15130406097541515813

namespace A143901

/-- `floor(A005843(A003991(n+1)+1)/4)` -/
def P15130406097541515813.Spec : Prop :=
  ∀ n, P15130406097541515813.a n = A143901 (n + 1)

end A143901

/-! ## A143901.P5775381860187124160

`A110656(A098352(n+1))`
-/

namespace A143901.P5775381860187124160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110656 (A098352 (n + 1)).toNat

end

end A143901.P5775381860187124160

namespace A143901

/-- `A110656(A098352(n+1))` -/
def P5775381860187124160.Spec : Prop :=
  ∀ n, P5775381860187124160.a n = A143901 (n + 1)

end A143901

/-!
# A143902: Rectangular array R by antidiagonals: R(m,n) = number of black squares.

The programs for A143902, the canonical program `A143902.P5916339437029833280` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A143902 has offset 1).

The definition of A143902 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A143902.P8039358902365400498

`floor((1+col(n))*(1+row(n)-col(n))/2)`
-/

namespace A143902.P8039358902365400498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((1 + SequenceMachineLib.triCol n : ℤ) * (1 + ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ))) : ℚ) / 2⌋

end

end A143902.P8039358902365400498

namespace A143902

/-- `floor((1+col(n))*(1+row(n)-col(n))/2)` -/
def P8039358902365400498.Spec : Prop :=
  ∀ n, P8039358902365400498.a n = A143902 (n + 1)

end A143902

/-! ## A143902.P791677413091421190

`ceil(((col(n)+1)*(row(n)-col(n)+1)-1)/2)`
-/

namespace A143902.P791677413091421190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((SequenceMachineLib.triCol n + 1 : ℤ) * ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1) - 1 : ℚ) / 2⌉

end

end A143902.P791677413091421190

namespace A143902

/-- `ceil(((col(n)+1)*(row(n)-col(n)+1)-1)/2)` -/
def P791677413091421190.Spec : Prop :=
  ∀ n, P791677413091421190.a n = A143902 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P791677413091421190.correct : P791677413091421190.Spec := by
  intro n
  simp only [A143902, Nat.add_sub_cancel, A143902.P791677413091421190.a, A143902.P5916339437029833280.a, A059036, A059036.P14090632459187506294.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A143902

/-! ## A143902.P13629373577335734859

`round(((col(n)+1)*(row(n)-col(n)+1)-1)/2)`
-/

namespace A143902.P13629373577335734859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((SequenceMachineLib.triCol n + 1 : ℤ) * ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1) - 1 : ℚ) / 2)

end

end A143902.P13629373577335734859

namespace A143902

/-- `round(((col(n)+1)*(row(n)-col(n)+1)-1)/2)` -/
def P13629373577335734859.Spec : Prop :=
  ∀ n, P13629373577335734859.a n = A143902 (n + 1)

end A143902

/-! ## A143902.P5916339437029833280

`ceil(A059036(n)/2)`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A143902

/-- `ceil(A059036(n)/2)` -/
def P5916339437029833280.Spec : Prop :=
  ∀ n, P5916339437029833280.a n = A143902 (n + 1)

theorem P5916339437029833280.correct : P5916339437029833280.Spec := by
  intro n
  simp only [A143902, Nat.add_sub_cancel]

end A143902

/-! ## A143902.P1241174144905891056

`floor(A003991(1+n)/2)`
-/

namespace A143902.P1241174144905891056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A003991 (1 + n) : ℚ) / 2⌋

end

end A143902.P1241174144905891056

namespace A143902

/-- `floor(A003991(1+n)/2)` -/
def P1241174144905891056.Spec : Prop :=
  ∀ n, P1241174144905891056.a n = A143902 (n + 1)

end A143902

/-! ## A143902.P2267424911047298936

`floor(A098352(n+1)/8)`
-/

namespace A143902.P2267424911047298936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A098352 (n + 1) : ℚ) / 8⌋

end

end A143902.P2267424911047298936

namespace A143902

/-- `floor(A098352(n+1)/8)` -/
def P2267424911047298936.Spec : Prop :=
  ∀ n, P2267424911047298936.a n = A143902 (n + 1)

end A143902

/-! ## A143902.P1138595135386475578

`A110654(A059036(n))`
-/

namespace A143902.P1138595135386475578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (A059036 n).toNat

end

end A143902.P1138595135386475578

namespace A143902

/-- `A110654(A059036(n))` -/
def P1138595135386475578.Spec : Prop :=
  ∀ n, P1138595135386475578.a n = A143902 (n + 1)

end A143902

/-! ## A143902.P16075916890519989061

`A004526(A003991(n+1))`
-/

namespace A143902.P16075916890519989061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A003991 (n + 1)).toNat

end

end A143902.P16075916890519989061

namespace A143902

/-- `A004526(A003991(n+1))` -/
def P16075916890519989061.Spec : Prop :=
  ∀ n, P16075916890519989061.a n = A143902 (n + 1)

end A143902

/-! ## A143902.P10824450260080718217

`A008619(A059036(n)+1)-1`
-/

namespace A143902.P10824450260080718217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A059036 n + 1).toNat - 1

end

end A143902.P10824450260080718217

namespace A143902

/-- `A008619(A059036(n)+1)-1` -/
def P10824450260080718217.Spec : Prop :=
  ∀ n, P10824450260080718217.a n = A143902 (n + 1)

end A143902

/-! ## A143902.P9821646500579394878

`floor((A049627(n)+A049615(n))/2)`
-/

namespace A143902.P9821646500579394878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A049627 n + A049615 n : ℚ) / 2⌋

end

end A143902.P9821646500579394878

namespace A143902

/-- `floor((A049627(n)+A049615(n))/2)` -/
def P9821646500579394878.Spec : Prop :=
  ∀ n, P9821646500579394878.a n = A143902 (n + 1)

end A143902

/-! ## A143902.P2391342110510949790

`round((A004247(n)+A003056(n))/2)`
-/

namespace A143902.P2391342110510949790
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A004247 n + A003056 n : ℚ) / 2)

end

end A143902.P2391342110510949790

namespace A143902

/-- `round((A004247(n)+A003056(n))/2)` -/
def P2391342110510949790.Spec : Prop :=
  ∀ n, P2391342110510949790.a n = A143902 (n + 1)

end A143902

/-! ## A143902.P9837921406100840985

`A065033(A003991(n+1)+1)-1`
-/

namespace A143902.P9837921406100840985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 (A003991 (n + 1) + 1).toNat - 1

end

end A143902.P9837921406100840985

namespace A143902

/-- `A065033(A003991(n+1)+1)-1` -/
def P9837921406100840985.Spec : Prop :=
  ∀ n, P9837921406100840985.a n = A143902 (n + 1)

end A143902

/-! ## A143902.P13372826042554633716

`A008619(A003991(n+1)+2)-2`
-/

namespace A143902.P13372826042554633716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A003991 (n + 1) + 2).toNat - 2

end

end A143902.P13372826042554633716

namespace A143902

/-- `A008619(A003991(n+1)+2)-2` -/
def P13372826042554633716.Spec : Prop :=
  ∀ n, P13372826042554633716.a n = A143902 (n + 1)

end A143902

/-! ## A143902.P6824156684959647996

`A003991(n+1)-A143901(n+1)`
-/

namespace A143902.P6824156684959647996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003991 (n + 1) - A143901 (n + 1)

end

end A143902.P6824156684959647996

namespace A143902

/-- `A003991(n+1)-A143901(n+1)` -/
def P6824156684959647996.Spec : Prop :=
  ∀ n, P6824156684959647996.a n = A143902 (n + 1)

end A143902

/-! ## A143902.P4908659337355644354

`A205400(n+1)-A128177(n+1)`
-/

namespace A143902.P4908659337355644354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A205400 (n + 1) - A128177 (n + 1)

end

end A143902.P4908659337355644354

namespace A143902

/-- `A205400(n+1)-A128177(n+1)` -/
def P4908659337355644354.Spec : Prop :=
  ∀ n, P4908659337355644354.a n = A143902 (n + 1)

end A143902

/-! ## A143902.P7192561861277419431

`round((A002260(n+1)*A004736(n+1)-1)/2)`
-/

namespace A143902.P7192561861277419431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A002260 (n + 1) * A004736 (n + 1) - 1 : ℚ) / 2)

end

end A143902.P7192561861277419431

namespace A143902

/-- `round((A002260(n+1)*A004736(n+1)-1)/2)` -/
def P7192561861277419431.Spec : Prop :=
  ∀ n, P7192561861277419431.a n = A143902 (n + 1)

end A143902

/-! ## A143902.P10517637291509161744

`A123108(A002260(n+1)*A004736(n+1))`
-/

namespace A143902.P10517637291509161744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123108 (A002260 (n + 1) * A004736 (n + 1)).toNat

end

end A143902.P10517637291509161744

namespace A143902

/-- `A123108(A002260(n+1)*A004736(n+1))` -/
def P10517637291509161744.Spec : Prop :=
  ∀ n, P10517637291509161744.a n = A143902 (n + 1)

end A143902

/-! ## A143902.P18348075076435895698

`A004396(A143998(n+1))`
-/

namespace A143902.P18348075076435895698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004396 (A143998 (n + 1)).toNat

end

end A143902.P18348075076435895698

namespace A143902

/-- `A004396(A143998(n+1))` -/
def P18348075076435895698.Spec : Prop :=
  ∀ n, P18348075076435895698.a n = A143902 (n + 1)

end A143902

/-! ## A143902.P14086155705699216973

`A334922(n+1)-A243866(n+1)`
-/

namespace A143902.P14086155705699216973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334922 (n + 1) - A243866 (n + 1)

end

end A143902.P14086155705699216973

namespace A143902

/-- `A334922(n+1)-A243866(n+1)` -/
def P14086155705699216973.Spec : Prop :=
  ∀ n, P14086155705699216973.a n = A143902 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14086155705699216973.correct : P14086155705699216973.Spec := by
  intro n
  simp only [A143902, Nat.add_sub_cancel, A143902.P14086155705699216973.a, A143902.P5916339437029833280.a, A059036, A059036.P14090632459187506294.a, A243866, A243866.P17842490002735257572.a, A334922, A334922.P17964154798392453556.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A143902

/-! ## A143902.P7883459400419370866

`A057554(A098359(n+1))`
-/

namespace A143902.P7883459400419370866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057554 (A098359 (n + 1)).toNat

end

end A143902.P7883459400419370866

namespace A143902

/-- `A057554(A098359(n+1))` -/
def P7883459400419370866.Spec : Prop :=
  ∀ n, P7883459400419370866.a n = A143902 (n + 1)

end A143902

/-!
# A143903: A positive integer k is included if |(number of 0's in binary k) - (number of 1's in binary k)| divides k.

The programs for A143903, the canonical program `A143903.P8390654288726678182` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A143903 has offset 1).

The definition of A143903 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4474 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A143903.P8390654288726678182

`eq[n+1, lcm(n+1, A037861(n+1))]+1`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A143903

/-- `eq[n+1, lcm(n+1, A037861(n+1))]+1` -/
def P8390654288726678182.Spec : Prop :=
  ∀ n, (P8390654288726678182.a n : ℤ) = A143903 (n + 1)

theorem P8390654288726678182.correct : P8390654288726678182.Spec := by
  intro n
  simp only [A143903, Nat.add_sub_cancel]

end A143903

/-! ## A143903.P15241181475644340458

`eq[n, lcm(A028310(n), A037861(n))]`
-/

namespace A143903.P15241181475644340458
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A028310 n) (A037861 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A143903.P15241181475644340458

namespace A143903

/-- `eq[n, lcm(A028310(n), A037861(n))]` -/
def P15241181475644340458.Spec : Prop :=
  ∀ n, (P15241181475644340458.a n : ℤ) = A143903 (n + 1)

end A143903

/-! ## A143903.P15541824053659731970

`eq[lcm(n, A145037(n)), A028310(n)]`
-/

namespace A143903.P15541824053659731970
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (n : ℤ) (A145037 n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A143903.P15541824053659731970

namespace A143903

/-- `eq[lcm(n, A145037(n)), A028310(n)]` -/
def P15541824053659731970.Spec : Prop :=
  ∀ n, (P15541824053659731970.a n : ℤ) = A143903 (n + 1)

end A143903

/-!
# A143905: Positive integers n that are palindromic in base 2 and whose binary representation has the same number of 0's as 1's.

The programs for A143905, the canonical program `A143905.P2500942792488700207` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A143905 has offset 1).

The definition of A143905 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A030101, A031443, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A143905.P2500942792488700207

`A031443(n+1)*2^A070939(A031443(n+1))+A030101(A031443(n+1))`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A143905

/-- `A031443(n+1)*2^A070939(A031443(n+1))+A030101(A031443(n+1))` -/
def P2500942792488700207.Spec : Prop :=
  ∀ n, P2500942792488700207.a n = (A143905 (n + 1) : ℚ)

end A143905

/-! ## A143905.P14556348901338895646

`A048701(A031443(1+n))`
-/

namespace A143905.P14556348901338895646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048701 (A031443 (1 + n)).toNat

end

end A143905.P14556348901338895646

namespace A143905

/-- `A048701(A031443(1+n))` -/
def P14556348901338895646.Spec : Prop :=
  ∀ n, P14556348901338895646.a n = A143905 (n + 1)

end A143905

/-! ## A143905.P4327067562106861004

`3*A048702(eq[A000120(n), A023416(n)])`
-/

namespace A143905.P4327067562106861004
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023416 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A048702 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A143905.P4327067562106861004

namespace A143905

/-- `3*A048702(eq[A000120(n), A023416(n)])` -/
def P4327067562106861004.Spec : Prop :=
  ∀ n, P4327067562106861004.a n = A143905 (n + 1)

end A143905

/-! ## A143905.P13842261408094941929

`3*A048702(eq[A130706(n), A145037(n)])`
-/

namespace A143905.P13842261408094941929
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130706 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145037 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A048702 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A143905.P13842261408094941929

namespace A143905

/-- `3*A048702(eq[A130706(n), A145037(n)])` -/
def P13842261408094941929.Spec : Prop :=
  ∀ n, P13842261408094941929.a n = A143905 (n + 1)

end A143905

/-! ## A143905.P14333863206668701710

`3*A048702(eq[A145037(n), A151665(n)])`
-/

namespace A143905.P14333863206668701710
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145037 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151665 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A048702 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A143905.P14333863206668701710

namespace A143905

/-- `3*A048702(eq[A145037(n), A151665(n)])` -/
def P14333863206668701710.Spec : Prop :=
  ∀ n, P14333863206668701710.a n = A143905 (n + 1)

end A143905

/-! ## A143905.P3912560324336367011

`∩[A392236(n+1), A048701(n)]`
-/

namespace A143905.P3912560324336367011
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392236 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048701 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A143905.P3912560324336367011

namespace A143905

/-- `∩[A392236(n+1), A048701(n)]` -/
def P3912560324336367011.Spec : Prop :=
  ∀ n, (P3912560324336367011.a n : ℤ) = A143905 (n + 1)

end A143905

/-! ## A143905.P7187095063027977651

`∩[A163170(n+1), A392236(n+1)]`
-/

namespace A143905.P7187095063027977651
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163170 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392236 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A143905.P7187095063027977651

namespace A143905

/-- `∩[A163170(n+1), A392236(n+1)]` -/
def P7187095063027977651.Spec : Prop :=
  ∀ n, (P7187095063027977651.a n : ℤ) = A143905 (n + 1)

end A143905

/-! ## A143905.P10206178067125781160

`∩[A306740(n+1), A392236(n+1)]`
-/

namespace A143905.P10206178067125781160
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306740 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392236 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A143905.P10206178067125781160

namespace A143905

/-- `∩[A306740(n+1), A392236(n+1)]` -/
def P10206178067125781160.Spec : Prop :=
  ∀ n, (P10206178067125781160.a n : ℤ) = A143905 (n + 1)

end A143905

/-! ## A143905.P16715070782525442356

`∩[A392980(n+1), A048701(n)]`
-/

namespace A143905.P16715070782525442356
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392980 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048701 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A143905.P16715070782525442356

namespace A143905

/-- `∩[A392980(n+1), A048701(n)]` -/
def P16715070782525442356.Spec : Prop :=
  ∀ n, (P16715070782525442356.a n : ℤ) = A143905 (n + 1)

end A143905

/-! ## A143905.P495849056238161970

`∩[A006995(n+1), A392980(n+1)]`
-/

namespace A143905.P495849056238161970
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006995 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392980 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A143905.P495849056238161970

namespace A143905

/-- `∩[A006995(n+1), A392980(n+1)]` -/
def P495849056238161970.Spec : Prop :=
  ∀ n, (P495849056238161970.a n : ℤ) = A143905 (n + 1)

end A143905

/-! ## A143905.P17312429190928353594

`∩[A163170(n+1), A392980(n+1)]`
-/

namespace A143905.P17312429190928353594
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163170 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392980 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A143905.P17312429190928353594

namespace A143905

/-- `∩[A163170(n+1), A392980(n+1)]` -/
def P17312429190928353594.Spec : Prop :=
  ∀ n, (P17312429190928353594.a n : ℤ) = A143905 (n + 1)

end A143905

/-! ## A143905.P10016959551259105333

`∩[A306740(n+1), A392980(n+1)]`
-/

namespace A143905.P10016959551259105333
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306740 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392980 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A143905.P10016959551259105333

namespace A143905

/-- `∩[A306740(n+1), A392980(n+1)]` -/
def P10016959551259105333.Spec : Prop :=
  ∀ n, (P10016959551259105333.a n : ℤ) = A143905 (n + 1)

end A143905

/-!
# A143906: a(n) is A143905(n) written in binary.

The programs for A143906, the canonical program `A143906.P13655569294862373242` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A143906 has offset 1).

The definition of A143906 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1047 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A143906.P13655569294862373242

`A342036(A031443(1+n))`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A143906

/-- `A342036(A031443(1+n))` -/
def P13655569294862373242.Spec : Prop :=
  ∀ n, P13655569294862373242.a n = A143906 (n + 1)

theorem P13655569294862373242.correct : P13655569294862373242.Spec := by
  intro n
  simp only [A143906, Nat.add_sub_cancel]

end A143906

/-! ## A143906.P616185040816131624

`∩[A071925(n+1), A342036(n)]`
-/

namespace A143906.P616185040816131624
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071925 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342036 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A143906.P616185040816131624

namespace A143906

/-- `∩[A071925(n+1), A342036(n)]` -/
def P616185040816131624.Spec : Prop :=
  ∀ n, (P616185040816131624.a n : ℤ) = A143906 (n + 1)

end A143906

/-! ## A143906.P8094799930985579985

`A007088(A143905(n+1))`
-/

namespace A143906.P8094799930985579985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A143905 (n + 1)).toNat

end

end A143906.P8094799930985579985

namespace A143906

/-- `A007088(A143905(n+1))` -/
def P8094799930985579985.Spec : Prop :=
  ∀ n, P8094799930985579985.a n = A143906 (n + 1)

end A143906

/-!
# A143907: If n = product{primes p(k)|n} p(k)^b(n,p(k)), where p(k) is the k-th prime that divides n (when these primes are listed from smallest to largest) and each b(n,p(k)) is a positive integer, then the sequence contains the non-prime-powers n such that p(k)^b(n,p(k)) < p(k+1) for all k, 1<=k<= -1 + number of distinct prime divisors of n.

The programs for A143907, there is no canonical definition to state claims against.
-/

/-! ## A143907.P13353234667986627511

`filter[A057714(1+n), A168185(#)]`
-/

namespace A143907.P13353234667986627511
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057714 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A168185 (f1 j).toNat = 1) n)

end

end A143907.P13353234667986627511

/-! ## A143907.P496361040413563077

`∩[A057714(n+1), A064598(n+1)]`
-/

namespace A143907.P496361040413563077
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057714 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064598 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A143907.P496361040413563077

/-! ## A143907.P12393801811986651458

`∩[A057714(n+1), A168186(n+1)]`
-/

namespace A143907.P12393801811986651458
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057714 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168186 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A143907.P12393801811986651458

/-! ## A143907.P9646899811763075317

`∪[A007304(n+1), A132982(n+1)]`
-/

namespace A143907.P9646899811763075317
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007304 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132982 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A143907.P9646899811763075317

/-! ## A143907.P3801769291387724829

`∪[A029702(n+1), A132982(n+1)]`
-/

namespace A143907.P3801769291387724829
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029702 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132982 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A143907.P3801769291387724829

/-! ## A143907.P5084053151402068723

`∪[A046401(n+1), A132982(n+1)]`
-/

namespace A143907.P5084053151402068723
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046401 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132982 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A143907.P5084053151402068723

/-! ## A143907.P702677380233204721

`∪[A046712(n+1), A132982(n+1)]`
-/

namespace A143907.P702677380233204721
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046712 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132982 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A143907.P702677380233204721

/-! ## A143907.P8456665862831097578

`∪[A052053(n+1), A132982(n+1)]`
-/

namespace A143907.P8456665862831097578
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052053 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132982 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A143907.P8456665862831097578

/-! ## A143907.P5694346698914897462

`∪[A068919(n+1), A132982(n+1)]`
-/

namespace A143907.P5694346698914897462
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068919 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132982 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A143907.P5694346698914897462

/-! ## A143907.P13373551113490635690

`∪[A093599(n+1), A132982(n+1)]`
-/

namespace A143907.P13373551113490635690
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093599 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132982 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A143907.P13373551113490635690

/-!
# A143909: A positive integer k is included if the number of digits in the binary representation of k is a multiple of the number of zeros in the binary representation of k.

The programs for A143909, the canonical program `A143909.P14085744542881538141` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A143909 has offset 1).

The definition of A143909 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1797 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A143909.P14085744542881538141

`eq[A080791(n), A099244(A028310(n))]`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A143909

/-- `eq[A080791(n), A099244(A028310(n))]` -/
def P14085744542881538141.Spec : Prop :=
  ∀ n, (P14085744542881538141.a n : ℤ) = A143909 (n + 1)

theorem P14085744542881538141.correct : P14085744542881538141.Spec := by
  intro n
  simp only [A143909, Nat.add_sub_cancel]

end A143909

/-! ## A143909.P12928043965201083247

`eq[A080791(n), A099244(A000038(n)+n)]`
-/

namespace A143909.P12928043965201083247
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080791 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099244 (A000038 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A143909.P12928043965201083247

namespace A143909

/-- `eq[A080791(n), A099244(A000038(n)+n)]` -/
def P12928043965201083247.Spec : Prop :=
  ∀ n, (P12928043965201083247.a n : ℤ) = A143909 (n + 1)

end A143909

/-! ## A143909.P18033820270341647125

`eq[A080791(n)*A099246(n), A070939(n)]`
-/

namespace A143909.P18033820270341647125
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080791 n * A099246 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070939 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A143909.P18033820270341647125

namespace A143909

/-- `eq[A080791(n)*A099246(n), A070939(n)]` -/
def P18033820270341647125.Spec : Prop :=
  ∀ n, (P18033820270341647125.a n : ℤ) = A143909 (n + 1)

end A143909

/-! ## A143909.P11786634365612015978

`eq[A023416(n)*A099246(n), A029837(n+1)]`
-/

namespace A143909.P11786634365612015978
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023416 n * A099246 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029837 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A143909.P11786634365612015978

namespace A143909

/-- `eq[A023416(n)*A099246(n), A029837(n+1)]` -/
def P11786634365612015978.Spec : Prop :=
  ∀ n, (P11786634365612015978.a n : ℤ) = A143909 (n + 1)

end A143909

/-! ## A143909.P3103291484210400085

`eq[A080791(n), A284558(A073138(n))]`
-/

namespace A143909.P3103291484210400085
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080791 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284558 (A073138 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A143909.P3103291484210400085

namespace A143909

/-- `eq[A080791(n), A284558(A073138(n))]` -/
def P3103291484210400085.Spec : Prop :=
  ∀ n, (P3103291484210400085.a n : ℤ) = A143909 (n + 1)

end A143909

/-! ## A143909.P17086846841833837073

`eq[A080791(n), A099244(A065033(2*n))]`
-/

namespace A143909.P17086846841833837073
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080791 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099244 (A065033 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A143909.P17086846841833837073

namespace A143909

/-- `eq[A080791(n), A099244(A065033(2*n))]` -/
def P17086846841833837073.Spec : Prop :=
  ∀ n, (P17086846841833837073.a n : ℤ) = A143909 (n + 1)

end A143909

/-! ## A143909.P11081478181397308765

`eq[A052409(A176893(n)), A080791(n)]`
-/

namespace A143909.P11081478181397308765
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052409 (A176893 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080791 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A143909.P11081478181397308765

namespace A143909

/-- `eq[A052409(A176893(n)), A080791(n)]` -/
def P11081478181397308765.Spec : Prop :=
  ∀ n, (P11081478181397308765.a n : ℤ) = A143909 (n + 1)

end A143909

/-! ## A143909.P2955938676554715322

`eq[A080791(n), A099244(A233583(n+1))]`
-/

namespace A143909.P2955938676554715322
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080791 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099244 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A143909.P2955938676554715322

namespace A143909

/-- `eq[A080791(n), A099244(A233583(n+1))]` -/
def P2955938676554715322.Spec : Prop :=
  ∀ n, (P2955938676554715322.a n : ℤ) = A143909 (n + 1)

end A143909

/-!
# A143912: Primes of the form : 2*p+1=p1(prime), 2*p1+3=p2(prime), 2*p2+5=p3(prime).

The programs for A143912, there is no canonical definition to state claims against.
-/

/-! ## A143912.P1219580434198226387

`∩[A115449(n+1), A173135(n+1)]`
-/

namespace A143912.P1219580434198226387
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115449 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173135 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A143912.P1219580434198226387

/-!
# A143914: Numerators of continued fraction convergents to e^(W(e-1)/(e-1)) where W(z) denotes the Lambert W function and e = 2.718281828...

The programs for A143914, there is no canonical definition to state claims against.
-/

/-! ## A143914.P13467018251583186451

`A067539(or(2^n, gcd(n+1, (9-n)^13)))`
-/

namespace A143914.P13467018251583186451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067539 (Nat.lor (2 ^ n) (Int.gcd (n + 1 : ℤ) ((9 - (n : ℤ)) ^ 13)))

end

end A143914.P13467018251583186451

/-! ## A143914.P13560264204013273841

`A054225(A018261(n+4))-1`
-/

namespace A143914.P13560264204013273841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054225 (A018261 (n + 4)).toNat - 1

end

end A143914.P13560264204013273841

/-!
# A143916: G.f. A(x) satisfies: A(x) = 1+x + x^2*A(x)*A'(x).

The programs for A143916, there is no canonical definition to state claims against.
-/

/-! ## A143916.P16274737835116707648

`A319198(A064317(n!))`
-/

namespace A143916.P16274737835116707648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319198 (A064317 (Nat.factorial n)).toNat

end

end A143916.P16274737835116707648

/-! ## A143916.P17296137882513800163

`A126208((n+1)!-∑{e}[n+1, #])`
-/

namespace A143916.P17296137882513800163
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126208 (Nat.factorial (n + 1) - ∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p)

end

end A143916.P17296137882513800163

/-! ## A143916.P154449468637491222

`A039698(row(A330475(n)))`
-/

namespace A143916.P154449468637491222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039698 (SequenceMachineLib.triRow (A330475 n).toNat)

end

end A143916.P154449468637491222

/-!
# A143917: G.f. A(x) satisfies A(x) = 1/(1-x) + x^2*A(x)*A'(x).

The programs for A143917, there is no canonical definition to state claims against.
-/

/-! ## A143917.P16467564256434321270

`A288156(A004523(4*n*a(n-1)+1))` with `a(0)=1`
-/

namespace A143917.P16467564256434321270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A288156 (A004523 (4 * ((n : ℤ) * a (n - 1)) + 1).toNat).toNat

end

end A143917.P16467564256434321270

/-! ## A143917.P17026476735121178571

`A397446(n!)+n!`
-/

namespace A143917.P17026476735121178571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397446 (Nat.factorial n) + (Nat.factorial n : ℤ)

end

end A143917.P17026476735121178571

/-!
# A143918: G.f. A(x) satisfies: A(x) = 1/(1-x)^2 + x^2*A'(x).

The programs for A143918, the canonical program `A143918.P12548579269651940669` is in `Seq.B000.C025`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A143918 has offset 0).

The definition of A143918 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A143918.P12548579269651940669

`(n-1)*a(n-1)+n+1` with `a(0)=1`

The canonical program, it is in `Seq.B000.C025`.
-/

namespace A143918

/-- `(n-1)*a(n-1)+n+1` -/
def P12548579269651940669.Spec : Prop :=
  ∀ n, P12548579269651940669.a n = A143918 n

theorem P12548579269651940669.correct : P12548579269651940669.Spec := by
  intro n
  simp only [A143918]

end A143918

/-! ## A143918.P17683748758296591809

`record[(n-2)*a(n-1)+n]` with `a(0)=1`
-/

namespace A143918.P17683748758296591809
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  ((n : ℤ) - 2) * f1 (n - 1) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A143918.P17683748758296591809

namespace A143918

/-- `record[(n-2)*a(n-1)+n]` -/
def P17683748758296591809.Spec : Prop :=
  ∀ n, P17683748758296591809.a n = A143918 n

end A143918

/-! ## A143918.P16217119583374578405

`record[n-(2-n)*a(n-1)]` with `a(0)=1`
-/

namespace A143918.P16217119583374578405
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  (n : ℤ) - (2 - (n : ℤ)) * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A143918.P16217119583374578405

namespace A143918

/-- `record[n-(2-n)*a(n-1)]` -/
def P16217119583374578405.Spec : Prop :=
  ∀ n, P16217119583374578405.a n = A143918 n

end A143918

/-! ## A143918.P17576239667961144641

`(1+a(n-1))*(n-1)+2` with `a(0)=1`
-/

namespace A143918.P17576239667961144641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (1 + a (n - 1)) * ((n : ℤ) - 1) + 2

end

end A143918.P17576239667961144641

namespace A143918

/-- `(1+a(n-1))*(n-1)+2` -/
def P17576239667961144641.Spec : Prop :=
  ∀ n, P17576239667961144641.a n = A143918 n

end A143918

/-! ## A143918.P6431467920297735216

`1-((1-n)*a(n-1)-n)` with `a(0)=1`
-/

namespace A143918.P6431467920297735216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  1 - ((1 - (n : ℤ)) * a (n - 1) - (n : ℤ))

end

end A143918.P6431467920297735216

namespace A143918

/-- `1-((1-n)*a(n-1)-n)` -/
def P6431467920297735216.Spec : Prop :=
  ∀ n, P6431467920297735216.a n = A143918 n

/-- Found by the tactic `unfold_ring`. -/
theorem P6431467920297735216.correct : P6431467920297735216.Spec := by
  intro n
  simp only [A143918, Nat.add_sub_cancel, A143918.P6431467920297735216.a, A143918.P12548579269651940669.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A143918

/-! ## A143918.P7644084028926689112

`lcm(1-n, a(n-1))+1+n` with `a(0)=1`
-/

namespace A143918.P7644084028926689112
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Int.lcm (1 - (n : ℤ)) (a (n - 1) : ℤ) + 1 + n

end

end A143918.P7644084028926689112

namespace A143918

/-- `lcm(1-n, a(n-1))+1+n` -/
def P7644084028926689112.Spec : Prop :=
  ∀ n, (P7644084028926689112.a n : ℤ) = A143918 n

end A143918

/-! ## A143918.P13909430429710120578

`a(n-1)/(n-1)^(-1)+n+1` with `a(0)=1, a(1)=2`
-/

namespace A143918.P13909430429710120578
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n - 1) / ((n : ℤ) - 1 : ℚ) ^ (-1 : ℤ) + (n + 1 : ℚ)

end

end A143918.P13909430429710120578

namespace A143918

/-- `a(n-1)/(n-1)^(-1)+n+1` -/
def P13909430429710120578.Spec : Prop :=
  ∀ n, P13909430429710120578.a n = (A143918 n : ℚ)

end A143918

/-! ## A143918.P4857009178066228633

`n+1+a(A023443(n))*A023443(n)` with `a(0)=1`
-/

namespace A143918.P4857009178066228633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (n + 1 : ℤ) + a (A023443 n).toNat * A023443 n

end

end A143918.P4857009178066228633

namespace A143918

/-- `n+1+a(A023443(n))*A023443(n)` -/
def P4857009178066228633.Spec : Prop :=
  ∀ n, P4857009178066228633.a n = A143918 n

end A143918

/-! ## A143918.P12015679661761377003

`A111063(n)+A007526(n)/A028310(n)`
-/

namespace A143918.P12015679661761377003
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A111063 n : ℚ) + (A007526 n : ℚ) / (A028310 n : ℚ)

end

end A143918.P12015679661761377003

namespace A143918

/-- `A111063(n)+A007526(n)/A028310(n)` -/
def P12015679661761377003.Spec : Prop :=
  ∀ n, P12015679661761377003.a n = (A143918 n : ℚ)

end A143918

/-!
# A143920: E.g.f. satisfies: A(x) = 1 + x*exp(2*Integral A(x) dx).

The programs for A143920, there is no canonical definition to state claims against.
-/

/-! ## A143920.P17219371008567404426

`n*(A350969(a(n-1))+a(n-1))` with `a(0)=1, a(1)=1`
-/

namespace A143920.P17219371008567404426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  (n : ℤ) * (A350969 (a (n - 1)).toNat + a (n - 1))

end

end A143920.P17219371008567404426

/-! ## A143920.P10947922253961730223

`A286956(2*A052860(n))`
-/

namespace A143920.P10947922253961730223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286956 (2 * A052860 n).toNat

end

end A143920.P10947922253961730223

/-!
# A143921: E.g.f. A(x) satisfies: A(x) = exp(x + x*Integral A(x) dx).

The programs for A143921, there is no canonical definition to state claims against.
-/

/-! ## A143921.P15052426193285097639

`A004396(A302749(n+1)+A180191(n+1))`
-/

namespace A143921.P15052426193285097639
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004396 (A302749 (n + 1) + A180191 (n + 1)).toNat

end

end A143921.P15052426193285097639

/-! ## A143921.P17015481349726576636

`A103221(n!*floor((n+1)*sqrt(6)))`
-/

namespace A143921.P17015481349726576636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103221 ((Nat.factorial n : ℤ) * ⌊(n + 1 : ℝ) * Real.sqrt (6 : ℝ)⌋).toNat

end

end A143921.P17015481349726576636

/-!
# A143922: E.g.f. A(x) satisfies: A(x) = 1 + x*exp(Integral A(x)^2 dx).

The programs for A143922, there is no canonical definition to state claims against.
-/

/-! ## A143922.P924974047169553142

`A362798(n)+A028422(A101483(n))`
-/

namespace A143922.P924974047169553142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362798 n + A028422 (A101483 n).toNat

end

end A143922.P924974047169553142

/-!
# A143923: E.g.f. A(x) satisfies: A(x) = 1 + x*exp(Integral A(x)^3 dx).

The programs for A143923, there is no canonical definition to state claims against.
-/

/-! ## A143923.P10900938368438377435

`lcm(lcm(8, a(n-1))-2, A085709(2*n))` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A143923.P10900938368438377435
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 2] fun n a =>
  Int.lcm ((Nat.lcm 8 (a (n - 1)) : ℤ) - 2) (A085709 (2 * n))

end

end A143923.P10900938368438377435

/-! ## A143923.P10422391693420295999

`A262694(A118804(n)+1)`
-/

namespace A143923.P10422391693420295999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262694 (A118804 n + 1).toNat

end

end A143923.P10422391693420295999

/-!
# A143924: E.g.f. A(x) satisfies: A(x) = 1 + x*exp(Integral A(x)^4 dx).

The programs for A143924, there is no canonical definition to state claims against.
-/

/-! ## A143924.P16539570021021062505

`lcm(n, A248560(a(n-1)+n)-1)` with `a(0)=1`
-/

namespace A143924.P16539570021021062505
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Int.lcm (n : ℤ) (A248560 (a (n - 1) + n) - 1)

end

end A143924.P16539570021021062505

/-! ## A143924.P6694051602401702227

`∑[A008612(∑[A055860(n)])]`
-/

namespace A143924.P6694051602401702227
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055860 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008612 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143924.P6694051602401702227

/-!
# A143925: E.g.f. A(x) satisfies A(x) = exp(x + x^2*A'(x)).

The programs for A143925, there is no canonical definition to state claims against.
-/

/-! ## A143925.P9986381621599864085

`A348710(C(2^n, n))+1`
-/

namespace A143925.P9986381621599864085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348710 (Nat.choose (2 ^ n) n) + 1

end

end A143925.P9986381621599864085

/-!
# A143926: G.f. satisfies: A(x) = 1 + x*A(x)*A(-x) + x^2*A(x)^2*A(-x)^2.

The programs for A143926, there is no canonical definition to state claims against.
-/

/-! ## A143926.P8201648171036500125

`A378292(A165157(n))`
-/

namespace A143926.P8201648171036500125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378292 (A165157 n).toNat

end

end A143926.P8201648171036500125

/-!
# A143927: G.f. A(x) satisfies A(x) = (1 + x*A(x) + x^2*A(x)^2)^2.

The programs for A143927, the canonical program `A143927.P1718052944854013884` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A143927 has offset 0).

The definition of A143927 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A143927.P1718052944854013884

`((24*n+12)*A006605(n)+(3*n+5)*A006605(n+1))/(13*n+17)`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A143927

/-- `((24*n+12)*A006605(n)+(3*n+5)*A006605(n+1))/(13*n+17)` -/
def P1718052944854013884.Spec : Prop :=
  ∀ n, P1718052944854013884.a n = (A143927 n : ℚ)

end A143927

/-! ## A143927.P1328177050906112238

`A378292(∑[3+n])`
-/

namespace A143927.P1328177050906112238
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378292 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A143927.P1328177050906112238

namespace A143927

/-- `A378292(∑[3+n])` -/
def P1328177050906112238.Spec : Prop :=
  ∀ n, P1328177050906112238.a n = A143927 n

end A143927

/-! ## A143927.P13397487297689437434

`A143926(2*(1+n))`
-/

namespace A143927.P13397487297689437434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143926 (2 * (1 + n))

end

end A143927.P13397487297689437434

namespace A143927

/-- `A143926(2*(1+n))` -/
def P13397487297689437434.Spec : Prop :=
  ∀ n, P13397487297689437434.a n = A143927 n

end A143927

/-! ## A143927.P946853405085817233

`record[A143926(and(n, n+1))]`
-/

namespace A143927.P946853405085817233
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143926 (Nat.land n (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A143927.P946853405085817233

namespace A143927

/-- `record[A143926(and(n, n+1))]` -/
def P946853405085817233.Spec : Prop :=
  ∀ n, P946853405085817233.a n = A143927 n

end A143927

/-! ## A143927.P16115402258713932778

`record[A143926(A005131(n))]`
-/

namespace A143927.P16115402258713932778
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143926 (A005131 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A143927.P16115402258713932778

namespace A143927

/-- `record[A143926(A005131(n))]` -/
def P16115402258713932778.Spec : Prop :=
  ∀ n, P16115402258713932778.a n = A143927 n

end A143927

/-! ## A143927.P6718194180357904252

`record[A143926(A014681(n))]`
-/

namespace A143927.P6718194180357904252
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143926 (A014681 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A143927.P6718194180357904252

namespace A143927

/-- `record[A143926(A014681(n))]` -/
def P6718194180357904252.Spec : Prop :=
  ∀ n, P6718194180357904252.a n = A143927 n

end A143927

/-! ## A143927.P1818134906345553398

`record[A143926(A133265(n))]`
-/

namespace A143927.P1818134906345553398
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143926 (A133265 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A143927.P1818134906345553398

namespace A143927

/-- `record[A143926(A133265(n))]` -/
def P1818134906345553398.Spec : Prop :=
  ∀ n, P1818134906345553398.a n = A143927 n

end A143927

/-! ## A143927.P8479780197241744679

`record[A033999(n)*A143926(n)]`
-/

namespace A143927.P8479780197241744679
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n * A143926 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A143927.P8479780197241744679

namespace A143927

/-- `record[A033999(n)*A143926(n)]` -/
def P8479780197241744679.Spec : Prop :=
  ∀ n, P8479780197241744679.a n = A143927 n

end A143927

/-! ## A143927.P15183140817534551639

`record[A143926(n)/A000034(n)]`
-/

namespace A143927.P15183140817534551639
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A143926 n : ℚ) / (A000034 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A143927.P15183140817534551639

namespace A143927

/-- `record[A143926(n)/A000034(n)]` -/
def P15183140817534551639.Spec : Prop :=
  ∀ n, P15183140817534551639.a n = (A143927 n : ℚ)

end A143927

/-! ## A143927.P15377351487323256918

`record[A143926(n)/A001511(n+1)]`
-/

namespace A143927.P15377351487323256918
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A143926 n : ℚ) / (A001511 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A143927.P15377351487323256918

namespace A143927

/-- `record[A143926(n)/A001511(n+1)]` -/
def P15377351487323256918.Spec : Prop :=
  ∀ n, P15377351487323256918.a n = (A143927 n : ℚ)

end A143927

/-! ## A143927.P8309268379124183548

`∑{#}[n, A006605(#)*A006605(n-#)]`
-/

namespace A143927.P8309268379124183548
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A006605 k * A006605 (n - k)

end

end A143927.P8309268379124183548

namespace A143927

/-- `∑{#}[n, A006605(#)*A006605(n-#)]` -/
def P8309268379124183548.Spec : Prop :=
  ∀ n, P8309268379124183548.a n = A143927 n

end A143927

/-! ## A143927.P11320966858595909732

`A027909(n)/(n+1)`
-/

namespace A143927.P11320966858595909732
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A027909 n : ℚ) / (n + 1 : ℚ)

end

end A143927.P11320966858595909732

namespace A143927

/-- `A027909(n)/(n+1)` -/
def P11320966858595909732.Spec : Prop :=
  ∀ n, P11320966858595909732.a n = (A143927 n : ℚ)

end A143927

/-!
# A143928: 2*p^2, for p an odd prime.

The programs for A143928, the canonical program `A143928.P14190391261956861434` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A143928 has offset 1).

The definition of A143928 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A143928.P14190391261956861434

`A079704(n+2)`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A143928

/-- `A079704(n+2)` -/
def P14190391261956861434.Spec : Prop :=
  ∀ n, P14190391261956861434.a n = A143928 (n + 1)

theorem P14190391261956861434.correct : P14190391261956861434.Spec := by
  intro n
  simp only [A143928, Nat.add_sub_cancel]

end A143928

/-! ## A143928.P3876845710125273160

`2*A001248(n+2)`
-/

namespace A143928.P3876845710125273160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A001248 (n + 2)

end

end A143928.P3876845710125273160

namespace A143928

/-- `2*A001248(n+2)` -/
def P3876845710125273160.Spec : Prop :=
  ∀ n, P3876845710125273160.a n = A143928 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3876845710125273160.correct : P3876845710125273160.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A143928] [A143928.P3876845710125273160.a, A143928.P14190391261956861434.a] [A001248, A001248.P16278241061688229202.a, A079704, A079704.P2518524558801344655.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a]

end A143928

/-! ## A143928.P3379888511214734384

`2*p?[2*n+1]²`
-/

namespace A143928.P3379888511214734384
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) ^ 2

end

end A143928.P3379888511214734384

namespace A143928

/-- `2*p?[2*n+1]²` -/
def P3379888511214734384.Spec : Prop :=
  ∀ n, (P3379888511214734384.a n : ℤ) = A143928 (n + 1)

end A143928

/-! ## A143928.P4983069355656037887

`lcm(2, p?[n+1+n]²)`
-/

namespace A143928.P4983069355656037887
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) ^ 2)

end

end A143928.P4983069355656037887

namespace A143928

/-- `lcm(2, p?[n+1+n]²)` -/
def P4983069355656037887.Spec : Prop :=
  ∀ n, (P4983069355656037887.a n : ℤ) = A143928 (n + 1)

end A143928

/-! ## A143928.P5070567705356589761

`2*p?[2*n+1]*p?[2*n+1]`
-/

namespace A143928.P5070567705356589761
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) * f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n)

end

end A143928.P5070567705356589761

namespace A143928

/-- `2*p?[2*n+1]*p?[2*n+1]` -/
def P5070567705356589761.Spec : Prop :=
  ∀ n, (P5070567705356589761.a n : ℤ) = A143928 (n + 1)

end A143928

/-! ## A143928.P12839918815092580445

`2*A065091(n+1)²`
-/

namespace A143928.P12839918815092580445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A065091 (n + 1) ^ 2

end

end A143928.P12839918815092580445

namespace A143928

/-- `2*A065091(n+1)²` -/
def P12839918815092580445.Spec : Prop :=
  ∀ n, P12839918815092580445.a n = A143928 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12839918815092580445.correct : P12839918815092580445.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A143928] [A143928.P12839918815092580445.a, A143928.P14190391261956861434.a] [A065091, A065091.P6971844946592549357.a, A079704, A079704.P2518524558801344655.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a]

end A143928

/-! ## A143928.P8610147175025931634

`4*A216244(n+2)+2`
-/

namespace A143928.P8610147175025931634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A216244 (n + 2) + 2

end

end A143928.P8610147175025931634

namespace A143928

/-- `4*A216244(n+2)+2` -/
def P8610147175025931634.Spec : Prop :=
  ∀ n, P8610147175025931634.a n = A143928 (n + 1)

end A143928

/-! ## A143928.P170622836089864575

`4*A066885(n+2)-2`
-/

namespace A143928.P170622836089864575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A066885 (n + 2) - 2

end

end A143928.P170622836089864575

namespace A143928

/-- `4*A066885(n+2)-2` -/
def P170622836089864575.Spec : Prop :=
  ∀ n, P170622836089864575.a n = A143928 (n + 1)

end A143928

/-! ## A143928.P3925874269094407825

`2*Δ[A007504(n+1)]²`
-/

namespace A143928.P3925874269094407825
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (f1 (n + 1) - f1 n) ^ 2

end

end A143928.P3925874269094407825

namespace A143928

/-- `2*Δ[A007504(n+1)]²` -/
def P3925874269094407825.Spec : Prop :=
  ∀ n, P3925874269094407825.a n = A143928 (n + 1)

end A143928

/-! ## A143928.P5528291499554382993

`2*Δ[A064365(n+1)]²`
-/

namespace A143928.P5528291499554382993
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064365 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (f1 (n + 1) - f1 n) ^ 2

end

end A143928.P5528291499554382993

namespace A143928

/-- `2*Δ[A064365(n+1)]²` -/
def P5528291499554382993.Spec : Prop :=
  ∀ n, P5528291499554382993.a n = A143928 (n + 1)

end A143928

/-! ## A143928.P13122117790797867504

`A069484(n+1)+A069482(n+1)`
-/

namespace A143928.P13122117790797867504
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069484 (n + 1) + A069482 (n + 1)

end

end A143928.P13122117790797867504

namespace A143928

/-- `A069484(n+1)+A069482(n+1)` -/
def P13122117790797867504.Spec : Prop :=
  ∀ n, P13122117790797867504.a n = A143928 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13122117790797867504.correct : P13122117790797867504.Spec := by
  intro n
  simp only [A143928, Nat.add_sub_cancel, A143928.P13122117790797867504.a, A143928.P14190391261956861434.a, A069482, A069482.P16588716990720648360.a, A069484, A069484.P10584348183158188878.a, A079704, A079704.P2518524558801344655.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A143928

/-! ## A143928.P4002589393391017303

`A349660(n+1)+A261465(n+1)`
-/

namespace A143928.P4002589393391017303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349660 (n + 1) + A261465 (n + 1)

end

end A143928.P4002589393391017303

namespace A143928

/-- `A349660(n+1)+A261465(n+1)` -/
def P4002589393391017303.Spec : Prop :=
  ∀ n, P4002589393391017303.a n = A143928 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4002589393391017303.correct : P4002589393391017303.Spec := by
  intro n
  simp only [A143928, Nat.add_sub_cancel, A143928.P4002589393391017303.a, A143928.P14190391261956861434.a, A079704, A079704.P2518524558801344655.a, A261465, A261465.P2897782437693447033.a, A349660, A349660.P9981326327431548497.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001248, A001248.P16278241061688229202.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A143928

/-! ## A143928.P6159003803386092056

`A179262(n+2)+1`
-/

namespace A143928.P6159003803386092056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179262 (n + 2) + 1

end

end A143928.P6159003803386092056

namespace A143928

/-- `A179262(n+2)+1` -/
def P6159003803386092056.Spec : Prop :=
  ∀ n, P6159003803386092056.a n = A143928 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6159003803386092056.correct : P6159003803386092056.Spec := by
  intro n
  simp only [A143928, Nat.add_sub_cancel, A143928.P6159003803386092056.a, A143928.P14190391261956861434.a, A079704, A079704.P2518524558801344655.a, A179262, A179262.P11823652442846910111.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A143928

/-! ## A143928.P18337413142430832559

`A153480(n+1)+4`
-/

namespace A143928.P18337413142430832559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153480 (n + 1) + 4

end

end A143928.P18337413142430832559

namespace A143928

/-- `A153480(n+1)+4` -/
def P18337413142430832559.Spec : Prop :=
  ∀ n, P18337413142430832559.a n = A143928 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P18337413142430832559.correct : P18337413142430832559.Spec := by
  intro n
  simp only [A143928, Nat.add_sub_cancel, A143928.P18337413142430832559.a, A143928.P14190391261956861434.a, A079704, A079704.P2518524558801344655.a, A153480, A153480.P7601742437354690742.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A143928

/-! ## A143928.P16352567381328613433

`A069262(n+2)/2`
-/

namespace A143928.P16352567381328613433
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A069262 (n + 2) : ℚ) / 2

end

end A143928.P16352567381328613433

namespace A143928

/-- `A069262(n+2)/2` -/
def P16352567381328613433.Spec : Prop :=
  ∀ n, P16352567381328613433.a n = (A143928 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P16352567381328613433.correct : P16352567381328613433.Spec := by
  intro n
  simp only [A143928, Nat.add_sub_cancel, A143928.P16352567381328613433.a, A143928.P14190391261956861434.a, A069262, A069262.P1637468412186767431.a, A079704, A079704.P2518524558801344655.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A143928

/-! ## A143928.P2439784557008241895

`2*A000040(n+2)²`
-/

namespace A143928.P2439784557008241895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000040 (n + 2) ^ 2

end

end A143928.P2439784557008241895

namespace A143928

/-- `2*A000040(n+2)²` -/
def P2439784557008241895.Spec : Prop :=
  ∀ n, P2439784557008241895.a n = A143928 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2439784557008241895.correct : P2439784557008241895.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A143928] [A143928.P2439784557008241895.a, A143928.P14190391261956861434.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A079704, A079704.P2518524558801344655.a]

end A143928

/-! ## A143928.P14540682043281927173

`Δ[2*A024450(n+1)]`
-/

namespace A143928.P14540682043281927173
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A024450 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A143928.P14540682043281927173

namespace A143928

/-- `Δ[2*A024450(n+1)]` -/
def P14540682043281927173.Spec : Prop :=
  ∀ n, P14540682043281927173.a n = A143928 (n + 1)

end A143928

/-! ## A143928.P13555692267503688371

`2*Δ[A008348(n+1)]²`
-/

namespace A143928.P13555692267503688371
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008348 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (f1 (n + 1) - f1 n) ^ 2

end

end A143928.P13555692267503688371

namespace A143928

/-- `2*Δ[A008348(n+1)]²` -/
def P13555692267503688371.Spec : Prop :=
  ∀ n, P13555692267503688371.a n = A143928 (n + 1)

end A143928

/-! ## A143928.P15224067048637685458

`2*Δ[A077039(n+1)]²`
-/

namespace A143928.P15224067048637685458
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077039 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (f1 (n + 1) - f1 n) ^ 2

end

end A143928.P15224067048637685458

namespace A143928

/-- `2*Δ[A077039(n+1)]²` -/
def P15224067048637685458.Spec : Prop :=
  ∀ n, P15224067048637685458.a n = A143928 (n + 1)

end A143928

/-! ## A143928.P14675171883612349951

`A117961(n+2)+A000040(n+2)`
-/

namespace A143928.P14675171883612349951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117961 (n + 2) + A000040 (n + 2)

end

end A143928.P14675171883612349951

namespace A143928

/-- `A117961(n+2)+A000040(n+2)` -/
def P14675171883612349951.Spec : Prop :=
  ∀ n, P14675171883612349951.a n = A143928 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14675171883612349951.correct : P14675171883612349951.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A143928] [A143928.P14675171883612349951.a, A143928.P14190391261956861434.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A079704, A079704.P2518524558801344655.a, A117961, A117961.P13445040666802526157.a, A000384, A000384.P5392390561999168282.a]

end A143928

/-!
# A143929: Eigentriangle by rows, termwise products of the natural numbers decrescendo and the bisected Fibonacci series.

The programs for A143929, the canonical program `A143929.P7046873069131905697` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A143929 has offset 1).

The definition of A143929 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A143929.P7046873069131905697

`(A025581(n)+1)*A088305(col(n))`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A143929

/-- `(A025581(n)+1)*A088305(col(n))` -/
def P7046873069131905697.Spec : Prop :=
  ∀ n, P7046873069131905697.a n = A143929 (n + 1)

theorem P7046873069131905697.correct : P7046873069131905697.Spec := by
  intro n
  simp only [A143929, Nat.add_sub_cancel]

end A143929

/-! ## A143929.P6017041446496909814

`A004736(1+n)*A088305(A002262(n))`
-/

namespace A143929.P6017041446496909814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004736 (1 + n) * A088305 (A002262 n).toNat

end

end A143929.P6017041446496909814

namespace A143929

/-- `A004736(1+n)*A088305(A002262(n))` -/
def P6017041446496909814.Spec : Prop :=
  ∀ n, P6017041446496909814.a n = A143929 (n + 1)

end A143929

/-! ## A143929.P8496127371520143470

`(A025581(n)+1)*A088305(A002262(n))`
-/

namespace A143929.P8496127371520143470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A025581 n + 1) * A088305 (A002262 n).toNat

end

end A143929.P8496127371520143470

namespace A143929

/-- `(A025581(n)+1)*A088305(A002262(n))` -/
def P8496127371520143470.Spec : Prop :=
  ∀ n, P8496127371520143470.a n = A143929 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8496127371520143470.correct : P8496127371520143470.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A143929] [A143929.P8496127371520143470.a, A143929.P7046873069131905697.a] [A002262, A002262.P17823619022233514403.a, A025581, A025581.P16112744757063613497.a, A088305, A088305.P15158109030213123408.a]

end A143929

/-! ## A143929.P6528219808399506651

`A004736(1+n)*A193924(A112367(n))`
-/

namespace A143929.P6528219808399506651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004736 (1 + n) * A193924 (A112367 n).toNat

end

end A143929.P6528219808399506651

namespace A143929

/-- `A004736(1+n)*A193924(A112367(n))` -/
def P6528219808399506651.Spec : Prop :=
  ∀ n, P6528219808399506651.a n = A143929 (n + 1)

end A143929

/-! ## A143929.P4132063105380877736

`sqrt(A055461(n+1))*A088305(A002262(n))`
-/

namespace A143929.P4132063105380877736
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A055461 (n + 1) : ℝ) * (A088305 (A002262 n).toNat : ℝ)

end

end A143929.P4132063105380877736

namespace A143929

/-- `sqrt(A055461(n+1))*A088305(A002262(n))` -/
def P4132063105380877736.Spec : Prop :=
  ∀ n, P4132063105380877736.a n = (A143929 (n + 1) : ℝ)

end A143929

/-! ## A143929.P9386289019702745977

`A173284(col(n)²)+T(n-1,k)` with `a(0)=1, a(1)=2`
-/

namespace A143929.P9386289019702745977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  A173284 (SequenceMachineLib.triCol n ^ 2) + SequenceMachineLib.triUp a n

end

end A143929.P9386289019702745977

namespace A143929

/-- `A173284(col(n)²)+T(n-1,k)` -/
def P9386289019702745977.Spec : Prop :=
  ∀ n, P9386289019702745977.a n = A143929 (n + 1)

end A143929

/-! ## A143929.P12523280161720110692

`A000005(A130321(n))*A193924(A112367(n))`
-/

namespace A143929.P12523280161720110692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A130321 n).toNat * A193924 (A112367 n).toNat

end

end A143929.P12523280161720110692

namespace A143929

/-- `A000005(A130321(n))*A193924(A112367(n))` -/
def P12523280161720110692.Spec : Prop :=
  ∀ n, P12523280161720110692.a n = A143929 (n + 1)

end A143929

/-! ## A143929.P9196928501521615234

`A000005(A140303(n))*A193924(A112367(n))`
-/

namespace A143929.P9196928501521615234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A140303 n).toNat * A193924 (A112367 n).toNat

end

end A143929.P9196928501521615234

namespace A143929

/-- `A000005(A140303(n))*A193924(A112367(n))` -/
def P9196928501521615234.Spec : Prop :=
  ∀ n, P9196928501521615234.a n = A143929 (n + 1)

end A143929

/-!
# A143931: a(n) is the smallest positive integer x such that x^2 - n! is prime.

The programs for A143931, there is no canonical definition to state claims against.
-/

/-! ## A143931.P13013165442414834743

`sqrt(A143932(n+1)+(n+1)!)`
-/

namespace A143931.P13013165442414834743
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A143932 (n + 1) + (Nat.factorial (n + 1) : ℤ) : ℝ)

end

end A143931.P13013165442414834743

/-! ## A143931.P6545216393830049683

`sqrt(A143932(n+1)+record[A094587(n)])`
-/

namespace A143931.P6545216393830049683
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094587 n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A143932 (n + 1) + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℝ)

end

end A143931.P6545216393830049683

/-! ## A143931.P15135703038963414590

`sqrt(A143932(n+1)+record[A098361(n)])`
-/

namespace A143931.P15135703038963414590
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098361 n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A143932 (n + 1) + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℝ)

end

end A143931.P15135703038963414590

/-! ## A143931.P11856186788223737905

`sqrt(A143932(n+1)+record[A152656(n)])`
-/

namespace A143931.P11856186788223737905
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152656 n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A143932 (n + 1) + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℝ)

end

end A143931.P11856186788223737905

/-! ## A143931.P12215362921048081041

`sqrt(A143932(n+1)+A000142(n+1))`
-/

namespace A143931.P12215362921048081041
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A143932 (n + 1) + A000142 (n + 1) : ℝ)

end

end A143931.P12215362921048081041

/-!
# A143932: a(n) = smallest positive prime number of the form x^2 - n! (where x is a positive integer).

The programs for A143932, there is no canonical definition to state claims against.
-/

/-! ## A143932.P8829922477858562202

`A143931(n+1)²-(n+1)!`
-/

namespace A143932.P8829922477858562202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143931 (n + 1) ^ 2 - (Nat.factorial (n + 1) : ℤ)

end

end A143932.P8829922477858562202

/-! ## A143932.P8454342506299354989

`A143931(n+1)²-record[A094587(n)]`
-/

namespace A143932.P8454342506299354989
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094587 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143931 (n + 1) ^ 2 - f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A143932.P8454342506299354989

/-! ## A143932.P11897260538087362284

`A143931(n+1)²-record[A098361(n)]`
-/

namespace A143932.P11897260538087362284
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098361 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143931 (n + 1) ^ 2 - f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A143932.P11897260538087362284

/-! ## A143932.P3294563791590200174

`A143931(n+1)²-record[A152656(n)]`
-/

namespace A143932.P3294563791590200174
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152656 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143931 (n + 1) ^ 2 - f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A143932.P3294563791590200174

/-! ## A143932.P17455597174747526249

`A143931(n+1)²-A000142(n+1)`
-/

namespace A143932.P17455597174747526249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143931 (n + 1) ^ 2 - A000142 (n + 1)

end

end A143932.P17455597174747526249

/-!
# A143933: a(n) is the smallest prime x such that x^2-n! is also prime.

The programs for A143933, there is no canonical definition to state claims against.
-/

/-! ## A143933.P4319219029544840454

`A000015(A143931(n+1))`
-/

namespace A143933.P4319219029544840454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000015 (A143931 (n + 1)).toNat

end

end A143933.P4319219029544840454

/-! ## A143933.P14526315371845543035

`A007918(A143931(n+1)-C(2, n+2))`
-/

namespace A143933.P14526315371845543035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007918 (A143931 (n + 1) - (Nat.choose 2 (n + 2) : ℤ)).toNat

end

end A143933.P14526315371845543035

/-!
# A143935: Number of primes between n^K and (n+1)^K, inclusive, where K=log(127)/log(16).

The programs for A143935, there is no canonical definition to state claims against.
-/

/-! ## A143935.P2060446404546655256

`A028310(Δ[A061395(A144256(n+1))])`
-/

namespace A143935.P2060446404546655256
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (A144256 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (f1 (n + 1) - f1 n).toNat

end

end A143935.P2060446404546655256

/-! ## A143935.P2914270272905112699

`A028310(Δ[A003963(A144256(n+1))])`
-/

namespace A143935.P2914270272905112699
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (A144256 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (f1 (n + 1) - f1 n).toNat

end

end A143935.P2914270272905112699

/-! ## A143935.P15431736384392771038

`char[A053846(n+2)]+Δ[A252464(A144256(n+1))]`
-/

namespace A143935.P15431736384392771038
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053846 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252464 (A144256 (n + 1)).toNat

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) + (f2 (n + 1) - f2 n)

end

end A143935.P15431736384392771038

/-!
# A143938: The Wiener index of a benzenoid consisting of a linear chain of n hexagons.

The programs for A143938, the canonical program `A143938.P16861479997347925285` is in `Seq.B000.C025`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A143938 has offset 1).

The definition of A143938 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A143938.P14334949335198028586

`1/3*(16*(n+1)^3+36*(n+1)²+26*(n+1)+3)`
-/

namespace A143938.P14334949335198028586
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 3 * (16 * (n + 1) ^ 3 + 36 * (n + 1) ^ 2 + 26 * (n + 1) + 3 : ℚ)

end

end A143938.P14334949335198028586

namespace A143938

/-- `1/3*(16*(n+1)^3+36*(n+1)²+26*(n+1)+3)` -/
def P14334949335198028586.Spec : Prop :=
  ∀ n, P14334949335198028586.a n = (A143938 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P14334949335198028586.correct : P14334949335198028586.Spec := by
  intro n
  simp only [A143938, Nat.add_sub_cancel, A143938.P14334949335198028586.a, A143938.P16861479997347925285.f1, A143938.P16861479997347925285.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A143938

/-! ## A143938.P4806321124804455213

`C(4*(n+2), 3)/2-1`
-/

namespace A143938.P4806321124804455213
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (4 * (n + 2)) 3 : ℚ) / 2 - 1

end

end A143938.P4806321124804455213

namespace A143938

/-- `C(4*(n+2), 3)/2-1` -/
def P4806321124804455213.Spec : Prop :=
  ∀ n, P4806321124804455213.a n = (A143938 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P4806321124804455213.correct : P4806321124804455213.Spec := by
  intro n
  simp only [A143938, Nat.add_sub_cancel, A143938.P4806321124804455213.a, A143938.P16861479997347925285.f1, A143938.P16861479997347925285.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A143938

/-! ## A143938.P16861479997347925285

`Δ[2*C(2*(n+2), 4)]-1`

The canonical program, it is in `Seq.B000.C025`.
-/

namespace A143938

/-- `Δ[2*C(2*(n+2), 4)]-1` -/
def P16861479997347925285.Spec : Prop :=
  ∀ n, P16861479997347925285.a n = A143938 (n + 1)

theorem P16861479997347925285.correct : P16861479997347925285.Spec := by
  intro n
  simp only [A143938, Nat.add_sub_cancel]

end A143938

/-! ## A143938.P17733754481637489907

`∑[(2+record[xor(3, n)])²+1]+1`
-/

namespace A143938.P17733754481637489907
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 3 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 + f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)) ^ 2 + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A143938.P17733754481637489907

namespace A143938

/-- `∑[(2+record[xor(3, n)])²+1]+1` -/
def P17733754481637489907.Spec : Prop :=
  ∀ n, (P17733754481637489907.a n : ℤ) = A143938 (n + 1)

end A143938

/-! ## A143938.P12260123280760454036

`∑[Δ[lcm(n+1, 2*n+1)]²]+n+2`
-/

namespace A143938.P12260123280760454036
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm (n + 1) (2 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((f2 (n + 1) : ℤ) - (f2 n : ℤ)) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n + 2 : ℤ)

end

end A143938.P12260123280760454036

namespace A143938

/-- `∑[Δ[lcm(n+1, 2*n+1)]²]+n+2` -/
def P12260123280760454036.Spec : Prop :=
  ∀ n, P12260123280760454036.a n = A143938 (n + 1)

end A143938

/-! ## A143938.P4173720603025641749

`∑[A085027(n)+5]+1`
-/

namespace A143938.P4173720603025641749
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085027 n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A143938.P4173720603025641749

namespace A143938

/-- `∑[A085027(n)+5]+1` -/
def P4173720603025641749.Spec : Prop :=
  ∀ n, P4173720603025641749.a n = A143938 (n + 1)

end A143938

/-! ## A143938.P12477529542840792070

`2*Δ[A053134(n)]-1`
-/

namespace A143938.P12477529542840792070
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053134 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (f1 (n + 1) - f1 n) - 1

end

end A143938.P12477529542840792070

namespace A143938

/-- `2*Δ[A053134(n)]-1` -/
def P12477529542840792070.Spec : Prop :=
  ∀ n, P12477529542840792070.a n = A143938 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12477529542840792070.correct : P12477529542840792070.Spec := by
  intro n
  simp only [A143938, Nat.add_sub_cancel, A143938.P12477529542840792070.f1, A143938.P12477529542840792070.a, A143938.P16861479997347925285.f1, A143938.P16861479997347925285.a, A053134, A053134.P2509470964205377793.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A143938

/-! ## A143938.P11825943156259593535

`2*A100157(n+2)-1`
-/

namespace A143938.P11825943156259593535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A100157 (n + 2) - 1

end

end A143938.P11825943156259593535

namespace A143938

/-- `2*A100157(n+2)-1` -/
def P11825943156259593535.Spec : Prop :=
  ∀ n, P11825943156259593535.a n = A143938 (n + 1)

end A143938

/-! ## A143938.P6979288771514125339

`A024381(n+2)+n+1`
-/

namespace A143938.P6979288771514125339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024381 (n + 2) + (n + 1 : ℤ)

end

end A143938.P6979288771514125339

namespace A143938

/-- `A024381(n+2)+n+1` -/
def P6979288771514125339.Spec : Prop :=
  ∀ n, P6979288771514125339.a n = A143938 (n + 1)

end A143938

/-! ## A143938.P3993672487178911599

`A193393(n+1)+A193397(n+2)-A193399(n+2)`
-/

namespace A143938.P3993672487178911599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193393 (n + 1) + (A193397 (n + 2) - A193399 (n + 2))

end

end A143938.P3993672487178911599

namespace A143938

/-- `A193393(n+1)+A193397(n+2)-A193399(n+2)` -/
def P3993672487178911599.Spec : Prop :=
  ∀ n, P3993672487178911599.a n = A143938 (n + 1)

end A143938

/-! ## A143938.P13635478307810732235

`Δ[(n+2)*(A000447(n+1)-1)]`
-/

namespace A143938.P13635478307810732235
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) * (A000447 (n + 1) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A143938.P13635478307810732235

namespace A143938

/-- `Δ[(n+2)*(A000447(n+1)-1)]` -/
def P13635478307810732235.Spec : Prop :=
  ∀ n, P13635478307810732235.a n = A143938 (n + 1)

end A143938

/-! ## A143938.P12871878961793821521

`A180574(2*n+3)+A000292(2*n)`
-/

namespace A143938.P12871878961793821521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180574 (2 * n + 3) + A000292 (2 * n)

end

end A143938.P12871878961793821521

namespace A143938

/-- `A180574(2*n+3)+A000292(2*n)` -/
def P12871878961793821521.Spec : Prop :=
  ∀ n, P12871878961793821521.a n = A143938 (n + 1)

end A143938

/-! ## A143938.P15179961486637175161

`A349416(2*n+3)+A000096(2*n+1)`
-/

namespace A143938.P15179961486637175161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349416 (2 * n + 3) + A000096 (2 * n + 1)

end

end A143938.P15179961486637175161

namespace A143938

/-- `A349416(2*n+3)+A000096(2*n+1)` -/
def P15179961486637175161.Spec : Prop :=
  ∀ n, P15179961486637175161.a n = A143938 (n + 1)

end A143938

/-! ## A143938.P12805416522943262270

`A112524(2*n+3)`
-/

namespace A143938.P12805416522943262270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112524 (2 * n + 3)

end

end A143938.P12805416522943262270

namespace A143938

/-- `A112524(2*n+3)` -/
def P12805416522943262270.Spec : Prop :=
  ∀ n, P12805416522943262270.a n = A143938 (n + 1)

end A143938

/-! ## A143938.P5012063406550426557

`A006331(2*n+3)-1`
-/

namespace A143938.P5012063406550426557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006331 (2 * n + 3) - 1

end

end A143938.P5012063406550426557

namespace A143938

/-- `A006331(2*n+3)-1` -/
def P5012063406550426557.Spec : Prop :=
  ∀ n, P5012063406550426557.a n = A143938 (n + 1)

end A143938

/-! ## A143938.P2404998923519063744

`A188475(2*n+3)-2`
-/

namespace A143938.P2404998923519063744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188475 (2 * n + 3) - 2

end

end A143938.P2404998923519063744

namespace A143938

/-- `A188475(2*n+3)-2` -/
def P2404998923519063744.Spec : Prop :=
  ∀ n, P2404998923519063744.a n = A143938 (n + 1)

end A143938

/-! ## A143938.P9451485803133123385

`n+1-A270695(2*n+3)`
-/

namespace A143938.P9451485803133123385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A270695 (2 * n + 3)

end

end A143938.P9451485803133123385

namespace A143938

/-- `n+1-A270695(2*n+3)` -/
def P9451485803133123385.Spec : Prop :=
  ∀ n, P9451485803133123385.a n = A143938 (n + 1)

end A143938

/-! ## A143938.P4211790829052199210

`Δ[(n+2)*record[A216414(n+3)]]`
-/

namespace A143938.P4211790829052199210
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216414 (n + 3)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) * f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A143938.P4211790829052199210

namespace A143938

/-- `Δ[(n+2)*record[A216414(n+3)]]` -/
def P4211790829052199210.Spec : Prop :=
  ∀ n, P4211790829052199210.a n = A143938 (n + 1)

end A143938

/-! ## A143938.P613588661376072962

`abs(1-2*A000330(2*n+3))`
-/

namespace A143938.P613588661376072962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - 2 * A000330 (2 * n + 3)|

end

end A143938.P613588661376072962

namespace A143938

/-- `abs(1-2*A000330(2*n+3))` -/
def P613588661376072962.Spec : Prop :=
  ∀ n, P613588661376072962.a n = A143938 (n + 1)

end A143938

/-! ## A143938.P14800593600195188032

`or(1, ∑[A034106(A016813(n))])`
-/

namespace A143938.P14800593600195188032
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034106 (A016813 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A143938.P14800593600195188032

namespace A143938

/-- `or(1, ∑[A034106(A016813(n))])` -/
def P14800593600195188032.Spec : Prop :=
  ∀ n, P14800593600195188032.a n = A143938 (n + 1)

end A143938

/-!
# A143939: Triangle read by rows: T(n,k) is the number of unordered pairs of vertices at distance k in the cycle C_n (1 <= k <= floor(n/2)).

The programs for A143939, there is no canonical definition to state claims against.
-/

/-! ## A143939.P18019902912371176263

`ceil((2-char[n²-1])*sqrt(n+1))`
-/

namespace A143939.P18019902912371176263
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(2 - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) : ℝ) * Real.sqrt (n + 1 : ℝ)⌉

end

end A143939.P18019902912371176263

/-! ## A143939.P2230677149487531894

`ceil(2*sqrt(n+1))/Δ[A028392(n)]`
-/

namespace A143939.P2230677149487531894
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028392 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (⌈2 * Real.sqrt (n + 1 : ℝ)⌉ : ℚ) / (f1 (n + 1) - f1 n : ℚ)

end

end A143939.P2230677149487531894

/-! ## A143939.P10802134491994874312

`ceil(2/acot(sqrt(n)))-A037213(n+1)`
-/

namespace A143939.P10802134491994874312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈2 / SequenceMachineLib.acot (Real.sqrt (n : ℝ))⌉ - A037213 (n + 1)

end

end A143939.P10802134491994874312

/-! ## A143939.P17396854445781487469

`ceil(record[sqrt(xor(3, n))])/A000122(n+1)!`
-/

namespace A143939.P17396854445781487469
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (Nat.xor 3 n : ℝ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (⌈f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)⌉ : ℚ) / (Nat.factorial (A000122 (n + 1)).toNat : ℚ)

end

end A143939.P17396854445781487469

/-! ## A143939.P17912244475485238172

`ceil(2*sqrt(n+1))/A000034(∏{e}[n+1, #+1])`
-/

namespace A143939.P17912244475485238172
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (⌈2 * Real.sqrt (n + 1 : ℝ)⌉ : ℚ) / (A000034 (∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1)) : ℚ)

end

end A143939.P17912244475485238172

/-! ## A143939.P7482942171623487756

`A379604(n+1)+A320471(n+1)`
-/

namespace A143939.P7482942171623487756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379604 (n + 1) + A320471 (n + 1)

end

end A143939.P7482942171623487756

/-! ## A143939.P14874627277987199617

`A000267(n)+1-A037213(n+1)`
-/

namespace A143939.P14874627277987199617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000267 n + (1 - A037213 (n + 1))

end

end A143939.P14874627277987199617

/-! ## A143939.P16008069172535761877

`A027434(n+1)-A037213(n+1)`
-/

namespace A143939.P16008069172535761877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027434 (n + 1) - A037213 (n + 1)

end

end A143939.P16008069172535761877

/-! ## A143939.P1503243343352217433

`A027434(n+1)/Δ[A078358(n+1)]`
-/

namespace A143939.P1503243343352217433
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078358 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A027434 (n + 1) : ℚ) / (f1 (n + 1) - f1 n : ℚ)

end

end A143939.P1503243343352217433

/-! ## A143939.P14634605447632822013

`A135034(n+1)+A135034(A173517(n+1))`
-/

namespace A143939.P14634605447632822013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135034 (n + 1) + A135034 (A173517 (n + 1)).toNat

end

end A143939.P14634605447632822013

/-!
# A143940: Triangle read by rows: T(n,k) is the number of unordered pairs of vertices at distance k in a linear chain of n triangles (i.e., joined like VVV..VV; here V is a triangle!), 1 <= k <= n.

The programs for A143940, there is no canonical definition to state claims against.
-/

/-! ## A143940.P6146411955443893704

`4-char[∑[n]]+T(n-1,k)` with `a(0)=3`
-/

namespace A143940.P6146411955443893704
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  4 - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) + SequenceMachineLib.triUp a n

end

end A143940.P6146411955443893704

/-! ## A143940.P14273811638090053034

`4-(char[∑[n]]-T(n-1,k))` with `a(0)=3`
-/

namespace A143940.P14273811638090053034
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  4 - (((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) - SequenceMachineLib.triUp a n)

end

end A143940.P14273811638090053034

/-! ## A143940.P5512230358896579507

`A143370(1+n)+2`
-/

namespace A143940.P5512230358896579507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143370 (1 + n) + 2

end

end A143940.P5512230358896579507

/-! ## A143940.P898663953556443726

`T(n-1,k)+A057427(T(n-1,k-1))+3` with `a(0)=3`
-/

namespace A143940.P898663953556443726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  SequenceMachineLib.triUp a n + A057427 (SequenceMachineLib.triUpLeft a n).toNat + 3

end

end A143940.P898663953556443726

/-! ## A143940.P2086485252141577994

`T(n-1,k)-A000007(T(n-1,k-1))+4` with `a(0)=3`
-/

namespace A143940.P2086485252141577994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  SequenceMachineLib.triUp a n - A000007 (SequenceMachineLib.triUpLeft a n).toNat + 4

end

end A143940.P2086485252141577994

/-! ## A143940.P4384292079875888110

`T(n-1,k)+4-A010054(n)` with `a(0)=3, a(1)=6`
-/

namespace A143940.P4384292079875888110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 6] fun n a =>
  SequenceMachineLib.triUp a n + 4 - A010054 n

end

end A143940.P4384292079875888110

/-! ## A143940.P16273322871591122053

`(4-char[∑[n]])*A004736(n+1)`
-/

namespace A143940.P16273322871591122053
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)) * A004736 (n + 1)

end

end A143940.P16273322871591122053

/-! ## A143940.P5510482132236441118

`(A025581(n)+1)*(4-char[∑[n]])`
-/

namespace A143940.P5510482132236441118
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A025581 n + 1) * (4 - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ))

end

end A143940.P5510482132236441118

/-! ## A143940.P7503219176433552394

`(4-char[∑[n]])*sqrt(A055461(n+1))`
-/

namespace A143940.P7503219176433552394
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (4 - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) : ℝ) * Real.sqrt (A055461 (n + 1) : ℝ)

end

end A143940.P7503219176433552394

/-! ## A143940.P15231999322567304945

`(1-∑[A167407(n)])*(4-char[∑[n]])`
-/

namespace A143940.P15231999322567304945
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167407 n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - ∑ j ∈ Finset.range (n + 1), f1 j) * (4 - ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ))

end

end A143940.P15231999322567304945

/-!
# A143941: The Wiener index of a chain of n triangles (i.e., joined like VVV..VV; here V is a triangle!).

The programs for A143941, the canonical program `A143941.P16333314730129858088` is in `Seq.B000.C025`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A143941 has offset 1).

The definition of A143941 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A143941.P17134045192237889563

`(n+1)*(1+6*(n+1)+2*(n+1)²)/3`
-/

namespace A143941.P17134045192237889563
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1) * (1 + 6 * (n + 1) + 2 * (n + 1) ^ 2) : ℚ) / 3

end

end A143941.P17134045192237889563

namespace A143941

/-- `(n+1)*(1+6*(n+1)+2*(n+1)²)/3` -/
def P17134045192237889563.Spec : Prop :=
  ∀ n, P17134045192237889563.a n = (A143941 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P17134045192237889563.correct : P17134045192237889563.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A143941, Nat.add_sub_cancel, A143941.P17134045192237889563.a, A143941.P16333314730129858088.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A143941, Nat.add_sub_cancel, A143941.P17134045192237889563.a, A143941.P16333314730129858088.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A143941

/-! ## A143941.P16333314730129858088

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=3, a(1)=14, a(2)=37, a(3)=76`

The canonical program, it is in `Seq.B000.C025`.
-/

namespace A143941

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P16333314730129858088.Spec : Prop :=
  ∀ n, P16333314730129858088.a n = A143941 (n + 1)

theorem P16333314730129858088.correct : P16333314730129858088.Spec := by
  intro n
  simp only [A143941, Nat.add_sub_cancel]

end A143941

/-! ## A143941.P16917230870107079468

`∑{#}[n, (#+1)*A143940(C(n+1, 2)+#+1)]`
-/

namespace A143941.P16917230870107079468
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (k + 1 : ℤ) * A143940 (Nat.choose (n + 1) 2 + (k + 1))

end

end A143941.P16917230870107079468

namespace A143941

/-- `∑{#}[n, (#+1)*A143940(C(n+1, 2)+#+1)]` -/
def P16917230870107079468.Spec : Prop :=
  ∀ n, P16917230870107079468.a n = A143941 (n + 1)

end A143941

/-! ## A143941.P13960404301148332255

`∑[∑[record[xor(3, n)]]+n]`
-/

namespace A143941.P13960404301148332255
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 3 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143941.P13960404301148332255

namespace A143941

/-- `∑[∑[record[xor(3, n)]]+n]` -/
def P13960404301148332255.Spec : Prop :=
  ∀ n, (P13960404301148332255.a n : ℤ) = A143941 (n + 1)

end A143941

/-! ## A143941.P17607921693077210434

`∑[∑[or(4*n, 3)]+n]`
-/

namespace A143941.P17607921693077210434
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor (4 * n) 3

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143941.P17607921693077210434

namespace A143941

/-- `∑[∑[or(4*n, 3)]+n]` -/
def P17607921693077210434.Spec : Prop :=
  ∀ n, (P17607921693077210434.a n : ℤ) = A143941 (n + 1)

end A143941

/-! ## A143941.P1925474051368824185

`∑[4*C(n+2, 2)-1]`
-/

namespace A143941.P1925474051368824185
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 * Nat.choose (n + 2) 2 : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143941.P1925474051368824185

namespace A143941

/-- `∑[4*C(n+2, 2)-1]` -/
def P1925474051368824185.Spec : Prop :=
  ∀ n, P1925474051368824185.a n = A143941 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P1925474051368824185.correct : P1925474051368824185.Spec := by
  sequence_tactic Tactics.keepers_merged [A143941] [A143941.P1925474051368824185.f1, A143941.P1925474051368824185.a, A143941.P16333314730129858088.a] []

end A143941

/-! ## A143941.P3300209383060077609

`∑[∑[a(n-1)+4]]` with `a(0)=3, a(1)=8`
-/

namespace A143941.P3300209383060077609
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [3, 8] fun n f2 =>
  f2 (n - 1) + 4

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143941.P3300209383060077609

namespace A143941

/-- `∑[∑[a(n-1)+4]]` -/
def P3300209383060077609.Spec : Prop :=
  ∀ n, (P3300209383060077609.a n : ℤ) = A143941 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P3300209383060077609.correct : P3300209383060077609.Spec := by
  sequence_tactic Tactics.keepers_merged [A143941] [A143941.P3300209383060077609.f2, A143941.P3300209383060077609.f1, A143941.P3300209383060077609.a, A143941.P16333314730129858088.a] []

end A143941

/-! ## A143941.P8679839806347344903

`∑[∑[ogf((3+2x-x^2)/(1-2x+x^2))]]`
-/

namespace A143941.P8679839806347344903
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 2, -1] [1, -2, 1] n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143941.P8679839806347344903

namespace A143941

/-- `∑[∑[ogf((3+2x-x^2)/(1-2x+x^2))]]` -/
def P8679839806347344903.Spec : Prop :=
  ∀ n, P8679839806347344903.a n = A143941 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P8679839806347344903.correct : P8679839806347344903.Spec := by
  sequence_tactic Tactics.keepers_merged [A143941] [A143941.P8679839806347344903.f2, A143941.P8679839806347344903.f1, A143941.P8679839806347344903.a, A143941.P16333314730129858088.a] []

end A143941

/-! ## A143941.P12552169551349383873

`ogf((3+2x-x^2)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A143941.P12552169551349383873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 2, -1] [1, -4, 6, -4, 1] n

end

end A143941.P12552169551349383873

namespace A143941

/-- `ogf((3+2x-x^2)/(1-4x+6x^2-4x^3+x^4))` -/
def P12552169551349383873.Spec : Prop :=
  ∀ n, P12552169551349383873.a n = A143941 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P12552169551349383873.correct : P12552169551349383873.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A143941, Nat.add_sub_cancel, A143941.P12552169551349383873.a, A143941.P16333314730129858088.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A143941

/-! ## A143941.P12291782487638423766

`4*C(n+3, 3)-(n+1)`
-/

namespace A143941.P12291782487638423766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 * Nat.choose (n + 3) 3 : ℤ) - (n + 1 : ℤ)

end

end A143941.P12291782487638423766

namespace A143941

/-- `4*C(n+3, 3)-(n+1)` -/
def P12291782487638423766.Spec : Prop :=
  ∀ n, P12291782487638423766.a n = A143941 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P12291782487638423766.correct : P12291782487638423766.Spec := by
  sequence_tactic Tactics.offset_window_closers [A143941] [A143941.P12291782487638423766.a, A143941.P16333314730129858088.a] []

end A143941

/-! ## A143941.P17704663618206305043

`∑[C(2*n+3, 2)]+∑[n]`
-/

namespace A143941.P17704663618206305043
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 * n + 3) 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + ∑ j ∈ Finset.range (n + 1), f2 j

end

end A143941.P17704663618206305043

namespace A143941

/-- `∑[C(2*n+3, 2)]+∑[n]` -/
def P17704663618206305043.Spec : Prop :=
  ∀ n, (P17704663618206305043.a n : ℤ) = A143941 (n + 1)

end A143941

/-! ## A143941.P10904720251000666725

`∑[n-∑[a(n-1)-4]]` with `a(0)=-3`
-/

namespace A143941.P10904720251000666725
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [-3] fun n f2 =>
  f2 (n - 1) - 4

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143941.P10904720251000666725

namespace A143941

/-- `∑[n-∑[a(n-1)-4]]` -/
def P10904720251000666725.Spec : Prop :=
  ∀ n, P10904720251000666725.a n = A143941 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P10904720251000666725.correct : P10904720251000666725.Spec := by
  sequence_tactic Tactics.keepers_merged [A143941] [A143941.P10904720251000666725.f2, A143941.P10904720251000666725.f1, A143941.P10904720251000666725.a, A143941.P16333314730129858088.a] []

end A143941

/-! ## A143941.P13453102941063328666

`-∑[xor((n+3)*2*n, -3)]`
-/

namespace A143941.P13453102941063328666
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor ((n + 3) * (2 * n) : ℤ) (-3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(∑ j ∈ Finset.range (n + 1), f1 j)

end

end A143941.P13453102941063328666

namespace A143941

/-- `-∑[xor((n+3)*2*n, -3)]` -/
def P13453102941063328666.Spec : Prop :=
  ∀ n, P13453102941063328666.a n = A143941 (n + 1)

end A143941

/-! ## A143941.P11139500099707533367

`(3/n+1)*a(n-1)+2` with `a(0)=3`
-/

namespace A143941.P11139500099707533367
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [3] fun n a =>
  (3 / (n : ℚ) + 1) * a (n - 1) + 2

end

end A143941.P11139500099707533367

namespace A143941

/-- `(3/n+1)*a(n-1)+2` -/
def P11139500099707533367.Spec : Prop :=
  ∀ n, P11139500099707533367.a n = (A143941 (n + 1) : ℚ)

end A143941

/-! ## A143941.P11720648650324833104

`∑[lcm(2, (n+1)²+n)]+n+1`
-/

namespace A143941.P11720648650324833104
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 ((n + 1) ^ 2 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n + 1)

end

end A143941.P11720648650324833104

namespace A143941

/-- `∑[lcm(2, (n+1)²+n)]+n+1` -/
def P11720648650324833104.Spec : Prop :=
  ∀ n, (P11720648650324833104.a n : ℤ) = A143941 (n + 1)

end A143941

/-! ## A143941.P2145120172683287943

`∑[n]+∑[lcm(n+1, 2*n+3)]`
-/

namespace A143941.P2145120172683287943
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm (n + 1) (2 * n + 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + ∑ j ∈ Finset.range (n + 1), f2 j

end

end A143941.P2145120172683287943

namespace A143941

/-- `∑[n]+∑[lcm(n+1, 2*n+3)]` -/
def P2145120172683287943.Spec : Prop :=
  ∀ n, (P2145120172683287943.a n : ℤ) = A143941 (n + 1)

end A143941

/-! ## A143941.P10608069635948144260

`a(n-1)+(n+3)*2*n+3` with `a(0)=3`
-/

namespace A143941.P10608069635948144260
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3] fun n a =>
  a (n - 1) + ((n + 3) * (2 * n) + 3)

end

end A143941.P10608069635948144260

namespace A143941

/-- `a(n-1)+(n+3)*2*n+3` -/
def P10608069635948144260.Spec : Prop :=
  ∀ n, (P10608069635948144260.a n : ℤ) = A143941 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P10608069635948144260.correct : P10608069635948144260.Spec := by
  sequence_tactic Tactics.keepers_merged [A143941] [A143941.P10608069635948144260.a, A143941.P16333314730129858088.a] []

end A143941

/-! ## A143941.P8587049610206759980

`∑[A090288(n)+1]`
-/

namespace A143941.P8587049610206759980
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090288 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143941.P8587049610206759980

namespace A143941

/-- `∑[A090288(n)+1]` -/
def P8587049610206759980.Spec : Prop :=
  ∀ n, P8587049610206759980.a n = A143941 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8587049610206759980.correct : P8587049610206759980.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A143941] [A143941.P8587049610206759980.f1, A143941.P8587049610206759980.a, A143941.P16333314730129858088.a] [A090288, A090288.P18129157653264208824.a]

end A143941

/-! ## A143941.P16758343713275053754

`∑[A142463(n+1)]`
-/

namespace A143941.P16758343713275053754
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142463 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143941.P16758343713275053754

namespace A143941

/-- `∑[A142463(n+1)]` -/
def P16758343713275053754.Spec : Prop :=
  ∀ n, P16758343713275053754.a n = A143941 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16758343713275053754.correct : P16758343713275053754.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A143941] [A143941.P16758343713275053754.f1, A143941.P16758343713275053754.a, A143941.P16333314730129858088.a] [A142463, A142463.P2232194029249576848.a]

end A143941

/-! ## A143941.P12952268826207016425

`∑[A059993(n)+2]`
-/

namespace A143941.P12952268826207016425
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059993 n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143941.P12952268826207016425

namespace A143941

/-- `∑[A059993(n)+2]` -/
def P12952268826207016425.Spec : Prop :=
  ∀ n, P12952268826207016425.a n = A143941 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12952268826207016425.correct : P12952268826207016425.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A143941] [A143941.P12952268826207016425.f1, A143941.P12952268826207016425.a, A143941.P16333314730129858088.a] [A059993, A059993.P2562257220738069371.a]

end A143941

/-!
# A143943: The Wiener index of a chain of n squares joined at vertices (i.e., joined like <><><>...<>; here <> is a square!).

The programs for A143943, the canonical program `A143943.P9901473116511251571` is in `Seq.B000.C025`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A143943 has offset 1).

The definition of A143943 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A143943.P9901473116511251571

`(n+1)*(3*(n+1)*(n+2)+2)`

The canonical program, it is in `Seq.B000.C025`.
-/

namespace A143943

/-- `(n+1)*(3*(n+1)*(n+2)+2)` -/
def P9901473116511251571.Spec : Prop :=
  ∀ n, (P9901473116511251571.a n : ℤ) = A143943 (n + 1)

theorem P9901473116511251571.correct : P9901473116511251571.Spec := by
  intro n
  simp only [A143943, Nat.add_sub_cancel]

end A143943

/-! ## A143943.P7996813706825384973

`∑[2+∑[18+a(n-1)]]` with `a(0)=6`
-/

namespace A143943.P7996813706825384973
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [6] fun n f2 =>
  18 + f2 (n - 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143943.P7996813706825384973

namespace A143943

/-- `∑[2+∑[18+a(n-1)]]` -/
def P7996813706825384973.Spec : Prop :=
  ∀ n, (P7996813706825384973.a n : ℤ) = A143943 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P7996813706825384973.correct : P7996813706825384973.Spec := by
  sequence_tactic Tactics.keepers_merged [A143943] [A143943.P7996813706825384973.f2, A143943.P7996813706825384973.f1, A143943.P7996813706825384973.a, A143943.P9901473116511251571.a] []

end A143943

/-! ## A143943.P540435366011546620

`2*∑[C(3*(n+1), 2)+1]`
-/

namespace A143943.P540435366011546620
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (3 * (n + 1)) 2 + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A143943.P540435366011546620

namespace A143943

/-- `2*∑[C(3*(n+1), 2)+1]` -/
def P540435366011546620.Spec : Prop :=
  ∀ n, (P540435366011546620.a n : ℤ) = A143943 (n + 1)

end A143943

/-! ## A143943.P6327051817023104819

`lcm(n+1, Δ[(n+1)^3])+n+1`
-/

namespace A143943.P6327051817023104819
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (n + 1 : ℤ) ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) + (n + 1)

end

end A143943.P6327051817023104819

namespace A143943

/-- `lcm(n+1, Δ[(n+1)^3])+n+1` -/
def P6327051817023104819.Spec : Prop :=
  ∀ n, (P6327051817023104819.a n : ℤ) = A143943 (n + 1)

end A143943

/-! ## A143943.P10012476807482630138

`∑[A085001(n)+4]`
-/

namespace A143943.P10012476807482630138
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085001 n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143943.P10012476807482630138

namespace A143943

/-- `∑[A085001(n)+4]` -/
def P10012476807482630138.Spec : Prop :=
  ∀ n, P10012476807482630138.a n = A143943 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10012476807482630138.correct : P10012476807482630138.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A143943] [A143943.P10012476807482630138.f1, A143943.P10012476807482630138.a, A143943.P9901473116511251571.a] [A085001, A085001.P12336604872008909945.a]

end A143943

/-! ## A143943.P5078908557641935629

`∑[1+A304163(n+1)]`
-/

namespace A143943.P5078908557641935629
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A304163 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143943.P5078908557641935629

namespace A143943

/-- `∑[1+A304163(n+1)]` -/
def P5078908557641935629.Spec : Prop :=
  ∀ n, P5078908557641935629.a n = A143943 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5078908557641935629.correct : P5078908557641935629.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A143943] [A143943.P5078908557641935629.f1, A143943.P5078908557641935629.a, A143943.P9901473116511251571.a] [A304163, A304163.P8672911586747893723.a]

end A143943

/-! ## A143943.P16927542781237204718

`A383854(n+1)-n^3`
-/

namespace A143943.P16927542781237204718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383854 (n + 1) - (n ^ 3 : ℤ)

end

end A143943.P16927542781237204718

namespace A143943

/-- `A383854(n+1)-n^3` -/
def P16927542781237204718.Spec : Prop :=
  ∀ n, P16927542781237204718.a n = A143943 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16927542781237204718.correct : P16927542781237204718.Spec := by
  intro n
  simp only [A143943, Nat.add_sub_cancel, A143943.P16927542781237204718.a, A143943.P9901473116511251571.a, A383854, A383854.P7702102812663462635.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A143943

/-! ## A143943.P1892104089014688658

`∑[A086640(n+1)+n+1]`
-/

namespace A143943.P1892104089014688658
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086640 (n + 1) + (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143943.P1892104089014688658

namespace A143943

/-- `∑[A086640(n+1)+n+1]` -/
def P1892104089014688658.Spec : Prop :=
  ∀ n, P1892104089014688658.a n = A143943 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1892104089014688658.correct : P1892104089014688658.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A143943] [A143943.P1892104089014688658.f1, A143943.P1892104089014688658.a, A143943.P9901473116511251571.a] [A086640, A086640.P10393733888840388563.a]

end A143943

/-! ## A143943.P12667880398255003951

`A270710(n)+A027602(n)`
-/

namespace A143943.P12667880398255003951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270710 n + A027602 n

end

end A143943.P12667880398255003951

namespace A143943

/-- `A270710(n)+A027602(n)` -/
def P12667880398255003951.Spec : Prop :=
  ∀ n, P12667880398255003951.a n = A143943 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12667880398255003951.correct : P12667880398255003951.Spec := by
  intro n
  simp only [A143943, Nat.add_sub_cancel, A143943.P12667880398255003951.a, A143943.P9901473116511251571.a, A027602, A027602.P2679377937091624113.a, A270710, A270710.P7193795266762276404.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A143943

/-! ## A143943.P2842919572992114695

`A247727(n+1)-A085540(n)`
-/

namespace A143943.P2842919572992114695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247727 (n + 1) - A085540 n

end

end A143943.P2842919572992114695

namespace A143943

/-- `A247727(n+1)-A085540(n)` -/
def P2842919572992114695.Spec : Prop :=
  ∀ n, P2842919572992114695.a n = A143943 (n + 1)

end A143943

/-! ## A143943.P14682543549365379672

`A094952(n+1)+A000096(n+1)`
-/

namespace A143943.P14682543549365379672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094952 (n + 1) + A000096 (n + 1)

end

end A143943.P14682543549365379672

namespace A143943

/-- `A094952(n+1)+A000096(n+1)` -/
def P14682543549365379672.Spec : Prop :=
  ∀ n, P14682543549365379672.a n = A143943 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14682543549365379672.correct : P14682543549365379672.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A143943] [A143943.P14682543549365379672.a, A143943.P9901473116511251571.a] [A000096, A000096.P6925830517264718723.a, A094952, A094952.P4286790486355618082.a, A005449, A005449.P12864083839943164145.a]

end A143943

/-! ## A143943.P13301444322093124534

`A162267(n+1)+A125200(n+1)`
-/

namespace A143943.P13301444322093124534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162267 (n + 1) + A125200 (n + 1)

end

end A143943.P13301444322093124534

namespace A143943

/-- `A162267(n+1)+A125200(n+1)` -/
def P13301444322093124534.Spec : Prop :=
  ∀ n, P13301444322093124534.a n = A143943 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13301444322093124534.correct : P13301444322093124534.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A143943] [A143943.P13301444322093124534.a, A143943.P9901473116511251571.a] [A125200, A125200.P15027065757027609428.a, A162267, A162267.P8031098555059950780.a]

end A143943

/-! ## A143943.P11887236717461070738

`A269538(n+1)-A179824(n+2)`
-/

namespace A143943.P11887236717461070738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269538 (n + 1) - A179824 (n + 2)

end

end A143943.P11887236717461070738

namespace A143943

/-- `A269538(n+1)-A179824(n+2)` -/
def P11887236717461070738.Spec : Prop :=
  ∀ n, P11887236717461070738.a n = A143943 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11887236717461070738.correct : P11887236717461070738.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A143943] [A143943.P11887236717461070738.a, A143943.P9901473116511251571.a] [A179824, A179824.P9800426675404932041.a, A269538, A269538.P3647755235339298466.a]

end A143943

/-! ## A143943.P16408424151012466576

`A228889(n+1)%A094421(n+1)`
-/

namespace A143943.P16408424151012466576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A228889 (n + 1)) (A094421 (n + 1))

end

end A143943.P16408424151012466576

namespace A143943

/-- `A228889(n+1)%A094421(n+1)` -/
def P16408424151012466576.Spec : Prop :=
  ∀ n, P16408424151012466576.a n = A143943 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16408424151012466576.correct : P16408424151012466576.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A143943] [A143943.P16408424151012466576.a, A143943.P9901473116511251571.a] [A094421, A094421.P7734776028087042325.a, A228889, A228889.P2029162195913144389.a]

end A143943

/-! ## A143943.P17092287409250592356

`∑[2+A152743(n+1)]`
-/

namespace A143943.P17092287409250592356
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 + A152743 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143943.P17092287409250592356

namespace A143943

/-- `∑[2+A152743(n+1)]` -/
def P17092287409250592356.Spec : Prop :=
  ∀ n, P17092287409250592356.a n = A143943 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17092287409250592356.correct : P17092287409250592356.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A143943] [A143943.P17092287409250592356.f1, A143943.P17092287409250592356.a, A143943.P9901473116511251571.a] [A152743, A152743.P11194544778889005777.a]

end A143943

/-! ## A143943.P6857452481366776682

`∑[2*A080855(n+1)]`
-/

namespace A143943.P6857452481366776682
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A080855 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143943.P6857452481366776682

namespace A143943

/-- `∑[2*A080855(n+1)]` -/
def P6857452481366776682.Spec : Prop :=
  ∀ n, P6857452481366776682.a n = A143943 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6857452481366776682.correct : P6857452481366776682.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A143943] [A143943.P6857452481366776682.f1, A143943.P6857452481366776682.a, A143943.P9901473116511251571.a] [A080855, A080855.P11017831889788592155.a]

end A143943

/-! ## A143943.P1233994176470584670

`A249354(n+1)+1+n`
-/

namespace A143943.P1233994176470584670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249354 (n + 1) + 1 + (n : ℤ)

end

end A143943.P1233994176470584670

namespace A143943

/-- `A249354(n+1)+1+n` -/
def P1233994176470584670.Spec : Prop :=
  ∀ n, P1233994176470584670.a n = A143943 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1233994176470584670.correct : P1233994176470584670.Spec := by
  intro n
  simp only [A143943, Nat.add_sub_cancel, A143943.P1233994176470584670.a, A143943.P9901473116511251571.a, A249354, A249354.P14794765986060037338.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A143943

/-! ## A143943.P11668100375166924721

`A248621(n+1)/(n+2)`
-/

namespace A143943.P11668100375166924721
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A248621 (n + 1) : ℚ) / (n + 2 : ℚ)

end

end A143943.P11668100375166924721

namespace A143943

/-- `A248621(n+1)/(n+2)` -/
def P11668100375166924721.Spec : Prop :=
  ∀ n, P11668100375166924721.a n = (A143943 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P11668100375166924721.correct : P11668100375166924721.Spec := by
  intro n
  simp only [A143943, Nat.add_sub_cancel, A143943.P11668100375166924721.a, A143943.P9901473116511251571.a, A248621, A248621.P9342273231102720067.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A143943

/-! ## A143943.P14943874491919514982

`A059986(n)+A033580(n+1)`
-/

namespace A143943.P14943874491919514982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059986 n + A033580 (n + 1)

end

end A143943.P14943874491919514982

namespace A143943

/-- `A059986(n)+A033580(n+1)` -/
def P14943874491919514982.Spec : Prop :=
  ∀ n, P14943874491919514982.a n = A143943 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14943874491919514982.correct : P14943874491919514982.Spec := by
  intro n
  simp only [A143943, Nat.add_sub_cancel, A143943.P14943874491919514982.a, A143943.P9901473116511251571.a, A033580, A033580.P10508890947649140634.a, A059986, A059986.P854937850389378493.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A143943

/-!
# A143945: Wiener index of the grid P_n x P_n, where P_n is the path graph on n vertices.

The programs for A143945, the canonical program `A143945.P14188995172882522483` is in `Seq.B000.C025`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A143945 has offset 1).

The definition of A143945 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A143945.P14188995172882522483

`ogf((8x+24x^2+8x^3)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`

The canonical program, it is in `Seq.B000.C025`.
-/

namespace A143945

/-- `ogf((8x+24x^2+8x^3)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P14188995172882522483.Spec : Prop :=
  ∀ n, P14188995172882522483.a n = A143945 (n + 1)

theorem P14188995172882522483.correct : P14188995172882522483.Spec := by
  intro n
  simp only [A143945, Nat.add_sub_cancel]

end A143945

/-! ## A143945.P637284558046970743

`(n+1)^3*((n+1)²-1)/3`
-/

namespace A143945.P637284558046970743
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((n + 1) ^ 3 : ℤ) * (((n + 1) ^ 2 : ℤ) - 1) : ℚ) / 3

end

end A143945.P637284558046970743

namespace A143945

/-- `(n+1)^3*((n+1)²-1)/3` -/
def P637284558046970743.Spec : Prop :=
  ∀ n, P637284558046970743.a n = (A143945 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P637284558046970743.correct : P637284558046970743.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A143945, Nat.add_sub_cancel, A143945.P637284558046970743.a, A143945.P14188995172882522483.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A143945

/-! ## A143945.P9057868231761403084

`∑[lcm(1+n, n)]*(n+1)²`
-/

namespace A143945.P9057868231761403084
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm (1 + n) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * (n + 1) ^ 2

end

end A143945.P9057868231761403084

namespace A143945

/-- `∑[lcm(1+n, n)]*(n+1)²` -/
def P9057868231761403084.Spec : Prop :=
  ∀ n, (P9057868231761403084.a n : ℤ) = A143945 (n + 1)

end A143945

/-! ## A143945.P13742259957879195645

`2*(1+n)²*C(n+2, 3)`
-/

namespace A143945.P13742259957879195645
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (1 + n) ^ 2 * Nat.choose (n + 2) 3

end

end A143945.P13742259957879195645

namespace A143945

/-- `2*(1+n)²*C(n+2, 3)` -/
def P13742259957879195645.Spec : Prop :=
  ∀ n, (P13742259957879195645.a n : ℤ) = A143945 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P13742259957879195645.correct : P13742259957879195645.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A143945, Nat.add_sub_cancel, A143945.P13742259957879195645.a, A143945.P14188995172882522483.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A143945

/-! ## A143945.P9274539468520354448

`∑[C(2*(n+1), 3)]*(n+1)`
-/

namespace A143945.P9274539468520354448
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 * (n + 1)) 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * (n + 1)

end

end A143945.P9274539468520354448

namespace A143945

/-- `∑[C(2*(n+1), 3)]*(n+1)` -/
def P9274539468520354448.Spec : Prop :=
  ∀ n, (P9274539468520354448.a n : ℤ) = A143945 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P9274539468520354448.correct : P9274539468520354448.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A143945, Nat.add_sub_cancel, A143945.P9274539468520354448.f1, A143945.P9274539468520354448.a, A143945.P14188995172882522483.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [Finset.sum_range_succ]
      try push_cast
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A143945

/-! ## A143945.P18445870562226498120

`∑[a(n-1)+4]*∑[∑[n]]` with `a(0)=2`
-/

namespace A143945.P18445870562226498120
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2] fun n f1 =>
  f1 (n - 1) + 4

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * (∑ j ∈ Finset.range (n + 1), f2 j)

end

end A143945.P18445870562226498120

namespace A143945

/-- `∑[a(n-1)+4]*∑[∑[n]]` -/
def P18445870562226498120.Spec : Prop :=
  ∀ n, (P18445870562226498120.a n : ℤ) = A143945 (n + 1)

end A143945

/-! ## A143945.P8075225679675359218

`lcm(2, ∑[2*n+1]*∑[∑[2*n]])`
-/

namespace A143945.P8075225679675359218
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 ((∑ j ∈ Finset.range (n + 1), f1 j) * (∑ j ∈ Finset.range (n + 1), f2 j))

end

end A143945.P8075225679675359218

namespace A143945

/-- `lcm(2, ∑[2*n+1]*∑[∑[2*n]])` -/
def P8075225679675359218.Spec : Prop :=
  ∀ n, (P8075225679675359218.a n : ℤ) = A143945 (n + 1)

end A143945

/-! ## A143945.P7216687513111988395

`∑[∑[8*A004068(n)]]`
-/

namespace A143945.P7216687513111988395
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 * A004068 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143945.P7216687513111988395

namespace A143945

/-- `∑[∑[8*A004068(n)]]` -/
def P7216687513111988395.Spec : Prop :=
  ∀ n, P7216687513111988395.a n = A143945 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P7216687513111988395.correct : P7216687513111988395.Spec := by
  sequence_tactic Tactics.window7_closers_references [A143945] [A143945.P7216687513111988395.f2, A143945.P7216687513111988395.f1, A143945.P7216687513111988395.a, A143945.P14188995172882522483.a] [A004068, A004068.P10357954129654491446.a]

end A143945

/-! ## A143945.P4509179327642450705

`(n+1)*∑[A002492(n)]`
-/

namespace A143945.P4509179327642450705
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002492 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A143945.P4509179327642450705

namespace A143945

/-- `(n+1)*∑[A002492(n)]` -/
def P4509179327642450705.Spec : Prop :=
  ∀ n, P4509179327642450705.a n = A143945 (n + 1)

end A143945

/-! ## A143945.P17557610230025558268

`n/3*A179824(n+2)`
-/

namespace A143945.P17557610230025558268
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / 3 * (A179824 (n + 2) : ℚ)

end

end A143945.P17557610230025558268

namespace A143945

/-- `n/3*A179824(n+2)` -/
def P17557610230025558268.Spec : Prop :=
  ∀ n, P17557610230025558268.a n = (A143945 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17557610230025558268.correct : P17557610230025558268.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A143945] [A143945.P17557610230025558268.a, A143945.P14188995172882522483.a] [A179824, A179824.P9800426675404932041.a]

end A143945

/-! ## A143945.P13940061726384255913

`(n+1)²*∑[A002378(n)]`
-/

namespace A143945.P13940061726384255913
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002378 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A143945.P13940061726384255913

namespace A143945

/-- `(n+1)²*∑[A002378(n)]` -/
def P13940061726384255913.Spec : Prop :=
  ∀ n, P13940061726384255913.a n = A143945 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13940061726384255913.correct : P13940061726384255913.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A143945] [A143945.P13940061726384255913.f1, A143945.P13940061726384255913.a, A143945.P14188995172882522483.a] [A002378, A002378.P6342434596694243671.a]

end A143945

/-! ## A143945.P31027657426796466

`2*A000292(n)*(n+1)²`
-/

namespace A143945.P31027657426796466
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000292 n * ((n + 1) ^ 2 : ℤ)

end

end A143945.P31027657426796466

namespace A143945

/-- `2*A000292(n)*(n+1)²` -/
def P31027657426796466.Spec : Prop :=
  ∀ n, P31027657426796466.a n = A143945 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P31027657426796466.correct : P31027657426796466.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A143945] [A143945.P31027657426796466.a, A143945.P14188995172882522483.a] [A000292, A000292.P18322089543142633594.a]

end A143945

/-! ## A143945.P7536917855304750567

`2*(n+1)*A008911(n+1)`
-/

namespace A143945.P7536917855304750567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ((n + 1 : ℤ) * A008911 (n + 1))

end

end A143945.P7536917855304750567

namespace A143945

/-- `2*(n+1)*A008911(n+1)` -/
def P7536917855304750567.Spec : Prop :=
  ∀ n, P7536917855304750567.a n = A143945 (n + 1)

end A143945

/-! ## A143945.P3537119077888222275

`(n+1)/2*A072819(n+1)`
-/

namespace A143945.P3537119077888222275
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / 2 * (A072819 (n + 1) : ℚ)

end

end A143945.P3537119077888222275

namespace A143945

/-- `(n+1)/2*A072819(n+1)` -/
def P3537119077888222275.Spec : Prop :=
  ∀ n, P3537119077888222275.a n = (A143945 (n + 1) : ℚ)

end A143945

/-! ## A143945.P17931486833663146811

`4/(n+1)*A208954(n+1)`
-/

namespace A143945.P17931486833663146811
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  4 / (n + 1 : ℚ) * (A208954 (n + 1) : ℚ)

end

end A143945.P17931486833663146811

namespace A143945

/-- `4/(n+1)*A208954(n+1)` -/
def P17931486833663146811.Spec : Prop :=
  ∀ n, P17931486833663146811.a n = (A143945 (n + 1) : ℚ)

end A143945

/-! ## A143945.P2491004312366366398

`(n+1)*(A100188(n+1)-(n+1))`
-/

namespace A143945.P2491004312366366398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (A100188 (n + 1) - (n + 1 : ℤ))

end

end A143945.P2491004312366366398

namespace A143945

/-- `(n+1)*(A100188(n+1)-(n+1))` -/
def P2491004312366366398.Spec : Prop :=
  ∀ n, P2491004312366366398.a n = A143945 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2491004312366366398.correct : P2491004312366366398.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A143945] [A143945.P2491004312366366398.a, A143945.P14188995172882522483.a] [A100188, A100188.P13168695682581424372.a]

end A143945

/-! ## A143945.P13427748099247115240

`A000292(n)*A184636(n+1)`
-/

namespace A143945.P13427748099247115240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000292 n * A184636 (n + 1)

end

end A143945.P13427748099247115240

namespace A143945

/-- `A000292(n)*A184636(n+1)` -/
def P13427748099247115240.Spec : Prop :=
  ∀ n, P13427748099247115240.a n = A143945 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P13427748099247115240.correct : P13427748099247115240.Spec := by
  sequence_tactic Tactics.window7_closers_references [A143945] [A143945.P13427748099247115240.a, A143945.P14188995172882522483.a] [A000292, A000292.P18322089543142633594.a, A184636, A184636.P7406519886784472578.f1, A184636.P7406519886784472578.a]

end A143945

/-! ## A143945.P17222190750373971446

`A288961(n+1)+A121782(n+1)`
-/

namespace A143945.P17222190750373971446
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288961 (n + 1) + A121782 (n + 1)

end

end A143945.P17222190750373971446

namespace A143945

/-- `A288961(n+1)+A121782(n+1)` -/
def P17222190750373971446.Spec : Prop :=
  ∀ n, P17222190750373971446.a n = A143945 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P17222190750373971446.correct : P17222190750373971446.Spec := by
  sequence_tactic Tactics.window7_closers_references [A143945] [A143945.P17222190750373971446.a, A143945.P14188995172882522483.a] [A121782, A121782.P12029668431150300008.a, A288961, A288961.P15671612016636585479.a]

end A143945

/-! ## A143945.P1493726532229248208

`A005843(n+1)*A008911(n+1)`
-/

namespace A143945.P1493726532229248208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (n + 1) * A008911 (n + 1)

end

end A143945.P1493726532229248208

namespace A143945

/-- `A005843(n+1)*A008911(n+1)` -/
def P1493726532229248208.Spec : Prop :=
  ∀ n, P1493726532229248208.a n = A143945 (n + 1)

end A143945

/-! ## A143945.P2528679138743322686

`A292053(n+1)+2*A024166(n)`
-/

namespace A143945.P2528679138743322686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292053 (n + 1) + 2 * A024166 n

end

end A143945.P2528679138743322686

namespace A143945

/-- `A292053(n+1)+2*A024166(n)` -/
def P2528679138743322686.Spec : Prop :=
  ∀ n, P2528679138743322686.a n = A143945 (n + 1)

end A143945

/-!
# A143947: Triangle read by rows: T(n,k) is the number of permutations of [n] for which the sum of the positions of the right-to-left minima is k (1 <= k <= n*(n+1)/2).

The programs for A143947, there is no canonical definition to state claims against.
-/

/-! ## A143947.P3295366112294238759

`and(A053265(n), A194083(A214514(n+1)))`
-/

namespace A143947.P3295366112294238759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A053265 n) (A194083 (A214514 (n + 1)).toNat)

end

end A143947.P3295366112294238759

/-! ## A143947.P2524728836455640092

`A007895(A058865(n+1)^A172414(n))`
-/

namespace A143947.P2524728836455640092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007895 (SequenceMachineLib.roundAway ((A058865 (n + 1) : ℚ) ^ (A172414 n : ℤ))).toNat

end

end A143947.P2524728836455640092

/-!
# A143948: Number of permutations of some {1,2,...,k} in which the sum of the positions of the right-to-left minima is n.

The programs for A143948, there is no canonical definition to state claims against.
-/

/-! ## A143948.P4478213151704433651

`A147680(A378730(n))`
-/

namespace A143948.P4478213151704433651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147680 (A378730 n).toNat

end

end A143948.P4478213151704433651

/-! ## A143948.P922821326197988378

`A230060(A334578(n))`
-/

namespace A143948.P922821326197988378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230060 (A334578 n).toNat

end

end A143948.P922821326197988378

/-! ## A143948.P10239082701380666609

`A195836(A058397(n+1))`
-/

namespace A143948.P10239082701380666609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195836 (A058397 (n + 1)).toNat

end

end A143948.P10239082701380666609

/-!
# A143949: Triangle read by rows: T(n,k) is the number of n-Dyck paths containing k odd-length descents to ground level (0<=k<=n).

The programs for A143949, there is no canonical definition to state claims against.
-/

/-! ## A143949.P5624628813991378647

`A127321(lcm(A134380(n), A198261(n)))`
-/

namespace A143949.P5624628813991378647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127321 (Int.lcm (A134380 n) (A198261 n))

end

end A143949.P5624628813991378647

/-! ## A143949.P14183565903935988975

`A328456(A152148(n))`
-/

namespace A143949.P14183565903935988975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328456 (A152148 n).toNat

end

end A143949.P14183565903935988975

/-! ## A143949.P12169393260782782893

`A357743(A302224(n+2))`
-/

namespace A143949.P12169393260782782893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357743 (A302224 (n + 2)).toNat

end

end A143949.P12169393260782782893

/-! ## A143949.P4411641894804023532

`A358871(A302670(n+2))`
-/

namespace A143949.P4411641894804023532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358871 (A302670 (n + 2)).toNat

end

end A143949.P4411641894804023532

/-! ## A143949.P482486652695392876

`A262324(10*A124323(n))`
-/

namespace A143949.P482486652695392876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262324 (10 * A124323 n).toNat

end

end A143949.P482486652695392876

/-!
# A143951: Number of Dyck paths such that the area between the x-axis and the path is n.

The programs for A143951, there is no canonical definition to state claims against.
-/

/-! ## A143951.P8292457245378692130

`A276571(A190162(abs(1-n)))`
-/

namespace A143951.P8292457245378692130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276571 (A190162 |1 - (n : ℤ)|.toNat).toNat

end

end A143951.P8292457245378692130

/-! ## A143951.P12489270143681321569

`or(A078620(n+1), A188068(A250285(n)))`
-/

namespace A143951.P12489270143681321569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A078620 (n + 1)) (A188068 (A250285 n).toNat)

end

end A143951.P12489270143681321569

/-! ## A143951.P10301531526778829180

`A100617(A190162(n))`
-/

namespace A143951.P10301531526778829180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100617 (A190162 n).toNat

end

end A143951.P10301531526778829180

/-! ## A143951.P12002298608106032756

`A088141(A202842(n))`
-/

namespace A143951.P12002298608106032756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088141 (A202842 n).toNat

end

end A143951.P12002298608106032756

/-! ## A143951.P8462888643022064993

`A111654(A127602(n+2))`
-/

namespace A143951.P8462888643022064993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111654 (A127602 (n + 2)).toNat

end

end A143951.P8462888643022064993

/-!
# A143952: Triangle read by rows: T(n,k) is the number of Dyck paths of semilength n having k peak plateaux (0<=k<=floor(n/2)). A peak plateau is a run of consecutive peaks that is preceded by an upstep and followed by a down step; a peak consists of an upstep followed by a downstep.

The programs for A143952, there is no canonical definition to state claims against.
-/

/-! ## A143952.P10937478260457475730

`A101919(A091018(n))`
-/

namespace A143952.P10937478260457475730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101919 (A091018 n).toNat

end

end A143952.P10937478260457475730

/-! ## A143952.P6358665341442807128

`A097877(n)-A178798(A000045(n))`
-/

namespace A143952.P6358665341442807128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097877 n - A178798 (A000045 n).toNat

end

end A143952.P6358665341442807128

/-! ## A143952.P12167490354394823818

`A097877(n)-A178798(A001590(n))`
-/

namespace A143952.P12167490354394823818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097877 n - A178798 (A001590 n).toNat

end

end A143952.P12167490354394823818

/-! ## A143952.P17764364720603770363

`A097877(n)-A178798(A157726(n))`
-/

namespace A143952.P17764364720603770363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097877 n - A178798 (A157726 n).toNat

end

end A143952.P17764364720603770363

/-!
# A143954: Number of peaks in the peak plateaux of all Dyck paths of semilength n.

The programs for A143954, the canonical program `A143954.P7218840039139452048` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A143954 has offset 0).

The definition of A143954 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 170 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A143954.P7218840039139452048

`∑[∑[floor((A323230(n)-1)/2)]]`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A143954

/-- `∑[∑[floor((A323230(n)-1)/2)]]` -/
def P7218840039139452048.Spec : Prop :=
  ∀ n, P7218840039139452048.a n = A143954 n

theorem P7218840039139452048.correct : P7218840039139452048.Spec := by
  intro n
  simp only [A143954]

end A143954

/-! ## A143954.P1862235160517907962

`∑[∑[floor(n*A120588(n)/2)]]`
-/

namespace A143954.P1862235160517907962
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((n : ℤ) * A120588 n : ℚ) / 2⌋

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143954.P1862235160517907962

namespace A143954

/-- `∑[∑[floor(n*A120588(n)/2)]]` -/
def P1862235160517907962.Spec : Prop :=
  ∀ n, P1862235160517907962.a n = A143954 n

end A143954

/-! ## A143954.P5587922481000201551

`∑[A191790(record[T(n-1,k-1)+2])]` with `a(0)=0, a(1)=1, a(2)=2, a(3)=1, a(4)=0`
-/

namespace A143954.P5587922481000201551
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 2, 1, 0] fun n f2 =>
  SequenceMachineLib.triUpLeft f2 n + 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191790 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143954.P5587922481000201551

namespace A143954

/-- `∑[A191790(record[T(n-1,k-1)+2])]` -/
def P5587922481000201551.Spec : Prop :=
  ∀ n, P5587922481000201551.a n = A143954 n

end A143954

/-! ## A143954.P17902224637748372146

`∑[A191790(A004275(n))]`
-/

namespace A143954.P17902224637748372146
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191790 (A004275 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143954.P17902224637748372146

namespace A143954

/-- `∑[A191790(A004275(n))]` -/
def P17902224637748372146.Spec : Prop :=
  ∀ n, P17902224637748372146.a n = A143954 n

end A143954

/-! ## A143954.P8139665539684361615

`∑[A191790(record[A029578(n)])]`
-/

namespace A143954.P8139665539684361615
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029578 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191790 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143954.P8139665539684361615

namespace A143954

/-- `∑[A191790(record[A029578(n)])]` -/
def P8139665539684361615.Spec : Prop :=
  ∀ n, P8139665539684361615.a n = A143954 n

end A143954

/-! ## A143954.P18222103396304280504

`∑[A191790(record[A110090(n)])]`
-/

namespace A143954.P18222103396304280504
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110090 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191790 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143954.P18222103396304280504

namespace A143954

/-- `∑[A191790(record[A110090(n)])]` -/
def P18222103396304280504.Spec : Prop :=
  ∀ n, P18222103396304280504.a n = A143954 n

end A143954

/-! ## A143954.P11660372246495351818

`∑[A191790(record[A265667(n)])]`
-/

namespace A143954.P11660372246495351818
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265667 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191790 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143954.P11660372246495351818

namespace A143954

/-- `∑[A191790(record[A265667(n)])]` -/
def P11660372246495351818.Spec : Prop :=
  ∀ n, P11660372246495351818.a n = A143954 n

end A143954

/-! ## A143954.P18385012108890536607

`∑[A191790(eq[1, A093178(n)])]`
-/

namespace A143954.P18385012108890536607
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093178 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191790 (SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143954.P18385012108890536607

namespace A143954

/-- `∑[A191790(eq[1, A093178(n)])]` -/
def P18385012108890536607.Spec : Prop :=
  ∀ n, P18385012108890536607.a n = A143954 n

end A143954

/-! ## A143954.P4259557658996458377

`∑[A001791(n)-∑[A216318(n)]]`
-/

namespace A143954.P4259557658996458377
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216318 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001791 n - ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143954.P4259557658996458377

namespace A143954

/-- `∑[A001791(n)-∑[A216318(n)]]` -/
def P4259557658996458377.Spec : Prop :=
  ∀ n, P4259557658996458377.a n = A143954 n

end A143954

/-! ## A143954.P8532905491568551427

`∑[A024718(n)]-(A024718(n)+n)`
-/

namespace A143954.P8532905491568551427
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024718 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (A024718 n + (n : ℤ))

end

end A143954.P8532905491568551427

namespace A143954

/-- `∑[A024718(n)]-(A024718(n)+n)` -/
def P8532905491568551427.Spec : Prop :=
  ∀ n, P8532905491568551427.a n = A143954 n

end A143954

/-! ## A143954.P6146706036822801868

`∑[A174783(2*n)]-A174783(2*n)`
-/

namespace A143954.P6146706036822801868
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174783 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A174783 (2 * n)

end

end A143954.P6146706036822801868

namespace A143954

/-- `∑[A174783(2*n)]-A174783(2*n)` -/
def P6146706036822801868.Spec : Prop :=
  ∀ n, P6146706036822801868.a n = A143954 n

end A143954

/-! ## A143954.P16698655885465174468

`∑[A191790(2*n)]-A191790(2*n)`
-/

namespace A143954.P16698655885465174468
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191790 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A191790 (2 * n)

end

end A143954.P16698655885465174468

namespace A143954

/-- `∑[A191790(2*n)]-A191790(2*n)` -/
def P16698655885465174468.Spec : Prop :=
  ∀ n, P16698655885465174468.a n = A143954 n

end A143954

/-! ## A143954.P8370793858841008154

`∑[A332754(2*n+1)]-A332754(2*n+1)`
-/

namespace A143954.P8370793858841008154
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332754 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A332754 (2 * n + 1)

end

end A143954.P8370793858841008154

namespace A143954

/-- `∑[A332754(2*n+1)]-A332754(2*n+1)` -/
def P8370793858841008154.Spec : Prop :=
  ∀ n, P8370793858841008154.a n = A143954 n

end A143954

/-! ## A143954.P12768352255454582993

`∑[A332754(A109128(∑[n]+1))]`
-/

namespace A143954.P12768352255454582993
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332754 (A109128 (∑ j ∈ Finset.range (n + 1), f2 j + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143954.P12768352255454582993

namespace A143954

/-- `∑[A332754(A109128(∑[n]+1))]` -/
def P12768352255454582993.Spec : Prop :=
  ∀ n, P12768352255454582993.a n = A143954 n

end A143954

/-!
# A143955: Sum of the altitudes of the leftmost valleys of all Dyck paths of semilength n (if path has no valley, then this altitude is taken to be 0).

The programs for A143955, the canonical program `A143955.P2620701624282528188` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A143955 has offset 0).

The definition of A143955 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 172 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A143955.P2761700172701399327

`5-∑[A115144(n+2)]`
-/

namespace A143955.P2761700172701399327
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115144 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143955.P2761700172701399327

namespace A143955

/-- `5-∑[A115144(n+2)]` -/
def P2761700172701399327.Spec : Prop :=
  ∀ n, P2761700172701399327.a n = A143955 n

end A143955

/-! ## A143955.P2620701624282528188

`A000245(n)-A014138(n)`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A143955

/-- `A000245(n)-A014138(n)` -/
def P2620701624282528188.Spec : Prop :=
  ∀ n, P2620701624282528188.a n = A143955 n

theorem P2620701624282528188.correct : P2620701624282528188.Spec := by
  intro n
  simp only [A143955]

end A143955

/-! ## A143955.P16349903752491288046

`A279557(n)-A000108(n)`
-/

namespace A143955.P16349903752491288046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279557 n - A000108 n

end

end A143955.P16349903752491288046

namespace A143955

/-- `A279557(n)-A000108(n)` -/
def P16349903752491288046.Spec : Prop :=
  ∀ n, P16349903752491288046.a n = A143955 n

end A143955

/-! ## A143955.P7404522286880474364

`A279557(n)-abs(A168491(n))`
-/

namespace A143955.P7404522286880474364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279557 n - |A168491 n|

end

end A143955.P7404522286880474364

namespace A143955

/-- `A279557(n)-abs(A168491(n))` -/
def P7404522286880474364.Spec : Prop :=
  ∀ n, P7404522286880474364.a n = A143955 n

end A143955

/-! ## A143955.P5906923152875781037

`∑[A071738(n)-A000108(n)]`
-/

namespace A143955.P5906923152875781037
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071738 n - A000108 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143955.P5906923152875781037

namespace A143955

/-- `∑[A071738(n)-A000108(n)]` -/
def P5906923152875781037.Spec : Prop :=
  ∀ n, P5906923152875781037.a n = A143955 n

end A143955

/-! ## A143955.P1038647855268220963

`A106271(n)+Δ[A246604(n)]`
-/

namespace A143955.P1038647855268220963
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246604 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106271 n + (f1 (n + 1) - f1 n)

end

end A143955.P1038647855268220963

namespace A143955

/-- `A106271(n)+Δ[A246604(n)]` -/
def P1038647855268220963.Spec : Prop :=
  ∀ n, P1038647855268220963.a n = A143955 n

/-- Found by the tactic `unfold_references`. -/
theorem P1038647855268220963.correct : P1038647855268220963.Spec := by
  intro n
  simp only [A143955, Nat.add_sub_cancel, A143955.P1038647855268220963.f1, A143955.P1038647855268220963.a, A143955.P2620701624282528188.a, A000245, A000245.P15461013057778681831.a, A014138, A014138.P8012092781455815566.a, A106271, A106271.P8734074727395476678.a, A246604, A246604.P5603396420743086449.a, A000108, A000108.P17551949696095299361.a, A014137, A014137.P1978746088953100721.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A143955

/-! ## A143955.P9766093847705834031

`Δ[A000108(n)]-A014138(n)`
-/

namespace A143955.P9766093847705834031
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000108 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A014138 n

end

end A143955.P9766093847705834031

namespace A143955

/-- `Δ[A000108(n)]-A014138(n)` -/
def P9766093847705834031.Spec : Prop :=
  ∀ n, P9766093847705834031.a n = A143955 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P9766093847705834031.correct : P9766093847705834031.Spec := by
  sequence_tactic Tactics.offset_window_closers [A143955] [A143955.P9766093847705834031.f1, A143955.P9766093847705834031.a, A143955.P2620701624282528188.a] []

end A143955

/-! ## A143955.P3999215955525179925

`Δ[A120304(n)]-A014138(n)`
-/

namespace A143955.P3999215955525179925
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120304 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A014138 n

end

end A143955.P3999215955525179925

namespace A143955

/-- `Δ[A120304(n)]-A014138(n)` -/
def P3999215955525179925.Spec : Prop :=
  ∀ n, P3999215955525179925.a n = A143955 n

/-- Found by the tactic `unfold_references`. -/
theorem P3999215955525179925.correct : P3999215955525179925.Spec := by
  intro n
  simp only [A143955, Nat.add_sub_cancel, A143955.P3999215955525179925.f1, A143955.P3999215955525179925.a, A143955.P2620701624282528188.a, A000245, A000245.P15461013057778681831.a, A014138, A014138.P8012092781455815566.a, A120304, A120304.P16195813583233364787.a, A000108, A000108.P17551949696095299361.a, A014137, A014137.P1978746088953100721.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A143955

/-! ## A143955.P14333693815706897966

`A279557(n)-Δ[A155587(n)]`
-/

namespace A143955.P14333693815706897966
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155587 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279557 n - (f1 (n + 1) - f1 n)

end

end A143955.P14333693815706897966

namespace A143955

/-- `A279557(n)-Δ[A155587(n)]` -/
def P14333693815706897966.Spec : Prop :=
  ∀ n, P14333693815706897966.a n = A143955 n

end A143955

/-! ## A143955.P10559051426438539747

`A000245(n)+1-A014137(n)`
-/

namespace A143955.P10559051426438539747
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000245 n + (1 - A014137 n)

end

end A143955.P10559051426438539747

namespace A143955

/-- `A000245(n)+1-A014137(n)` -/
def P10559051426438539747.Spec : Prop :=
  ∀ n, P10559051426438539747.a n = A143955 n

/-- Found by the tactic `unfold_references`. -/
theorem P10559051426438539747.correct : P10559051426438539747.Spec := by
  intro n
  simp only [A143955, Nat.add_sub_cancel, A143955.P10559051426438539747.a, A143955.P2620701624282528188.a, A000245, A000245.P15461013057778681831.a, A014137, A014137.P1978746088953100721.a, A014138, A014138.P8012092781455815566.a, A000108, A000108.P17551949696095299361.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A143955

/-! ## A143955.P15524012579437555227

`A000245(n)+A106271(n)-1`
-/

namespace A143955.P15524012579437555227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000245 n + (A106271 n - 1)

end

end A143955.P15524012579437555227

namespace A143955

/-- `A000245(n)+A106271(n)-1` -/
def P15524012579437555227.Spec : Prop :=
  ∀ n, P15524012579437555227.a n = A143955 n

/-- Found by the tactic `unfold_references`. -/
theorem P15524012579437555227.correct : P15524012579437555227.Spec := by
  intro n
  simp only [A143955, Nat.add_sub_cancel, A143955.P15524012579437555227.a, A143955.P2620701624282528188.a, A000245, A000245.P15461013057778681831.a, A014138, A014138.P8012092781455815566.a, A106271, A106271.P8734074727395476678.a, A000108, A000108.P17551949696095299361.a, A014137, A014137.P1978746088953100721.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A143955

/-! ## A143955.P8562217172328658756

`A279557(n)-A126120(2*n)`
-/

namespace A143955.P8562217172328658756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279557 n - A126120 (2 * n)

end

end A143955.P8562217172328658756

namespace A143955

/-- `A279557(n)-A126120(2*n)` -/
def P8562217172328658756.Spec : Prop :=
  ∀ n, P8562217172328658756.a n = A143955 n

end A143955

/-! ## A143955.P8789162183734591392

`A000245(n)+1-∑[A000108(n)]`
-/

namespace A143955.P8789162183734591392
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000108 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000245 n + (1 - ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A143955.P8789162183734591392

namespace A143955

/-- `A000245(n)+1-∑[A000108(n)]` -/
def P8789162183734591392.Spec : Prop :=
  ∀ n, P8789162183734591392.a n = A143955 n

end A143955

/-! ## A143955.P13323013114109811766

`Δ[A000108(n)]+1-A014137(n)`
-/

namespace A143955.P13323013114109811766
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000108 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + (1 - A014137 n)

end

end A143955.P13323013114109811766

namespace A143955

/-- `Δ[A000108(n)]+1-A014137(n)` -/
def P13323013114109811766.Spec : Prop :=
  ∀ n, P13323013114109811766.a n = A143955 n

/-- Found by the tactic `unfold_references`. -/
theorem P13323013114109811766.correct : P13323013114109811766.Spec := by
  intro n
  simp only [A143955, Nat.add_sub_cancel, A143955.P13323013114109811766.f1, A143955.P13323013114109811766.a, A143955.P2620701624282528188.a, A000108, A000108.P17551949696095299361.a, A000245, A000245.P15461013057778681831.a, A014137, A014137.P1978746088953100721.a, A014138, A014138.P8012092781455815566.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A143955

/-! ## A143955.P1921742298364934336

`∑[A000245(n)]+2-A081293(n)`
-/

namespace A143955.P1921742298364934336
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000245 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (2 - A081293 n)

end

end A143955.P1921742298364934336

namespace A143955

/-- `∑[A000245(n)]+2-A081293(n)` -/
def P1921742298364934336.Spec : Prop :=
  ∀ n, P1921742298364934336.a n = A143955 n

end A143955

/-! ## A143955.P1697233653849489565

`Δ[A120588(n+1)]-A014138(n)`
-/

namespace A143955.P1697233653849489565
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120588 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A014138 n

end

end A143955.P1697233653849489565

namespace A143955

/-- `Δ[A120588(n+1)]-A014138(n)` -/
def P1697233653849489565.Spec : Prop :=
  ∀ n, P1697233653849489565.a n = A143955 n

end A143955

/-! ## A143955.P17329799619708966444

`A279557(n)-A089408(2*n+1)`
-/

namespace A143955.P17329799619708966444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279557 n - A089408 (2 * n + 1)

end

end A143955.P17329799619708966444

namespace A143955

/-- `A279557(n)-A089408(2*n+1)` -/
def P17329799619708966444.Spec : Prop :=
  ∀ n, P17329799619708966444.a n = A143955 n

end A143955

/-! ## A143955.P262226714649096451

`Δ[A089408(2*n+1)]-A014138(n)`
-/

namespace A143955.P262226714649096451
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089408 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A014138 n

end

end A143955.P262226714649096451

namespace A143955

/-- `Δ[A089408(2*n+1)]-A014138(n)` -/
def P262226714649096451.Spec : Prop :=
  ∀ n, P262226714649096451.a n = A143955 n

end A143955

/-! ## A143955.P14078109200052310981

`Δ[A263986(n)+A000045(n)]-A014138(n)`
-/

namespace A143955.P14078109200052310981
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263986 n + A000045 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A014138 n

end

end A143955.P14078109200052310981

namespace A143955

/-- `Δ[A263986(n)+A000045(n)]-A014138(n)` -/
def P14078109200052310981.Spec : Prop :=
  ∀ n, P14078109200052310981.a n = A143955 n

/-- Found by the tactic `unfold_references`. -/
theorem P14078109200052310981.correct : P14078109200052310981.Spec := by
  intro n
  simp only [A143955, Nat.add_sub_cancel, A143955.P14078109200052310981.f1, A143955.P14078109200052310981.a, A143955.P2620701624282528188.a, A000045, A000045.P11838749114346432762.a, A000245, A000245.P15461013057778681831.a, A014138, A014138.P8012092781455815566.a, A263986, A263986.P11008450882714767519.a, A000108, A000108.P17551949696095299361.a, A014137, A014137.P1978746088953100721.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A143955

/-! ## A143955.P9811067470658398863

`A000108(n+1)-(A014138(n)+A000108(n))`
-/

namespace A143955.P9811067470658398863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000108 (n + 1) - (A014138 n + A000108 n)

end

end A143955.P9811067470658398863

namespace A143955

/-- `A000108(n+1)-(A014138(n)+A000108(n))` -/
def P9811067470658398863.Spec : Prop :=
  ∀ n, P9811067470658398863.a n = A143955 n

/-- Found by the tactic `unfold_references`. -/
theorem P9811067470658398863.correct : P9811067470658398863.Spec := by
  intro n
  simp only [A143955, Nat.add_sub_cancel, A143955.P9811067470658398863.a, A143955.P2620701624282528188.a, A000108, A000108.P17551949696095299361.a, A000245, A000245.P15461013057778681831.a, A014138, A014138.P8012092781455815566.a, A014137, A014137.P1978746088953100721.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A143955

/-!
# A143956: Triangle read by rows, A000012 * A136521 * A000012; 1<=k<=n.

The programs for A143956, the canonical program `A143956.P1371318794104656067` is in `Seq.B000.C025`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A143956 has offset 1).

The definition of A143956 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A143956.P1371318794104656067

`2+T(n-1,k)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C025`.
-/

namespace A143956

/-- `2+T(n-1,k)` -/
def P1371318794104656067.Spec : Prop :=
  ∀ n, (P1371318794104656067.a n : ℤ) = A143956 (n + 1)

theorem P1371318794104656067.correct : P1371318794104656067.Spec := by
  intro n
  simp only [A143956, Nat.add_sub_cancel]

end A143956

/-! ## A143956.P3605373077175611780

`2-floor(-T(n-1,k))` with `a(0)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A143956.P3605373077175611780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 - (-SequenceMachineLib.triUp a n)

end

end A143956.P3605373077175611780

namespace A143956

/-- `2-floor(-T(n-1,k))` -/
def P3605373077175611780.Spec : Prop :=
  ∀ n, P3605373077175611780.a n = A143956 (n + 1)

end A143956

/-! ## A143956.P304261109040961948

`1-xor(T(n-1,k), -1)` with `a(0)=1`
-/

namespace A143956.P304261109040961948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  1 - Int.xor (SequenceMachineLib.triUp a n) (-1)

end

end A143956.P304261109040961948

namespace A143956

/-- `1-xor(T(n-1,k), -1)` -/
def P304261109040961948.Spec : Prop :=
  ∀ n, P304261109040961948.a n = A143956 (n + 1)

end A143956

/-! ## A143956.P11736493783617624251

`2-(T(n-1,k)-2*T(n-1,k))` with `a(0)=1`
-/

namespace A143956.P11736493783617624251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 - (SequenceMachineLib.triUp a n - 2 * SequenceMachineLib.triUp a n)

end

end A143956.P11736493783617624251

namespace A143956

/-- `2-(T(n-1,k)-2*T(n-1,k))` -/
def P11736493783617624251.Spec : Prop :=
  ∀ n, P11736493783617624251.a n = A143956 (n + 1)

end A143956

/-! ## A143956.P14316608771503793009

`abs(xor(abs(xor(T(n-1,k), -1)), -1))` with `a(0)=1`
-/

namespace A143956.P14316608771503793009
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  |(Int.xor |Int.xor (SequenceMachineLib.triUp a n) (-1)| (-1))|

end

end A143956.P14316608771503793009

namespace A143956

/-- `abs(xor(abs(xor(T(n-1,k), -1)), -1))` -/
def P14316608771503793009.Spec : Prop :=
  ∀ n, P14316608771503793009.a n = A143956 (n + 1)

end A143956

/-! ## A143956.P5181070096831402221

`-xor(-xor(T(n-1,k), -1), -1)` with `a(0)=1`
-/

namespace A143956.P5181070096831402221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  -Int.xor (-Int.xor (SequenceMachineLib.triUp a n) (-1)) (-1)

end

end A143956.P5181070096831402221

namespace A143956

/-- `-xor(-xor(T(n-1,k), -1), -1)` -/
def P5181070096831402221.Spec : Prop :=
  ∀ n, P5181070096831402221.a n = A143956 (n + 1)

end A143956

/-! ## A143956.P15400549681182683243

`a(n-1)-(T(n-1,k-1)-T(n-1,k))` with `a(0)=1, a(1)=3`
-/

namespace A143956.P15400549681182683243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  a (n - 1) - (SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triUp a n)

end

end A143956.P15400549681182683243

namespace A143956

/-- `a(n-1)-(T(n-1,k-1)-T(n-1,k))` -/
def P15400549681182683243.Spec : Prop :=
  ∀ n, P15400549681182683243.a n = A143956 (n + 1)

end A143956

/-! ## A143956.P13806170094553231588

`2+T(row(n)-1, col(n))` with `a(0)=1`
-/

namespace A143956.P13806170094553231588
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  2 + SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 1) (SequenceMachineLib.triCol n : ℤ)

end

end A143956.P13806170094553231588

namespace A143956

/-- `2+T(row(n)-1, col(n))` -/
def P13806170094553231588.Spec : Prop :=
  ∀ n, (P13806170094553231588.a n : ℤ) = A143956 (n + 1)

end A143956

/-! ## A143956.P9025686102245610383

`T(n-1,k)-(T(T(n-1,k+1), T(n-1,k))-2-Δ[row(n)])` with `a(0)=1`
-/

namespace A143956.P9025686102245610383
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp a n - (SequenceMachineLib.triAt a (SequenceMachineLib.triUpRight a n) (SequenceMachineLib.triUp a n) - 2 - ((f1 (n + 1) : ℤ) - (f1 n : ℤ)))

end

end A143956.P9025686102245610383

namespace A143956

/-- `T(n-1,k)-(T(T(n-1,k+1), T(n-1,k))-2-Δ[row(n)])` -/
def P9025686102245610383.Spec : Prop :=
  ∀ n, P9025686102245610383.a n = A143956 (n + 1)

end A143956

/-! ## A143956.P13251573640963994148

`2*(row(n)-col(n))+2-char[∑[n]]`
-/

namespace A143956.P13251573640963994148
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)) + (2 - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ))

end

end A143956.P13251573640963994148

namespace A143956

/-- `2*(row(n)-col(n))+2-char[∑[n]]` -/
def P13251573640963994148.Spec : Prop :=
  ∀ n, P13251573640963994148.a n = A143956 (n + 1)

end A143956

/-! ## A143956.P6220577869225882427

`2*(C(comp[∑[n]]-n, 2)-n)-char[∑[n]]`
-/

namespace A143956.P6220577869225882427
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ((Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 : ℤ) - (n : ℤ)) - ((if ∃ j, f3 j = n then 1 else 0 : ℕ) : ℤ)

end

end A143956.P6220577869225882427

namespace A143956

/-- `2*(C(comp[∑[n]]-n, 2)-n)-char[∑[n]]` -/
def P6220577869225882427.Spec : Prop :=
  ∀ n, P6220577869225882427.a n = A143956 (n + 1)

end A143956

/-! ## A143956.P17691317206630625032

`(n²+1+n)%(comp[C(n, 2)]+1)+1-char[∑[n]]`
-/

namespace A143956.P17691317206630625032
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((n ^ 2 + 1 + n) % (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + 1) : ℕ) : ℤ) + (1 - ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ))

end

end A143956.P17691317206630625032

namespace A143956

/-- `(n²+1+n)%(comp[C(n, 2)]+1)+1-char[∑[n]]` -/
def P17691317206630625032.Spec : Prop :=
  ∀ n, P17691317206630625032.a n = A143956 (n + 1)

end A143956

/-! ## A143956.P304768554615358546

`A099375(n)+char[comp[∑[n]]]`
-/

namespace A143956.P304768554615358546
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
  A099375 n + ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A143956.P304768554615358546

namespace A143956

/-- `A099375(n)+char[comp[∑[n]]]` -/
def P304768554615358546.Spec : Prop :=
  ∀ n, P304768554615358546.a n = A143956 (n + 1)

end A143956

/-! ## A143956.P16743988396832602116

`abs(xor(-2, A185782(n+1)))`
-/

namespace A143956.P16743988396832602116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.xor (-2) (A185782 (n + 1))|

end

end A143956.P16743988396832602116

namespace A143956

/-- `abs(xor(-2, A185782(n+1)))` -/
def P16743988396832602116.Spec : Prop :=
  ∀ n, P16743988396832602116.a n = A143956 (n + 1)

end A143956

/-! ## A143956.P10077632497249391690

`lcm(2, A143593(n+1))/2`
-/

namespace A143956.P10077632497249391690
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm 2 (A143593 (n + 1)) : ℚ) / 2

end

end A143956.P10077632497249391690

namespace A143956

/-- `lcm(2, A143593(n+1))/2` -/
def P10077632497249391690.Spec : Prop :=
  ∀ n, P10077632497249391690.a n = (A143956 (n + 1) : ℚ)

end A143956

/-! ## A143956.P15256757361758875329

`A212012(n+1)-char[∑[n]]`
-/

namespace A143956.P15256757361758875329
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212012 (n + 1) - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A143956.P15256757361758875329

namespace A143956

/-- `A212012(n+1)-char[∑[n]]` -/
def P15256757361758875329.Spec : Prop :=
  ∀ n, P15256757361758875329.a n = A143956 (n + 1)

end A143956

/-! ## A143956.P13236574391635259298

`log2(A262616(n))+2-char[∑[n]]`
-/

namespace A143956.P13236574391635259298
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A262616 n : ℝ) + (2 - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) : ℝ)

end

end A143956.P13236574391635259298

namespace A143956

/-- `log2(A262616(n))+2-char[∑[n]]` -/
def P13236574391635259298.Spec : Prop :=
  ∀ n, P13236574391635259298.a n = (A143956 (n + 1) : ℝ)

end A143956

/-! ## A143956.P2943045134600194247

`round(sqrt(2*n))+A114327(n)+1`
-/

namespace A143956.P2943045134600194247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (2 * n : ℝ)) + (A114327 n + 1)

end

end A143956.P2943045134600194247

namespace A143956

/-- `round(sqrt(2*n))+A114327(n)+1` -/
def P2943045134600194247.Spec : Prop :=
  ∀ n, P2943045134600194247.a n = A143956 (n + 1)

end A143956

/-! ## A143956.P3503422172023720273

`round(sqrt(2*n))+A038722(n+1)-n`
-/

namespace A143956.P3503422172023720273
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (2 * n : ℝ)) + (A038722 (n + 1) - (n : ℤ))

end

end A143956.P3503422172023720273

namespace A143956

/-- `round(sqrt(2*n))+A038722(n+1)-n` -/
def P3503422172023720273.Spec : Prop :=
  ∀ n, P3503422172023720273.a n = A143956 (n + 1)

end A143956

/-! ## A143956.P6240571211503317400

`A026741(A143593(n+1))`
-/

namespace A143956.P6240571211503317400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (A143593 (n + 1)).toNat

end

end A143956.P6240571211503317400

namespace A143956

/-- `A026741(A143593(n+1))` -/
def P6240571211503317400.Spec : Prop :=
  ∀ n, P6240571211503317400.a n = A143956 (n + 1)

end A143956

/-!
# A143957: An integer >= 2 is included if {the difference between the largest and smallest primes dividing n} divides n+1.

The programs for A143957, the canonical program `A143957.P16262470991265416552` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A143957 has offset 1).

The definition of A143957 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 307 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A143957.P16262470991265416552

`eq[n+2, lcm(n+2, A046665(n+1))]+1`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A143957

/-- `eq[n+2, lcm(n+2, A046665(n+1))]+1` -/
def P16262470991265416552.Spec : Prop :=
  ∀ n, (P16262470991265416552.a n : ℤ) = A143957 (n + 1)

theorem P16262470991265416552.correct : P16262470991265416552.Spec := by
  intro n
  simp only [A143957, Nat.add_sub_cancel]

end A143957

/-!
# A143958: Integers n > 1 such that n-1 is divisible by the difference between the largest and smallest primes dividing n.

The programs for A143958, the canonical program `A143958.P17533208295333791047` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A143958 has offset 1).

The definition of A143958 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 455 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A143958.P17533208295333791047

`eq[A004277(n)/2, lcm(n, A046665(n+1))]+1`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A143958

/-- `eq[A004277(n)/2, lcm(n, A046665(n+1))]+1` -/
def P17533208295333791047.Spec : Prop :=
  ∀ n, (P17533208295333791047.a n : ℤ) = A143958 (n + 1)

theorem P17533208295333791047.correct : P17533208295333791047.Spec := by
  intro n
  simp only [A143958, Nat.add_sub_cancel]

end A143958

/-! ## A143958.P5193668985812111008

`A324857(A324849(n+1))+A324832(A324886(n+4))`
-/

namespace A143958.P5193668985812111008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324857 (A324849 (n + 1)).toNat + A324832 (A324886 (n + 4)).toNat

end

end A143958.P5193668985812111008

namespace A143958

/-- `A324857(A324849(n+1))+A324832(A324886(n+4))` -/
def P5193668985812111008.Spec : Prop :=
  ∀ n, P5193668985812111008.a n = A143958 (n + 1)

end A143958

/-! ## A143958.P18396661029659103904

`A181569(lt[A240831(n+2), A001221(n+1)])`
-/

namespace A143958.P18396661029659103904
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240831 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181569 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A143958.P18396661029659103904

namespace A143958

/-- `A181569(lt[A240831(n+2), A001221(n+1)])` -/
def P18396661029659103904.Spec : Prop :=
  ∀ n, P18396661029659103904.a n = A143958 (n + 1)

end A143958

/-!
# A143959: Final digit of n^(n+1)-(n+1)^n for n>2.

The programs for A143959, there is no canonical definition to state claims against.
-/

/-! ## A143959.P2789505900073897746

`Δ[A145328(n+2)]%10`
-/

namespace A143959.P2789505900073897746
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145328 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) 10

end

end A143959.P2789505900073897746

/-!
# A143960: a(n) = the n-th positive integer with exactly n zeros and n ones in its binary representation.

The programs for A143960, the canonical program `A143960.P11326528955184198405` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A143960 has offset 1).

The definition of A143960 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A143960.P16738420408832373276

`ogf((2-4x-4x^2)/(1-7x+14x^2-8x^3))`
-/

namespace A143960.P16738420408832373276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -4, -4] [1, -7, 14, -8] n

end

end A143960.P16738420408832373276

namespace A143960

/-- `ogf((2-4x-4x^2)/(1-7x+14x^2-8x^3))` -/
def P16738420408832373276.Spec : Prop :=
  ∀ n, P16738420408832373276.a n = A143960 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P16738420408832373276.correct : P16738420408832373276.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A143960, Nat.add_sub_cancel, A143960.P16738420408832373276.a, A143960.P11326528955184198405.a, A099393, A099393.P9893508864860866410.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [2, -4, -4] [1, -7, 14, -8] [1] [1, -7, 14, -8] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      try simp only [add_assoc, Nat.reduceAdd]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A143960

/-! ## A143960.P14583902861892122626

`4^(n+1)/2+2^(n+1)-2`
-/

namespace A143960.P14583902861892122626
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 ^ (n + 1) : ℚ) / 2 + (2 ^ (n + 1) : ℚ) - 2

end

end A143960.P14583902861892122626

namespace A143960

/-- `4^(n+1)/2+2^(n+1)-2` -/
def P14583902861892122626.Spec : Prop :=
  ∀ n, P14583902861892122626.a n = (A143960 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P14583902861892122626.correct : P14583902861892122626.Spec := by
  intro n
  simp only [A143960, Nat.add_sub_cancel, A143960.P14583902861892122626.a, A143960.P11326528955184198405.a, A099393, A099393.P9893508864860866410.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A143960

/-! ## A143960.P11326528955184198405

`2*A099393(n)`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A143960

/-- `2*A099393(n)` -/
def P11326528955184198405.Spec : Prop :=
  ∀ n, P11326528955184198405.a n = A143960 (n + 1)

theorem P11326528955184198405.correct : P11326528955184198405.Spec := by
  intro n
  simp only [A143960, Nat.add_sub_cancel]

end A143960

/-! ## A143960.P9094053018053139635

`∑[ogf((2-4x-4x^2)/(1-6x+8x^2))]`
-/

namespace A143960.P9094053018053139635
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -4, -4] [1, -6, 8] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143960.P9094053018053139635

namespace A143960

/-- `∑[ogf((2-4x-4x^2)/(1-6x+8x^2))]` -/
def P9094053018053139635.Spec : Prop :=
  ∀ n, P9094053018053139635.a n = A143960 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9094053018053139635.correct : P9094053018053139635.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A143960] [A143960.P9094053018053139635.f1, A143960.P9094053018053139635.a, A143960.P11326528955184198405.a] [A099393, A099393.P9893508864860866410.a]

end A143960

/-! ## A143960.P7399373457750063406

`4*C(2^n+1, 2)-2`
-/

namespace A143960.P7399373457750063406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 * Nat.choose (2 ^ n + 1) 2 : ℤ) - 2

end

end A143960.P7399373457750063406

namespace A143960

/-- `4*C(2^n+1, 2)-2` -/
def P7399373457750063406.Spec : Prop :=
  ∀ n, P7399373457750063406.a n = A143960 (n + 1)

end A143960

/-! ## A143960.P3570293581636753598

`lcm(2, 2^n-1+4^n)`
-/

namespace A143960.P3570293581636753598
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 2 ((2 ^ n : ℤ) - 1 + (4 ^ n : ℤ))

end

end A143960.P3570293581636753598

namespace A143960

/-- `lcm(2, 2^n-1+4^n)` -/
def P3570293581636753598.Spec : Prop :=
  ∀ n, (P3570293581636753598.a n : ℤ) = A143960 (n + 1)

end A143960

/-! ## A143960.P14823445374147103944

`xor(1, ∑[2^n]+2*4^n)`
-/

namespace A143960.P14823445374147103944
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (∑ j ∈ Finset.range (n + 1), f1 j + 2 * 4 ^ n)

end

end A143960.P14823445374147103944

namespace A143960

/-- `xor(1, ∑[2^n]+2*4^n)` -/
def P14823445374147103944.Spec : Prop :=
  ∀ n, (P14823445374147103944.a n : ℤ) = A143960 (n + 1)

end A143960

/-! ## A143960.P18400828907227528738

`4^n+2*(a(n-1)+1)` with `a(0)=2`
-/

namespace A143960.P18400828907227528738
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  4 ^ n + 2 * (a (n - 1) + 1)

end

end A143960.P18400828907227528738

namespace A143960

/-- `4^n+2*(a(n-1)+1)` -/
def P18400828907227528738.Spec : Prop :=
  ∀ n, (P18400828907227528738.a n : ℤ) = A143960 (n + 1)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P18400828907227528738.correct : P18400828907227528738.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A143960, Nat.add_sub_cancel, A143960.P18400828907227528738.a, A143960.P11326528955184198405.a, A099393, A099393.P9893508864860866410.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A143960, Nat.add_sub_cancel, A143960.P18400828907227528738.a, A143960.P11326528955184198405.a, A099393, A099393.P9893508864860866410.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A143960

/-! ## A143960.P2249308871971224728

`A159230(2*(n+1))`
-/

namespace A143960.P2249308871971224728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159230 (2 * (n + 1))

end

end A143960.P2249308871971224728

namespace A143960

/-- `A159230(2*(n+1))` -/
def P2249308871971224728.Spec : Prop :=
  ∀ n, P2249308871971224728.a n = A143960 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2249308871971224728.correct : P2249308871971224728.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A143960] [A143960.P2249308871971224728.a, A143960.P11326528955184198405.a] [A099393, A099393.P9893508864860866410.a, A159230, A159230.P18005695147735434891.a]

end A143960

/-! ## A143960.P8564713884083720623

`2*(A161168(n)-1)`
-/

namespace A143960.P8564713884083720623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A161168 n - 1)

end

end A143960.P8564713884083720623

namespace A143960

/-- `2*(A161168(n)-1)` -/
def P8564713884083720623.Spec : Prop :=
  ∀ n, P8564713884083720623.a n = A143960 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8564713884083720623.correct : P8564713884083720623.Spec := by
  intro n
  simp only [A143960, Nat.add_sub_cancel, A143960.P8564713884083720623.a, A143960.P11326528955184198405.a, A099393, A099393.P9893508864860866410.a, A161168, A161168.P10156154460995207162.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A143960

/-! ## A143960.P13005304467261351884

`2*(A001576(n)-2)`
-/

namespace A143960.P13005304467261351884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A001576 n - 2)

end

end A143960.P13005304467261351884

namespace A143960

/-- `2*(A001576(n)-2)` -/
def P13005304467261351884.Spec : Prop :=
  ∀ n, P13005304467261351884.a n = A143960 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13005304467261351884.correct : P13005304467261351884.Spec := by
  intro n
  simp only [A143960, Nat.add_sub_cancel, A143960.P13005304467261351884.a, A143960.P11326528955184198405.a, A001576, A001576.P9239399266946801083.a, A099393, A099393.P9893508864860866410.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A143960

/-! ## A143960.P14263465162975812714

`2*(A170938(n)-3)`
-/

namespace A143960.P14263465162975812714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A170938 n - 3)

end

end A143960.P14263465162975812714

namespace A143960

/-- `2*(A170938(n)-3)` -/
def P14263465162975812714.Spec : Prop :=
  ∀ n, P14263465162975812714.a n = A143960 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14263465162975812714.correct : P14263465162975812714.Spec := by
  intro n
  simp only [A143960, Nat.add_sub_cancel, A143960.P14263465162975812714.a, A143960.P11326528955184198405.a, A099393, A099393.P9893508864860866410.a, A170938, A170938.P7990225522369854519.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A143960

/-! ## A143960.P8970142097725109117

`2*A056326(2*(n+1))`
-/

namespace A143960.P8970142097725109117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A056326 (2 * (n + 1))

end

end A143960.P8970142097725109117

namespace A143960

/-- `2*A056326(2*(n+1))` -/
def P8970142097725109117.Spec : Prop :=
  ∀ n, P8970142097725109117.a n = A143960 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8970142097725109117.correct : P8970142097725109117.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A143960] [A143960.P8970142097725109117.a, A143960.P11326528955184198405.a] [A056326, A056326.P13285734018320765165.a, A099393, A099393.P9893508864860866410.a, A005418, A005418.P8346751238457652040.a]

end A143960

/-! ## A143960.P16987227382700358184

`(A093069(n+1)-3)/2`
-/

namespace A143960.P16987227382700358184
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A093069 (n + 1) - 3 : ℚ) / 2

end

end A143960.P16987227382700358184

namespace A143960

/-- `(A093069(n+1)-3)/2` -/
def P16987227382700358184.Spec : Prop :=
  ∀ n, P16987227382700358184.a n = (A143960 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16987227382700358184.correct : P16987227382700358184.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A143960] [A143960.P16987227382700358184.a, A143960.P11326528955184198405.a] [A093069, A093069.P8433086382736987600.a, A099393, A099393.P9893508864860866410.a]

end A143960

/-! ## A143960.P12217152833340032213

`A093069(n+1)%A085601(n)`
-/

namespace A143960.P12217152833340032213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A093069 (n + 1)) (A085601 n)

end

end A143960.P12217152833340032213

namespace A143960

/-- `A093069(n+1)%A085601(n)` -/
def P12217152833340032213.Spec : Prop :=
  ∀ n, P12217152833340032213.a n = A143960 (n + 1)

end A143960

/-!
# A143961: Binomial transform of A010054 (characteristic function of triangular numbers).

The programs for A143961, the canonical program `A143961.P13407885430140575140` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A143961 has offset 0).

The definition of A143961 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A143961.P13407885430140575140

`∑{#}[n, C(n, #)*A010054(#)]`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A143961

/-- `∑{#}[n, C(n, #)*A010054(#)]` -/
def P13407885430140575140.Spec : Prop :=
  ∀ n, P13407885430140575140.a n = A143961 n

theorem P13407885430140575140.correct : P13407885430140575140.Spec := by
  intro n
  simp only [A143961]

end A143961

/-! ## A143961.P14286039182301014606

`∑[A280352(round(acot(n)+n))]`
-/

namespace A143961.P14286039182301014606
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280352 (SequenceMachineLib.roundAway (SequenceMachineLib.acot (n : ℝ) + (n : ℝ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143961.P14286039182301014606

namespace A143961

/-- `∑[A280352(round(acot(n)+n))]` -/
def P14286039182301014606.Spec : Prop :=
  ∀ n, P14286039182301014606.a n = A143961 n

end A143961

/-! ## A143961.P15317529085698009821

`A280352(n)+a(n-1)` with `a(0)=1`
-/

namespace A143961.P15317529085698009821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A280352 n + a (n - 1)

end

end A143961.P15317529085698009821

namespace A143961

/-- `A280352(n)+a(n-1)` -/
def P15317529085698009821.Spec : Prop :=
  ∀ n, P15317529085698009821.a n = A143961 n

/-- Found by the tactic `recursion_induction_references`. -/
theorem P15317529085698009821.correct : P15317529085698009821.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A143961, Nat.add_sub_cancel, A143961.P15317529085698009821.a, A143961.P13407885430140575140.f1, A143961.P13407885430140575140.a, A010054, A010054.P18347828677204923252.a, A280352, A280352.P9525717133444601184.f1, A280352.P9525717133444601184.a, A005369, A005369.P10796159359873341658.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A143961, Nat.add_sub_cancel, A143961.P15317529085698009821.a, A143961.P13407885430140575140.f1, A143961.P13407885430140575140.a, A010054, A010054.P18347828677204923252.a, A280352, A280352.P9525717133444601184.f1, A280352.P9525717133444601184.a, A005369, A005369.P10796159359873341658.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A143961

/-! ## A143961.P4156815319767012463

`∑[A280352(abs(1-n)+1)]`
-/

namespace A143961.P4156815319767012463
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280352 (|1 - (n : ℤ)| + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143961.P4156815319767012463

namespace A143961

/-- `∑[A280352(abs(1-n)+1)]` -/
def P4156815319767012463.Spec : Prop :=
  ∀ n, P4156815319767012463.a n = A143961 n

end A143961

/-! ## A143961.P7169247283311389474

`∑[A280352(n+1)]+1-A280352(n+1)`
-/

namespace A143961.P7169247283311389474
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280352 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (1 - A280352 (n + 1))

end

end A143961.P7169247283311389474

namespace A143961

/-- `∑[A280352(n+1)]+1-A280352(n+1)` -/
def P7169247283311389474.Spec : Prop :=
  ∀ n, P7169247283311389474.a n = A143961 n

end A143961

/-! ## A143961.P3242794780072376399

`∑{#}[n, C(n, C(#+1, 2))]`
-/

namespace A143961.P3242794780072376399
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose n (Nat.choose (k + 1) 2)

end

end A143961.P3242794780072376399

namespace A143961

/-- `∑{#}[n, C(n, C(#+1, 2))]` -/
def P3242794780072376399.Spec : Prop :=
  ∀ n, (P3242794780072376399.a n : ℤ) = A143961 n

end A143961

/-!
# A143962: Binomial transform of A066247 (characteristic function of composite numbers).

The programs for A143962, the canonical program `A143962.P13131213276927759563` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A143962 has offset 0).

The definition of A143962 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A066247, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A143962.P13131213276927759563

`∑{#}[n-4, C(n, #+4)*A066247(#+4)]`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A143962

/-- `∑{#}[n-4, C(n, #+4)*A066247(#+4)]` -/
def P13131213276927759563.Spec : Prop :=
  ∀ n, P13131213276927759563.a n = A143962 n

theorem P13131213276927759563.correct : P13131213276927759563.Spec := by
  intro n
  simp only [A143962]

end A143962

/-! ## A143962.P13504375990730402917

`A000295(n)-A121497(n)`
-/

namespace A143962.P13504375990730402917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000295 n - A121497 n

end

end A143962.P13504375990730402917

namespace A143962

/-- `A000295(n)-A121497(n)` -/
def P13504375990730402917.Spec : Prop :=
  ∀ n, P13504375990730402917.a n = A143962 n

end A143962

/-! ## A143962.P9862291162222637461

`A000225(n)-(A121497(n)+n)`
-/

namespace A143962.P9862291162222637461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 n - (A121497 n + (n : ℤ))

end

end A143962.P9862291162222637461

namespace A143962

/-- `A000225(n)-(A121497(n)+n)` -/
def P9862291162222637461.Spec : Prop :=
  ∀ n, P9862291162222637461.a n = A143962 n

end A143962

/-! ## A143962.P17017954934508815370

`A000079(n)-(A121497(n)+1+n)`
-/

namespace A143962.P17017954934508815370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n - (A121497 n + 1 + (n : ℤ))

end

end A143962.P17017954934508815370

namespace A143962

/-- `A000079(n)-(A121497(n)+1+n)` -/
def P17017954934508815370.Spec : Prop :=
  ∀ n, P17017954934508815370.a n = A143962 n

end A143962

/-! ## A143962.P16577714025419058326

`A000295(n)-∑[A052467(A028310(n))]`
-/

namespace A143962.P16577714025419058326
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052467 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000295 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143962.P16577714025419058326

namespace A143962

/-- `A000295(n)-∑[A052467(A028310(n))]` -/
def P16577714025419058326.Spec : Prop :=
  ∀ n, P16577714025419058326.a n = A143962 n

end A143962

/-! ## A143962.P10240416628627652458

`A052467(n+1)+A000295(n)-∑[A052467(n+1)]`
-/

namespace A143962.P10240416628627652458
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052467 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052467 (n + 1) + (A000295 n - ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A143962.P10240416628627652458

namespace A143962

/-- `A052467(n+1)+A000295(n)-∑[A052467(n+1)]` -/
def P10240416628627652458.Spec : Prop :=
  ∀ n, P10240416628627652458.a n = A143962 n

end A143962

/-! ## A143962.P10539951561448061404

`Δ[A002662(n)]-A121497(n)`
-/

namespace A143962.P10539951561448061404
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002662 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A121497 n

end

end A143962.P10539951561448061404

namespace A143962

/-- `Δ[A002662(n)]-A121497(n)` -/
def P10539951561448061404.Spec : Prop :=
  ∀ n, P10539951561448061404.a n = A143962 n

end A143962

/-!
# A143963: Binomial transform of A012245 (characteristic function of factorial numbers).

The programs for A143963, the canonical program `A143963.P16800642225563133069` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A143963 has offset 0).

The definition of A143963 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A012245, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A143963.P16800642225563133069

`∑{#}[n-1, C(n, #+1)*A012245(#+1)]`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A143963

/-- `∑{#}[n-1, C(n, #+1)*A012245(#+1)]` -/
def P16800642225563133069.Spec : Prop :=
  ∀ n, P16800642225563133069.a n = A143963 n

theorem P16800642225563133069.correct : P16800642225563133069.Spec := by
  intro n
  simp only [A143963]

end A143963

/-! ## A143963.P5472196725054382707

`∑{#}[n, C(n, #)*A316341(#)]`
-/

namespace A143963.P5472196725054382707
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A316341 k

end

end A143963.P5472196725054382707

namespace A143963

/-- `∑{#}[n, C(n, #)*A316341(#)]` -/
def P5472196725054382707.Spec : Prop :=
  ∀ n, P5472196725054382707.a n = A143963 n

end A143963

/-! ## A143963.P11776247133692546213

`∑{#}[floor(n/2), C(n, (#+1)!)]`
-/

namespace A143963.P11776247133692546213
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose n (Nat.factorial (k + 1))

end

end A143963.P11776247133692546213

namespace A143963

/-- `∑{#}[floor(n/2), C(n, (#+1)!)]` -/
def P11776247133692546213.Spec : Prop :=
  ∀ n, (P11776247133692546213.a n : ℤ) = A143963 n

end A143963

/-! ## A143963.P14409469490864954561

`∑[n]+A000579(n)%A153913(n)`
-/

namespace A143963.P14409469490864954561
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + Int.tmod (A000579 n) (A153913 n)

end

end A143963.P14409469490864954561

namespace A143963

/-- `∑[n]+A000579(n)%A153913(n)` -/
def P14409469490864954561.Spec : Prop :=
  ∀ n, P14409469490864954561.a n = A143963 n

end A143963

/-! ## A143963.P4487701029953740864

`A000579(n)+A000217(n)%A141733(n+1)`
-/

namespace A143963.P4487701029953740864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000579 n + Int.tmod (A000217 n) (A141733 (n + 1))

end

end A143963.P4487701029953740864

namespace A143963

/-- `A000579(n)+A000217(n)%A141733(n+1)` -/
def P4487701029953740864.Spec : Prop :=
  ∀ n, P4487701029953740864.a n = A143963 n

end A143963

/-!
# A143964: Sequence representing valid nontrivial 1-dimensional Hashi (a.k.a. Bridges or Hashiwokakero) puzzle orientations.

The programs for A143964, there is no canonical definition to state claims against.
-/

/-! ## A143964.P15118661030103691954

`11*A000196(A007089(n)²)`
-/

namespace A143964.P15118661030103691954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  11 * A000196 (A007089 n ^ 2).toNat

end

end A143964.P15118661030103691954

/-! ## A143964.P13810251298738896104

`11*A007089(A227549(n+1))`
-/

namespace A143964.P13810251298738896104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  11 * A007089 (A227549 (n + 1)).toNat

end

end A143964.P13810251298738896104

/-! ## A143964.P3315861477210757518

`11*A007089(n)%A132606(n+1)`
-/

namespace A143964.P3315861477210757518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  11 * Int.tmod (A007089 n) (A132606 (n + 1))

end

end A143964.P3315861477210757518

/-! ## A143964.P18194413931620399159

`A008593(C(A007089(n), 1-∑{digits}[n, #]+n))`
-/

namespace A143964.P18194413931620399159
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008593 (Nat.choose (A007089 n).toNat (1 - ((((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => x).sum : ℕ) : ℤ) + (n : ℤ)).toNat)

end

end A143964.P18194413931620399159

/-! ## A143964.P12991294828195716645

`11*A159952(n+1)%A169954(3*n+1)`
-/

namespace A143964.P12991294828195716645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  11 * Int.tmod (A159952 (n + 1)) (A169954 (3 * n + 1))

end

end A143964.P12991294828195716645

/-!
# A143965: Factorial eigentriangle: A119502 * (A051295 *0^(n-k)); 0 <= k <= n.

The programs for A143965, there is no canonical definition to state claims against.
-/

/-! ## A143965.P9294735134013754506

`A051295(A002262(n))*A119502(n)`
-/

namespace A143965.P9294735134013754506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051295 (A002262 n).toNat * A119502 n

end

end A143965.P9294735134013754506

/-! ## A143965.P18336576383240469041

`A119502(n)*A134379(A112367(n))`
-/

namespace A143965.P18336576383240469041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119502 n * A134379 (A112367 n).toNat

end

end A143965.P18336576383240469041

/-! ## A143965.P15521009733035558199

`∏{e}[A099884(n), #!]*A051295(A002262(n))`
-/

namespace A143965.P15521009733035558199
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099884 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorial (Nat.factorization (f1 n).natAbs p) : ℕ) : ℤ) * A051295 (A002262 n).toNat

end

end A143965.P15521009733035558199

/-! ## A143965.P9257037281935970927

`∏{e}[A130321(n), #!]*A051295(A002262(n))`
-/

namespace A143965.P9257037281935970927
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130321 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorial (Nat.factorization (f1 n).natAbs p) : ℕ) : ℤ) * A051295 (A002262 n).toNat

end

end A143965.P9257037281935970927

/-! ## A143965.P11872184776470259679

`A051295(A002262(n))/A007318(n)*A094587(n)`
-/

namespace A143965.P11872184776470259679
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A051295 (A002262 n).toNat : ℚ) / (A007318 n : ℚ) * (A094587 n : ℚ)

end

end A143965.P11872184776470259679

/-!
# A143966: Eigentriangle with row sums = A001333 starting (1, 3, 7, 17, 41, 99, ...).

The programs for A143966, there is no canonical definition to state claims against.
-/

/-! ## A143966.P6337163383232271797

`Δ[A001614(n+1)]*A001333(A002262(n))`
-/

namespace A143966.P6337163383232271797
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001614 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A001333 (A002262 n).toNat

end

end A143966.P6337163383232271797

/-! ## A143966.P1173788258529417684

`A000034(A083140(n+2))*A001333(A002262(n))`
-/

namespace A143966.P1173788258529417684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 (A083140 (n + 2)).toNat * A001333 (A002262 n).toNat

end

end A143966.P1173788258529417684

/-! ## A143966.P12551302270064782968

`A001333(A002262(n))*A020639(A038303(n))`
-/

namespace A143966.P12551302270064782968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001333 (A002262 n).toNat * A020639 (A038303 n).toNat

end

end A143966.P12551302270064782968

/-! ## A143966.P14544764294607740615

`A007947(A152227(n+1)^4)`
-/

namespace A143966.P14544764294607740615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (A152227 (n + 1) ^ 4).toNat

end

end A143966.P14544764294607740615

/-!
# A143967: Numbers containing only digits 3 or 7 in decimal representation.

The programs for A143967, the canonical program `A143967.P6406627036648182301` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A143967 has offset 1).

The definition of A143967 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A143967.P6406627036648182301

`A032822(n+1)+A032810(n+1)`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A143967

/-- `A032822(n+1)+A032810(n+1)` -/
def P6406627036648182301.Spec : Prop :=
  ∀ n, P6406627036648182301.a n = A143967 (n + 1)

theorem P6406627036648182301.correct : P6406627036648182301.Spec := by
  intro n
  simp only [A143967, Nat.add_sub_cancel]

end A143967

/-! ## A143967.P1333433158513564136

`A072961(n+1)+A007931(n+1)`
-/

namespace A143967.P1333433158513564136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072961 (n + 1) + A007931 (n + 1)

end

end A143967.P1333433158513564136

namespace A143967

/-- `A072961(n+1)+A007931(n+1)` -/
def P1333433158513564136.Spec : Prop :=
  ∀ n, P1333433158513564136.a n = A143967 (n + 1)

end A143967

/-! ## A143967.P15788033783736453745

`A284920(1+n)+A032917(n+1)`
-/

namespace A143967.P15788033783736453745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284920 (1 + n) + A032917 (n + 1)

end

end A143967.P15788033783736453745

namespace A143967

/-- `A284920(1+n)+A032917(n+1)` -/
def P15788033783736453745.Spec : Prop :=
  ∀ n, P15788033783736453745.a n = A143967 (n + 1)

end A143967

/-! ## A143967.P5412589638198428716

`A284632(n+1)+A256077(n+1)`
-/

namespace A143967.P5412589638198428716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284632 (n + 1) + A256077 (n + 1)

end

end A143967.P5412589638198428716

namespace A143967

/-- `A284632(n+1)+A256077(n+1)` -/
def P5412589638198428716.Spec : Prop :=
  ∀ n, P5412589638198428716.a n = A143967 (n + 1)

end A143967

/-! ## A143967.P7910016370698267335

`A284973(n+1)-A007931(n+1)`
-/

namespace A143967.P7910016370698267335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284973 (n + 1) - A007931 (n + 1)

end

end A143967.P7910016370698267335

namespace A143967

/-- `A284973(n+1)-A007931(n+1)` -/
def P7910016370698267335.Spec : Prop :=
  ∀ n, P7910016370698267335.a n = A143967 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7910016370698267335.correct : P7910016370698267335.Spec := by
  intro n
  simp only [A143967, Nat.add_sub_cancel, A143967.P7910016370698267335.a, A143967.P6406627036648182301.a, A007931, A007931.P11150484303351267694.a, A032810, A032810.P1971984483397515625.a, A032822, A032822.P12745688592124505838.a, A284973, A284973.P12250254518392136044.a, A000523, A000523.P3314682526375882520.a, A002275, A002275.P11331712682657475845.a, A256077, A256077.P10462771814391243740.a, A276037, A276037.P5174679337069307622.a, A284921, A284921.P2849752813632733205.a, A284963, A284963.P4374081168494453790.a, A276039, A276039.P8919672290101557242.f1, A276039.P8919672290101557242.a, A284293, A284293.P8749601508240608206.f1, A284293.P8749601508240608206.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A143967

/-! ## A143967.P12251278216696682953

`A284972(n+1)-A256077(n+1)`
-/

namespace A143967.P12251278216696682953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284972 (n + 1) - A256077 (n + 1)

end

end A143967.P12251278216696682953

namespace A143967

/-- `A284972(n+1)-A256077(n+1)` -/
def P12251278216696682953.Spec : Prop :=
  ∀ n, P12251278216696682953.a n = A143967 (n + 1)

end A143967

/-! ## A143967.P774641028396478205

`A032917(n+1)+2*A007931(n+1)`
-/

namespace A143967.P774641028396478205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032917 (n + 1) + 2 * A007931 (n + 1)

end

end A143967.P774641028396478205

namespace A143967

/-- `A032917(n+1)+2*A007931(n+1)` -/
def P774641028396478205.Spec : Prop :=
  ∀ n, P774641028396478205.a n = A143967 (n + 1)

end A143967

/-! ## A143967.P2057670663326686563

`A256077(n+1)+2*A032917(n+1)`
-/

namespace A143967.P2057670663326686563
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256077 (n + 1) + 2 * A032917 (n + 1)

end

end A143967.P2057670663326686563

namespace A143967

/-- `A256077(n+1)+2*A032917(n+1)` -/
def P2057670663326686563.Spec : Prop :=
  ∀ n, P2057670663326686563.a n = A143967 (n + 1)

end A143967

/-! ## A143967.P15502982574728029682

`A276037(n+1)+2*A256077(n+1)`
-/

namespace A143967.P15502982574728029682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276037 (n + 1) + 2 * A256077 (n + 1)

end

end A143967.P15502982574728029682

namespace A143967

/-- `A276037(n+1)+2*A256077(n+1)` -/
def P15502982574728029682.Spec : Prop :=
  ∀ n, P15502982574728029682.a n = A143967 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15502982574728029682.correct : P15502982574728029682.Spec := by
  intro n
  simp only [A143967, Nat.add_sub_cancel, A143967.P15502982574728029682.a, A143967.P6406627036648182301.a, A032810, A032810.P1971984483397515625.a, A032822, A032822.P12745688592124505838.a, A256077, A256077.P10462771814391243740.a, A276037, A276037.P5174679337069307622.a, A000523, A000523.P3314682526375882520.a, A002275, A002275.P11331712682657475845.a, A007931, A007931.P11150484303351267694.a, A276039, A276039.P8919672290101557242.f1, A276039.P8919672290101557242.a, A284293, A284293.P8749601508240608206.f1, A284293.P8749601508240608206.a, A284963, A284963.P4374081168494453790.a, A284921, A284921.P2849752813632733205.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A143967

/-! ## A143967.P18386848467125127614

`2*A072961(n+1)-A032917(n+1)`
-/

namespace A143967.P18386848467125127614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A072961 (n + 1) - A032917 (n + 1)

end

end A143967.P18386848467125127614

namespace A143967

/-- `2*A072961(n+1)-A032917(n+1)` -/
def P18386848467125127614.Spec : Prop :=
  ∀ n, P18386848467125127614.a n = A143967 (n + 1)

end A143967

/-! ## A143967.P672173540031994071

`A032822(n+1)+A284634(n+1)/2`
-/

namespace A143967.P672173540031994071
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A032822 (n + 1) : ℚ) + (A284634 (n + 1) : ℚ) / 2

end

end A143967.P672173540031994071

namespace A143967

/-- `A032822(n+1)+A284634(n+1)/2` -/
def P672173540031994071.Spec : Prop :=
  ∀ n, P672173540031994071.a n = (A143967 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P672173540031994071.correct : P672173540031994071.Spec := by
  intro n
  simp only [A143967, Nat.add_sub_cancel, A143967.P672173540031994071.a, A143967.P6406627036648182301.a, A032810, A032810.P1971984483397515625.a, A032822, A032822.P12745688592124505838.a, A284634, A284634.P16072127322819909131.a, A000523, A000523.P3314682526375882520.a, A002275, A002275.P11331712682657475845.a, A007931, A007931.P11150484303351267694.a, A284963, A284963.P4374081168494453790.a, A256077, A256077.P10462771814391243740.a, A276037, A276037.P5174679337069307622.a, A284921, A284921.P2849752813632733205.a, A276039, A276039.P8919672290101557242.f1, A276039.P8919672290101557242.a, A284293, A284293.P8749601508240608206.f1, A284293.P8749601508240608206.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A143967

/-! ## A143967.P3185436987320714041

`A032810(n+1)+A284922(n+1)/2`
-/

namespace A143967.P3185436987320714041
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A032810 (n + 1) : ℚ) + (A284922 (n + 1) : ℚ) / 2

end

end A143967.P3185436987320714041

namespace A143967

/-- `A032810(n+1)+A284922(n+1)/2` -/
def P3185436987320714041.Spec : Prop :=
  ∀ n, P3185436987320714041.a n = (A143967 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P3185436987320714041.correct : P3185436987320714041.Spec := by
  intro n
  simp only [A143967, Nat.add_sub_cancel, A143967.P3185436987320714041.a, A143967.P6406627036648182301.a, A032810, A032810.P1971984483397515625.a, A032822, A032822.P12745688592124505838.a, A284922, A284922.P6374179468275640823.a, A000523, A000523.P3314682526375882520.a, A002275, A002275.P11331712682657475845.a, A007931, A007931.P11150484303351267694.a, A284963, A284963.P4374081168494453790.a, A256077, A256077.P10462771814391243740.a, A276037, A276037.P5174679337069307622.a, A284921, A284921.P2849752813632733205.a, A276039, A276039.P8919672290101557242.f1, A276039.P8919672290101557242.a, A284293, A284293.P8749601508240608206.f1, A284293.P8749601508240608206.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A143967

/-! ## A143967.P2709523432315299548

`A032917(n+1)+A284972(n+1)/2`
-/

namespace A143967.P2709523432315299548
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A032917 (n + 1) : ℚ) + (A284972 (n + 1) : ℚ) / 2

end

end A143967.P2709523432315299548

namespace A143967

/-- `A032917(n+1)+A284972(n+1)/2` -/
def P2709523432315299548.Spec : Prop :=
  ∀ n, P2709523432315299548.a n = (A143967 (n + 1) : ℚ)

end A143967

/-! ## A143967.P10646438660794117261

`A072961(n+1)+A284920(n+1)/2`
-/

namespace A143967.P10646438660794117261
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A072961 (n + 1) : ℚ) + (A284920 (n + 1) : ℚ) / 2

end

end A143967.P10646438660794117261

namespace A143967

/-- `A072961(n+1)+A284920(n+1)/2` -/
def P10646438660794117261.Spec : Prop :=
  ∀ n, P10646438660794117261.a n = (A143967 (n + 1) : ℚ)

end A143967

/-! ## A143967.P897278061928328414

`(A284973(n+1)+A072961(n+1))/2`
-/

namespace A143967.P897278061928328414
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A284973 (n + 1) + A072961 (n + 1) : ℚ) / 2

end

end A143967.P897278061928328414

namespace A143967

/-- `(A284973(n+1)+A072961(n+1))/2` -/
def P897278061928328414.Spec : Prop :=
  ∀ n, P897278061928328414.a n = (A143967 (n + 1) : ℚ)

end A143967

/-! ## A143967.P5923538832802002924

`A284382(n+1)-2*A256077(n+1)`
-/

namespace A143967.P5923538832802002924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284382 (n + 1) - 2 * A256077 (n + 1)

end

end A143967.P5923538832802002924

namespace A143967

/-- `A284382(n+1)-2*A256077(n+1)` -/
def P5923538832802002924.Spec : Prop :=
  ∀ n, P5923538832802002924.a n = A143967 (n + 1)

end A143967

/-! ## A143967.P3656062728581789822

`2*A284920(n+1)-A256077(n+1)`
-/

namespace A143967.P3656062728581789822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A284920 (n + 1) - A256077 (n + 1)

end

end A143967.P3656062728581789822

namespace A143967

/-- `2*A284920(n+1)-A256077(n+1)` -/
def P3656062728581789822.Spec : Prop :=
  ∀ n, P3656062728581789822.a n = A143967 (n + 1)

end A143967

/-! ## A143967.P4853948026882516751

`(A284380(n+1)+A276039(n+1))/2`
-/

namespace A143967.P4853948026882516751
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A284380 (n + 1) + A276039 (n + 1) : ℚ) / 2

end

end A143967.P4853948026882516751

namespace A143967

/-- `(A284380(n+1)+A276039(n+1))/2` -/
def P4853948026882516751.Spec : Prop :=
  ∀ n, P4853948026882516751.a n = (A143967 (n + 1) : ℚ)

end A143967

/-! ## A143967.P449703958071077590

`(A284382(n+1)+A276037(n+1))/2`
-/

namespace A143967.P449703958071077590
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A284382 (n + 1) + A276037 (n + 1) : ℚ) / 2

end

end A143967.P449703958071077590

namespace A143967

/-- `(A284382(n+1)+A276037(n+1))/2` -/
def P449703958071077590.Spec : Prop :=
  ∀ n, P449703958071077590.a n = (A143967 (n + 1) : ℚ)

end A143967

/-! ## A143967.P13785490017771288575

`2*A284632(n+1)-A276037(n+1)`
-/

namespace A143967.P13785490017771288575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A284632 (n + 1) - A276037 (n + 1)

end

end A143967.P13785490017771288575

namespace A143967

/-- `2*A284632(n+1)-A276037(n+1)` -/
def P13785490017771288575.Spec : Prop :=
  ∀ n, P13785490017771288575.a n = A143967 (n + 1)

end A143967

/-!
# A143968: Denominators of numbers with g.f. exp(1-(1-x)^(1/2)).

The programs for A143968, there is no canonical definition to state claims against.
-/

/-! ## A143968.P17225350785093314922

`A028310(2*n)*A381845(A028310(n))`
-/

namespace A143968.P17225350785093314922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (2 * n) * A381845 (A028310 n).toNat

end

end A143968.P17225350785093314922

/-! ## A143968.P2822328636884072914

`lcm(n!, A144526(A087051(n)))`
-/

namespace A143968.P2822328636884072914
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (Nat.factorial n : ℤ) (A144526 (A087051 n).toNat)

end

end A143968.P2822328636884072914

/-! ## A143968.P12139644889686313102

`lcm(A087051(n)!, A144578(n))`
-/

namespace A143968.P12139644889686313102
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (Nat.factorial (A087051 n).toNat : ℤ) (A144578 n)

end

end A143968.P12139644889686313102

/-! ## A143968.P8386275669639322406

`lcm(A227549(n+1)!, A144526(n))`
-/

namespace A143968.P8386275669639322406
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (Nat.factorial (A227549 (n + 1)).toNat : ℤ) (A144526 n)

end

end A143968.P8386275669639322406

/-! ## A143968.P4734382307207210933

`A000165(n)/A001511(A041673(n))`
-/

namespace A143968.P4734382307207210933
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000165 n : ℚ) / (A001511 (A041673 n).toNat : ℚ)

end

end A143968.P4734382307207210933

/-!
# A143971: Triangle read by rows, (3n-2) subsequences decrescendo.

The programs for A143971, the canonical program `A143971.P15899734794144576316` is in `Seq.B000.C025`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A143971 has offset 1).

The definition of A143971 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A143971.P15899734794144576316

`3*row(n)-3*col(n)+1`

The canonical program, it is in `Seq.B000.C025`.
-/

namespace A143971

/-- `3*row(n)-3*col(n)+1` -/
def P15899734794144576316.Spec : Prop :=
  ∀ n, P15899734794144576316.a n = A143971 (n + 1)

theorem P15899734794144576316.correct : P15899734794144576316.Spec := by
  intro n
  simp only [A143971, Nat.add_sub_cancel]

end A143971

/-! ## A143971.P15291069492459524142

`lcm(3, 3+T(n-1,k))/3` with `a(0)=1`
-/

namespace A143971.P15291069492459524142
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (Int.lcm 3 (SequenceMachineLib.roundAway (3 + SequenceMachineLib.triUp a n)) : ℚ) / 3

end

end A143971.P15291069492459524142

namespace A143971

/-- `lcm(3, 3+T(n-1,k))/3` -/
def P15291069492459524142.Spec : Prop :=
  ∀ n, P15291069492459524142.a n = (A143971 (n + 1) : ℚ)

end A143971

/-! ## A143971.P12340100869011261687

`gcd(2+T(n-1,k), 3)+T(n-1,k)` with `a(0)=1`
-/

namespace A143971.P12340100869011261687
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.gcd (2 + SequenceMachineLib.triUp a n) 3 + SequenceMachineLib.triUp a n

end

end A143971.P12340100869011261687

namespace A143971

/-- `gcd(2+T(n-1,k), 3)+T(n-1,k)` -/
def P12340100869011261687.Spec : Prop :=
  ∀ n, (P12340100869011261687.a n : ℤ) = A143971 (n + 1)

end A143971

/-! ## A143971.P14434638992748216331

`1+3*(row(n)-col(n))`
-/

namespace A143971.P14434638992748216331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + 3 * ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ))

end

end A143971.P14434638992748216331

namespace A143971

/-- `1+3*(row(n)-col(n))` -/
def P14434638992748216331.Spec : Prop :=
  ∀ n, P14434638992748216331.a n = A143971 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P14434638992748216331.correct : P14434638992748216331.Spec := by
  intro n
  simp only [A143971, Nat.add_sub_cancel, A143971.P14434638992748216331.a, A143971.P15899734794144576316.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A143971

/-! ## A143971.P14342171082073350057

`1-3*(col(n)-row(n))`
-/

namespace A143971.P14342171082073350057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - 3 * ((SequenceMachineLib.triCol n : ℤ) - (SequenceMachineLib.triRow n : ℤ))

end

end A143971.P14342171082073350057

namespace A143971

/-- `1-3*(col(n)-row(n))` -/
def P14342171082073350057.Spec : Prop :=
  ∀ n, P14342171082073350057.a n = A143971 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P14342171082073350057.correct : P14342171082073350057.Spec := by
  intro n
  simp only [A143971, Nat.add_sub_cancel, A143971.P14342171082073350057.a, A143971.P15899734794144576316.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A143971

/-! ## A143971.P7693935338160107160

`(1-T(n-1,k-1))*(T(n-1,k)+2-T(n-1,k-1))+1` with `a(0)=1`
-/

namespace A143971.P7693935338160107160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (1 - SequenceMachineLib.triUpLeft a n) * (SequenceMachineLib.triUp a n + 2 - SequenceMachineLib.triUpLeft a n) + 1

end

end A143971.P7693935338160107160

namespace A143971

/-- `(1-T(n-1,k-1))*(T(n-1,k)+2-T(n-1,k-1))+1` -/
def P7693935338160107160.Spec : Prop :=
  ∀ n, P7693935338160107160.a n = A143971 (n + 1)

end A143971

/-! ## A143971.P5476162423329553750

`T(n-1,k)+2*(1-T(T(n-1,k+1), T(n-1,k)))+1` with `a(0)=1`
-/

namespace A143971.P5476162423329553750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp a n + 2 * (1 - SequenceMachineLib.triAt a (SequenceMachineLib.triUpRight a n) (SequenceMachineLib.triUp a n)) + 1

end

end A143971.P5476162423329553750

namespace A143971

/-- `T(n-1,k)+2*(1-T(T(n-1,k+1), T(n-1,k)))+1` -/
def P5476162423329553750.Spec : Prop :=
  ∀ n, P5476162423329553750.a n = A143971 (n + 1)

end A143971

/-! ## A143971.P3187045504821944741

`3*(C(comp[∑[n]]-n, 2)-n)-2`
-/

namespace A143971.P3187045504821944741
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * ((Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 : ℤ) - (n : ℤ)) - 2

end

end A143971.P3187045504821944741

namespace A143971

/-- `3*(C(comp[∑[n]]-n, 2)-n)-2` -/
def P3187045504821944741.Spec : Prop :=
  ∀ n, P3187045504821944741.a n = A143971 (n + 1)

end A143971

/-! ## A143971.P5729834011214646312

`floor(3*(∑[2*n]%(comp[∑[n]]+1)+1)/2)`
-/

namespace A143971.P5729834011214646312
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((3 * ((∑ j ∈ Finset.range (n + 1), f1 j) % (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n + 1) + 1) : ℕ) : ℚ) / 2⌋

end

end A143971.P5729834011214646312

namespace A143971

/-- `floor(3*(∑[2*n]%(comp[∑[n]]+1)+1)/2)` -/
def P5729834011214646312.Spec : Prop :=
  ∀ n, P5729834011214646312.a n = A143971 (n + 1)

end A143971

/-! ## A143971.P17893271156142272780

`row(n)-col(n)+row(n)-col(n)+1+row(n)-col(n)`
-/

namespace A143971.P17893271156142272780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1) + ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ))

end

end A143971.P17893271156142272780

namespace A143971

/-- `row(n)-col(n)+row(n)-col(n)+1+row(n)-col(n)` -/
def P17893271156142272780.Spec : Prop :=
  ∀ n, P17893271156142272780.a n = A143971 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P17893271156142272780.correct : P17893271156142272780.Spec := by
  intro n
  simp only [A143971, Nat.add_sub_cancel, A143971.P17893271156142272780.a, A143971.P15899734794144576316.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A143971

/-! ## A143971.P1986357405362305666

`3*(abs(C(round(sqrt(2*n+1))+1, 2)-n)-1)+1`
-/

namespace A143971.P1986357405362305666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (|(Nat.choose (SequenceMachineLib.roundAway (Real.sqrt (2 * n + 1 : ℝ)) + 1).toNat 2 : ℤ) - (n : ℤ)| - 1) + 1

end

end A143971.P1986357405362305666

namespace A143971

/-- `3*(abs(C(round(sqrt(2*n+1))+1, 2)-n)-1)+1` -/
def P1986357405362305666.Spec : Prop :=
  ∀ n, P1986357405362305666.a n = A143971 (n + 1)

end A143971

/-! ## A143971.P6768958284225679570

`3*C(comp[C(comp[3*n+4]-n, 2)]-n, 2)%(n+1)+1`
-/

namespace A143971.P6768958284225679570
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n + 4

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * (Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 % (n + 1)) + 1

end

end A143971.P6768958284225679570

namespace A143971

/-- `3*C(comp[C(comp[3*n+4]-n, 2)]-n, 2)%(n+1)+1` -/
def P6768958284225679570.Spec : Prop :=
  ∀ n, (P6768958284225679570.a n : ℤ) = A143971 (n + 1)

end A143971

/-! ## A143971.P13153355682087978447

`3*A025581(n)+1`
-/

namespace A143971.P13153355682087978447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A025581 n + 1

end

end A143971.P13153355682087978447

namespace A143971

/-- `3*A025581(n)+1` -/
def P13153355682087978447.Spec : Prop :=
  ∀ n, P13153355682087978447.a n = A143971 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13153355682087978447.correct : P13153355682087978447.Spec := by
  intro n
  simp only [A143971, Nat.add_sub_cancel, A143971.P13153355682087978447.a, A143971.P15899734794144576316.a, A025581, A025581.P16112744757063613497.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A143971

/-! ## A143971.P2766781630776585356

`3*log2(A130321(n))+1`
-/

namespace A143971.P2766781630776585356
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  3 * Real.logb 2 (A130321 n : ℝ) + 1

end

end A143971.P2766781630776585356

namespace A143971

/-- `3*log2(A130321(n))+1` -/
def P2766781630776585356.Spec : Prop :=
  ∀ n, P2766781630776585356.a n = (A143971 (n + 1) : ℝ)

end A143971

/-! ## A143971.P11173130011165400371

`3*A004736(n+1)-2`
-/

namespace A143971.P11173130011165400371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A004736 (n + 1) - 2

end

end A143971.P11173130011165400371

namespace A143971

/-- `3*A004736(n+1)-2` -/
def P11173130011165400371.Spec : Prop :=
  ∀ n, P11173130011165400371.a n = A143971 (n + 1)

end A143971

/-! ## A143971.P3380933203913763901

`A016777(A025581(n))`
-/

namespace A143971.P3380933203913763901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016777 (A025581 n).toNat

end

end A143971.P3380933203913763901

namespace A143971

/-- `A016777(A025581(n))` -/
def P3380933203913763901.Spec : Prop :=
  ∀ n, P3380933203913763901.a n = A143971 (n + 1)

end A143971

/-! ## A143971.P4158822088419054442

`A001651(A099375(n))`
-/

namespace A143971.P4158822088419054442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001651 (A099375 n).toNat

end

end A143971.P4158822088419054442

namespace A143971

/-- `A001651(A099375(n))` -/
def P4158822088419054442.Spec : Prop :=
  ∀ n, P4158822088419054442.a n = A143971 (n + 1)

end A143971

/-! ## A143971.P424192521001414747

`A029739(A104568(n))`
-/

namespace A143971.P424192521001414747
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029739 (A104568 n).toNat

end

end A143971.P424192521001414747

namespace A143971

/-- `A029739(A104568(n))` -/
def P424192521001414747.Spec : Prop :=
  ∀ n, P424192521001414747.a n = A143971 (n + 1)

end A143971

/-! ## A143971.P12667107618063633885

`A047237(A212012(n+1))`
-/

namespace A143971.P12667107618063633885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047237 (A212012 (n + 1)).toNat

end

end A143971.P12667107618063633885

namespace A143971

/-- `A047237(A212012(n+1))` -/
def P12667107618063633885.Spec : Prop :=
  ∀ n, P12667107618063633885.a n = A143971 (n + 1)

end A143971

/-! ## A143971.P13442989850689759305

`A099375(n)+A025581(n)`
-/

namespace A143971.P13442989850689759305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099375 n + A025581 n

end

end A143971.P13442989850689759305

namespace A143971

/-- `A099375(n)+A025581(n)` -/
def P13442989850689759305.Spec : Prop :=
  ∀ n, P13442989850689759305.a n = A143971 (n + 1)

end A143971

/-!
# A143973: Distances between multiples of 3 in A000010.

The programs for A143973, the canonical program `A143973.P680117244779154147` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A143973 has offset 1).

The definition of A143973 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A066498, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A143973.P680117244779154147

`A066498(n+2)-A066498(n+1)`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A143973

/-- `A066498(n+2)-A066498(n+1)` -/
def P680117244779154147.Spec : Prop :=
  ∀ n, P680117244779154147.a n = A143973 (n + 1)

theorem P680117244779154147.correct : P680117244779154147.Spec := by
  intro n
  simp only [A143973, Nat.add_sub_cancel]

end A143973

/-! ## A143973.P9186749906629124843

`Δ[lt[0, A354099(n+1)]]`
-/

namespace A143973.P9186749906629124843
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354099 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A143973.P9186749906629124843

namespace A143973

/-- `Δ[lt[0, A354099(n+1)]]` -/
def P9186749906629124843.Spec : Prop :=
  ∀ n, P9186749906629124843.a n = A143973 (n + 1)

end A143973

/-! ## A143973.P3297299543955735465

`Δ[eq[3, gcd(3, A000010(n+1))]]`
-/

namespace A143973.P3297299543955735465
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 3 (A000010 (n + 1))

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A143973.P3297299543955735465

namespace A143973

/-- `Δ[eq[3, gcd(3, A000010(n+1))]]` -/
def P3297299543955735465.Spec : Prop :=
  ∀ n, P3297299543955735465.a n = A143973 (n + 1)

end A143973

/-! ## A143973.P1505500924310763672

`Δ[eq[3, A020639(A000010(n+1)+3)]]`
-/

namespace A143973.P1505500924310763672
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A000010 (n + 1) + 3).toNat

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A143973.P1505500924310763672

namespace A143973

/-- `Δ[eq[3, A020639(A000010(n+1)+3)]]` -/
def P1505500924310763672.Spec : Prop :=
  ∀ n, P1505500924310763672.a n = A143973 (n + 1)

end A143973

/-! ## A143973.P140066782909882033

`Δ[A066498(1+n)]`
-/

namespace A143973.P140066782909882033
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066498 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A143973.P140066782909882033

namespace A143973

/-- `Δ[A066498(1+n)]` -/
def P140066782909882033.Spec : Prop :=
  ∀ n, P140066782909882033.a n = A143973 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P140066782909882033.correct : P140066782909882033.Spec := by
  intro n
  simp only [A143973, Nat.add_sub_cancel, A143973.P140066782909882033.f1, A143973.P140066782909882033.a, A143973.P680117244779154147.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A143973

/-! ## A143973.P1298502368119840503

`A066498(A020725(n+1))%A066498(n+1)`
-/

namespace A143973.P1298502368119840503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A066498 (A020725 (n + 1)).toNat) (A066498 (n + 1))

end

end A143973.P1298502368119840503

namespace A143973

/-- `A066498(A020725(n+1))%A066498(n+1)` -/
def P1298502368119840503.Spec : Prop :=
  ∀ n, P1298502368119840503.a n = A143973 (n + 1)

end A143973

/-! ## A143973.P9183027972368694746

`Δ[eq[0, A084300(n+1)]]`
-/

namespace A143973.P9183027972368694746
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084300 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A143973.P9183027972368694746

namespace A143973

/-- `Δ[eq[0, A084300(n+1)]]` -/
def P9183027972368694746.Spec : Prop :=
  ∀ n, P9183027972368694746.a n = A143973 (n + 1)

end A143973

/-! ## A143973.P12486393886858325428

`Δ[lt[1, A060839(n+1)]]`
-/

namespace A143973.P12486393886858325428
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060839 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A143973.P12486393886858325428

namespace A143973

/-- `Δ[lt[1, A060839(n+1)]]` -/
def P12486393886858325428.Spec : Prop :=
  ∀ n, P12486393886858325428.a n = A143973 (n + 1)

end A143973

/-! ## A143973.P7914348415231463779

`Δ[lt[2, A343783(n+1)]]`
-/

namespace A143973.P7914348415231463779
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343783 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A143973.P7914348415231463779

namespace A143973

/-- `Δ[lt[2, A343783(n+1)]]` -/
def P7914348415231463779.Spec : Prop :=
  ∀ n, P7914348415231463779.a n = A143973 (n + 1)

end A143973

/-! ## A143973.P13392704230739303585

`Δ[lt[A091733(n+1), n]]`
-/

namespace A143973.P13392704230739303585
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091733 (n + 1)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < (f3 j : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A143973.P13392704230739303585

namespace A143973

/-- `Δ[lt[A091733(n+1), n]]` -/
def P13392704230739303585.Spec : Prop :=
  ∀ n, P13392704230739303585.a n = A143973 (n + 1)

end A143973

/-! ## A143973.P6280436421619718600

`Δ[lt[A014963(A319100(n+3)), 2]]`
-/

namespace A143973.P6280436421619718600
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A319100 (n + 3)).toNat

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < (f3 j : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A143973.P6280436421619718600

namespace A143973

/-- `Δ[lt[A014963(A319100(n+3)), 2]]` -/
def P6280436421619718600.Spec : Prop :=
  ∀ n, P6280436421619718600.a n = A143973 (n + 1)

end A143973

/-! ## A143973.P13198780349005581831

`Δ[lt[1, A077959(A000010(n+1))]]`
-/

namespace A143973.P13198780349005581831
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077959 (A000010 (n + 1)).toNat

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A143973.P13198780349005581831

namespace A143973

/-- `Δ[lt[1, A077959(A000010(n+1))]]` -/
def P13198780349005581831.Spec : Prop :=
  ∀ n, P13198780349005581831.a n = A143973 (n + 1)

end A143973

/-! ## A143973.P9972598806726813854

`Δ[A277915(∑[n+2])]`
-/

namespace A143973.P9972598806726813854
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277915 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A143973.P9972598806726813854

namespace A143973

/-- `Δ[A277915(∑[n+2])]` -/
def P9972598806726813854.Spec : Prop :=
  ∀ n, P9972598806726813854.a n = A143973 (n + 1)

end A143973

/-! ## A143973.P9047701559793913272

`Δ[lt[A212286(n+2), A212255(n)]]`
-/

namespace A143973.P9047701559793913272
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212286 (n + 2)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212255 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A143973.P9047701559793913272

namespace A143973

/-- `Δ[lt[A212286(n+2), A212255(n)]]` -/
def P9047701559793913272.Spec : Prop :=
  ∀ n, P9047701559793913272.a n = A143973 (n + 1)

end A143973

/-!
# A143974: Rectangular array R by antidiagonals: label each unit square in the first quadrant lattice by its northeast vertex (x,y) and mark those having x+y=1(mod 3); then R(m,n) is the number of marked unit squares in the rectangle [0,m]x[0,n].

The programs for A143974, there is no canonical definition to state claims against.
-/

/-! ## A143974.P3895375474961261104

`floor((col(n)+1)*(row(n)-col(n)+1)/3)`
-/

namespace A143974.P3895375474961261104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((SequenceMachineLib.triCol n + 1 : ℤ) * ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1) : ℚ) / 3⌋

end

end A143974.P3895375474961261104

/-! ## A143974.P5618030224166727112

`round(((col(n)+1)*(row(n)-col(n)+1)-1)/3)`
-/

namespace A143974.P5618030224166727112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((SequenceMachineLib.triCol n + 1 : ℤ) * ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1) - 1 : ℚ) / 3)

end

end A143974.P5618030224166727112

/-! ## A143974.P16649592713469887655

`round(A059036(n)/3)`
-/

namespace A143974.P16649592713469887655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A059036 n : ℚ) / 3)

end

end A143974.P16649592713469887655

/-! ## A143974.P2670442301864178024

`floor(A144000(n+1)/2)`
-/

namespace A143974.P2670442301864178024
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A144000 (n + 1) : ℚ) / 2⌋

end

end A143974.P2670442301864178024

/-! ## A143974.P1579564042846689944

`floor(A003991(1+n)/3)`
-/

namespace A143974.P1579564042846689944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A003991 (1 + n) : ℚ) / 3⌋

end

end A143974.P1579564042846689944

/-! ## A143974.P8216797095116304044

`floor(A098352(n+1)/12)`
-/

namespace A143974.P8216797095116304044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A098352 (n + 1) : ℚ) / 12⌋

end

end A143974.P8216797095116304044

/-! ## A143974.P15757251303292484936

`round(log2(sqrt(A198013(n+1))))`
-/

namespace A143974.P15757251303292484936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.logb 2 (Real.sqrt (A198013 (n + 1) : ℝ)))

end

end A143974.P15757251303292484936

/-! ## A143974.P6676957202164597381

`round(log2(A300182(n+1))/3)`
-/

namespace A143974.P6676957202164597381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.logb 2 (A300182 (n + 1) : ℝ) / 3)

end

end A143974.P6676957202164597381

/-! ## A143974.P5529220231607293479

`A002264(A003991(n+1))`
-/

namespace A143974.P5529220231607293479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002264 (A003991 (n + 1)).toNat

end

end A143974.P5529220231607293479

/-! ## A143974.P7308996972039205955

`A004526(A144000(n+1))`
-/

namespace A143974.P7308996972039205955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A144000 (n + 1)).toNat

end

end A143974.P7308996972039205955

/-!
# A143975: a(n) = floor(n*(n+3)/3).

The programs for A143975, the canonical program `A143975.P15066670612453247076` is in `Seq.B000.C025`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A143975 has offset 1).

The definition of A143975 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor((n+1)*(n+4)/3)` (program `A143975.P15066670612453247076`, by `A143975.P15066670612453247076.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A143975.P15066670612453247076

`floor((n+1)*(n+4)/3)`

The canonical program, it is in `Seq.B000.C025`.
-/

namespace A143975

/-- `floor((n+1)*(n+4)/3)` -/
def P15066670612453247076.Spec : Prop :=
  ∀ n, P15066670612453247076.a n = A143975 (n + 1)

theorem P15066670612453247076.correct : P15066670612453247076.Spec := by
  intro n
  simp only [A143975, Nat.add_sub_cancel]

end A143975

/-! ## A143975.P9580308463840197982

`ogf((1+x+x^2-x^3)/(1-2x+x^2-x^3+2x^4-x^5))`
-/

namespace A143975.P9580308463840197982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 1, -1] [1, -2, 1, -1, 2, -1] n

end

end A143975.P9580308463840197982

namespace A143975

/-- `ogf((1+x+x^2-x^3)/(1-2x+x^2-x^3+2x^4-x^5))` -/
def P9580308463840197982.Spec : Prop :=
  ∀ n, P9580308463840197982.a n = A143975 (n + 1)

/-- Found by the tactic `generating_function_floor`. -/
theorem P9580308463840197982.correct : P9580308463840197982.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A143975, Nat.add_sub_cancel, A143975.P9580308463840197982.a, A143975.P15066670612453247076.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      try norm_cast
      try push_cast
      first | omega | (obtain ⟨k, rfl | rfl | rfl⟩ : ∃ k, m = 3 * k ∨ m = 3 * k + 1 ∨ m = 3 * k + 2 := ⟨m / 3, by omega⟩ <;> push_cast <;> ring_nf <;> omega)

end A143975

/-! ## A143975.P15597017707247908431

`2*a(n-1)-a(n-2)+a(n-3)-2*a(n-4)+a(n-5)` with `a(0)=1, a(1)=3, a(2)=6, a(3)=9, a(4)=13`
-/

namespace A143975.P15597017707247908431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 6, 9, 13] fun n a =>
  2 * a (n - 1) - a (n - 2) + a (n - 3) - 2 * a (n - 4) + a (n - 5)

end

end A143975.P15597017707247908431

namespace A143975

/-- `2*a(n-1)-a(n-2)+a(n-3)-2*a(n-4)+a(n-5)` -/
def P15597017707247908431.Spec : Prop :=
  ∀ n, P15597017707247908431.a n = A143975 (n + 1)

end A143975

/-! ## A143975.P15345137808367252481

`∑[1+∑[n²%3]]`
-/

namespace A143975.P15345137808367252481
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 % 3

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143975.P15345137808367252481

namespace A143975

/-- `∑[1+∑[n²%3]]` -/
def P15345137808367252481.Spec : Prop :=
  ∀ n, (P15345137808367252481.a n : ℤ) = A143975 (n + 1)

end A143975

/-! ## A143975.P3573457729125481646

`∑[fp[comp[3*(n+1)]]]`
-/

namespace A143975.P3573457729125481646
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * (n + 1)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ x) n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143975.P3573457729125481646

namespace A143975

/-- `∑[fp[comp[3*(n+1)]]]` -/
def P3573457729125481646.Spec : Prop :=
  ∀ n, (P3573457729125481646.a n : ℤ) = A143975 (n + 1)

end A143975

/-! ## A143975.P11938269410326792882

`∑[∑[∏{d}[n, #²%3]]]`
-/

namespace A143975.P11938269410326792882
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f3 n), d ^ 2 % 3

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143975.P11938269410326792882

namespace A143975

/-- `∑[∑[∏{d}[n, #²%3]]]` -/
def P11938269410326792882.Spec : Prop :=
  ∀ n, (P11938269410326792882.a n : ℤ) = A143975 (n + 1)

end A143975

/-! ## A143975.P11873623931181377543

`∑[∑[∏{p}[n, #²]%3]]`
-/

namespace A143975.P11873623931181377543
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∏ p ∈ Nat.primeFactors (f3 n), p ^ 2) % 3

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143975.P11873623931181377543

namespace A143975

/-- `∑[∑[∏{p}[n, #²]%3]]` -/
def P11873623931181377543.Spec : Prop :=
  ∀ n, (P11873623931181377543.a n : ℤ) = A143975 (n + 1)

end A143975

/-! ## A143975.P12792643106456454117

`∑[∑[round(sqrt(n%3))^n]]`
-/

namespace A143975.P12792643106456454117
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt ((n % 3 : ℕ) : ℝ)) ^ n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143975.P12792643106456454117

namespace A143975

/-- `∑[∑[round(sqrt(n%3))^n]]` -/
def P12792643106456454117.Spec : Prop :=
  ∀ n, P12792643106456454117.a n = A143975 (n + 1)

end A143975

/-! ## A143975.P1820059800756524269

`∑[Δ[n²]-comp[or(3, n)]]`
-/

namespace A143975.P1820059800756524269
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 3 n

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ) - (SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ x) n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143975.P1820059800756524269

namespace A143975

/-- `∑[Δ[n²]-comp[or(3, n)]]` -/
def P1820059800756524269.Spec : Prop :=
  ∀ n, P1820059800756524269.a n = A143975 (n + 1)

end A143975

/-! ## A143975.P2066289794450065629

`∑[a(n-3)+2]` with `a(0)=1, a(1)=2, a(2)=3`
-/

namespace A143975.P2066289794450065629
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 3] fun n f1 =>
  f1 (n - 3) + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143975.P2066289794450065629

namespace A143975

/-- `∑[a(n-3)+2]` -/
def P2066289794450065629.Spec : Prop :=
  ∀ n, (P2066289794450065629.a n : ℤ) = A143975 (n + 1)

end A143975

/-! ## A143975.P742365921664198463

`∑[∑[1-char[lcm(3, n+1)]]]`
-/

namespace A143975.P742365921664198463
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 3 (n + 1)

open Classical in
def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f3 j = n then 1 else 0 : ℕ) : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143975.P742365921664198463

namespace A143975

/-- `∑[∑[1-char[lcm(3, n+1)]]]` -/
def P742365921664198463.Spec : Prop :=
  ∀ n, P742365921664198463.a n = A143975 (n + 1)

end A143975

/-! ## A143975.P10654670625705150443

`∑[ceil(2/(3*acot(n+1)))]`
-/

namespace A143975.P10654670625705150443
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈2 / (3 * SequenceMachineLib.acot (n + 1 : ℝ))⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143975.P10654670625705150443

namespace A143975

/-- `∑[ceil(2/(3*acot(n+1)))]` -/
def P10654670625705150443.Spec : Prop :=
  ∀ n, P10654670625705150443.a n = A143975 (n + 1)

end A143975

/-! ## A143975.P17861410878834634889

`∑[∑[xor(1, char[3*(n+1)])]]`
-/

namespace A143975.P17861410878834634889
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * (n + 1)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (if ∃ j, f3 j = n then 1 else 0)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143975.P17861410878834634889

namespace A143975

/-- `∑[∑[xor(1, char[3*(n+1)])]]` -/
def P17861410878834634889.Spec : Prop :=
  ∀ n, (P17861410878834634889.a n : ℤ) = A143975 (n + 1)

end A143975

/-! ## A143975.P12904846383636652602

`record[floor(((2-n)²-n)/3)]`
-/

namespace A143975.P12904846383636652602
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((2 - (n : ℤ)) ^ 2 - (n : ℤ) : ℚ) / 3⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A143975.P12904846383636652602

namespace A143975

/-- `record[floor(((2-n)²-n)/3)]` -/
def P12904846383636652602.Spec : Prop :=
  ∀ n, P12904846383636652602.a n = A143975 (n + 1)

end A143975

/-! ## A143975.P8743327323172134302

`round((record[(n-2)²]+n)/3)`
-/

namespace A143975.P8743327323172134302
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 2) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + (n : ℤ) : ℚ) / 3)

end

end A143975.P8743327323172134302

namespace A143975

/-- `round((record[(n-2)²]+n)/3)` -/
def P8743327323172134302.Spec : Prop :=
  ∀ n, P8743327323172134302.a n = A143975 (n + 1)

end A143975

/-! ## A143975.P2600938743648368628

`round(record[((2-n)²-n)/3])`
-/

namespace A143975.P2600938743648368628
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 - (n : ℤ)) ^ 2 - (n : ℤ) : ℚ) / 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A143975.P2600938743648368628

namespace A143975

/-- `round(record[((2-n)²-n)/3])` -/
def P2600938743648368628.Spec : Prop :=
  ∀ n, P2600938743648368628.a n = A143975 (n + 1)

end A143975

/-! ## A143975.P1726940699402876512

`∑[∑[((2*n)²%3)^n]]`
-/

namespace A143975.P1726940699402876512
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((2 * n) ^ 2 % 3) ^ n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143975.P1726940699402876512

namespace A143975

/-- `∑[∑[((2*n)²%3)^n]]` -/
def P1726940699402876512.Spec : Prop :=
  ∀ n, (P1726940699402876512.a n : ℤ) = A143975 (n + 1)

end A143975

/-! ## A143975.P9209901197664674719

`(n+1)²-∑[comp[or(3, n)]]`
-/

namespace A143975.P9209901197664674719
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 3 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A143975.P9209901197664674719

namespace A143975

/-- `(n+1)²-∑[comp[or(3, n)]]` -/
def P9209901197664674719.Spec : Prop :=
  ∀ n, P9209901197664674719.a n = A143975 (n + 1)

end A143975

/-! ## A143975.P3826628757493102502

`∑[∑[abs(a(n-3))]]` with `a(0)=1, a(1)=1, a(2)=1, a(3)=0`
-/

namespace A143975.P3826628757493102502
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1, 0] fun n f2 =>
  f2 (n - 3)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143975.P3826628757493102502

namespace A143975

/-- `∑[∑[abs(a(n-3))]]` -/
def P3826628757493102502.Spec : Prop :=
  ∀ n, (P3826628757493102502.a n : ℤ) = A143975 (n + 1)

end A143975

/-! ## A143975.P9599402603701191375

`∑[∑[a(n-3)²]]` with `a(0)=1, a(1)=1, a(2)=1, a(3)=0`
-/

namespace A143975.P9599402603701191375
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1, 0] fun n f2 =>
  f2 (n - 3) ^ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143975.P9599402603701191375

namespace A143975

/-- `∑[∑[a(n-3)²]]` -/
def P9599402603701191375.Spec : Prop :=
  ∀ n, (P9599402603701191375.a n : ℤ) = A143975 (n + 1)

end A143975

/-!
# A143976: Rectangular array R by antidiagonals: label each unit square in the first quadrant lattice by its northeast vertex (x,y) and mark squares having x + y == 1 (mod 3); then R(m,n) is the number of UNmarked squares in the rectangle [0,m] X [0,n].

The programs for A143976, the canonical program `A143976.P8873890039106085160` is in `Seq.B000.C025`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A143976 has offset 1).

The definition of A143976 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A143976.P8873890039106085160

`(col(n)+1)*(row(n)-col(n)+1)-floor((col(n)+1)*(row(n)-col(n)+1)/3)`

The canonical program, it is in `Seq.B000.C025`.
-/

namespace A143976

/-- `(col(n)+1)*(row(n)-col(n)+1)-floor((col(n)+1)*(row(n)-col(n)+1)/3)` -/
def P8873890039106085160.Spec : Prop :=
  ∀ n, P8873890039106085160.a n = A143976 (n + 1)

theorem P8873890039106085160.correct : P8873890039106085160.Spec := by
  intro n
  simp only [A143976, Nat.add_sub_cancel]

end A143976

/-! ## A143976.P1241583200013025620

`ceil(4*(col(n)+1)*(row(n)+1-col(n))/6)`
-/

namespace A143976.P1241583200013025620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((4 * (SequenceMachineLib.triCol n + 1) : ℤ) * ((SequenceMachineLib.triRow n + 1 : ℤ) - (SequenceMachineLib.triCol n : ℤ)) : ℚ) / 6⌉

end

end A143976.P1241583200013025620

namespace A143976

/-- `ceil(4*(col(n)+1)*(row(n)+1-col(n))/6)` -/
def P1241583200013025620.Spec : Prop :=
  ∀ n, P1241583200013025620.a n = A143976 (n + 1)

end A143976

/-! ## A143976.P5712619848086311669

`ceil(A098352(1+n)/6)`
-/

namespace A143976.P5712619848086311669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A098352 (1 + n) : ℚ) / 6⌉

end

end A143976.P5712619848086311669

namespace A143976

/-- `ceil(A098352(1+n)/6)` -/
def P5712619848086311669.Spec : Prop :=
  ∀ n, P5712619848086311669.a n = A143976 (n + 1)

end A143976

/-! ## A143976.P2777099256599992817

`ceil(2/3*A003991(n+1))`
-/

namespace A143976.P2777099256599992817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(2 : ℚ) / 3 * (A003991 (n + 1) : ℚ)⌉

end

end A143976.P2777099256599992817

namespace A143976

/-- `ceil(2/3*A003991(n+1))` -/
def P2777099256599992817.Spec : Prop :=
  ∀ n, P2777099256599992817.a n = A143976 (n + 1)

end A143976

/-! ## A143976.P2254198488355366929

`A004523((col(n)+1)*(row(n)-col(n)+1)+1)`
-/

namespace A143976.P2254198488355366929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004523 ((SequenceMachineLib.triCol n + 1 : ℤ) * ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1) + 1).toNat

end

end A143976.P2254198488355366929

namespace A143976

/-- `A004523((col(n)+1)*(row(n)-col(n)+1)+1)` -/
def P2254198488355366929.Spec : Prop :=
  ∀ n, P2254198488355366929.a n = A143976 (n + 1)

end A143976

/-! ## A143976.P2137762275436041381

`A004396(A059036(n))+1`
-/

namespace A143976.P2137762275436041381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004396 (A059036 n).toNat + 1

end

end A143976.P2137762275436041381

namespace A143976

/-- `A004396(A059036(n))+1` -/
def P2137762275436041381.Spec : Prop :=
  ∀ n, P2137762275436041381.a n = A143976 (n + 1)

end A143976

/-! ## A143976.P7986001663844897206

`A008620(2*A059036(n)+1)`
-/

namespace A143976.P7986001663844897206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008620 (2 * A059036 n + 1).toNat

end

end A143976.P7986001663844897206

namespace A143976

/-- `A008620(2*A059036(n)+1)` -/
def P7986001663844897206.Spec : Prop :=
  ∀ n, P7986001663844897206.a n = A143976 (n + 1)

end A143976

/-! ## A143976.P11268971579388818678

`A004396(A003991(n+1)-1)+1`
-/

namespace A143976.P11268971579388818678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004396 (A003991 (n + 1) - 1).toNat + 1

end

end A143976.P11268971579388818678

namespace A143976

/-- `A004396(A003991(n+1)-1)+1` -/
def P11268971579388818678.Spec : Prop :=
  ∀ n, P11268971579388818678.a n = A143976 (n + 1)

end A143976

/-! ## A143976.P9910868728050498362

`A002264(2*(A003991(n+1)+1))`
-/

namespace A143976.P9910868728050498362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002264 (2 * (A003991 (n + 1) + 1)).toNat

end

end A143976.P9910868728050498362

namespace A143976

/-- `A002264(2*(A003991(n+1)+1))` -/
def P9910868728050498362.Spec : Prop :=
  ∀ n, P9910868728050498362.a n = A143976 (n + 1)

end A143976

/-! ## A143976.P6060399144719401277

`A008615(4*(col(n)+1)*(row(n)-col(n)+1))`
-/

namespace A143976.P6060399144719401277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008615 (4 * ((SequenceMachineLib.triCol n + 1 : ℤ) * ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1))).toNat

end

end A143976.P6060399144719401277

namespace A143976

/-- `A008615(4*(col(n)+1)*(row(n)-col(n)+1))` -/
def P6060399144719401277.Spec : Prop :=
  ∀ n, P6060399144719401277.a n = A143976 (n + 1)

end A143976

/-! ## A143976.P7922046394293474173

`A103221(A098352(n+1)-2)`
-/

namespace A143976.P7922046394293474173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103221 (A098352 (n + 1) - 2).toNat

end

end A143976.P7922046394293474173

namespace A143976

/-- `A103221(A098352(n+1)-2)` -/
def P7922046394293474173.Spec : Prop :=
  ∀ n, P7922046394293474173.a n = A143976 (n + 1)

end A143976

/-! ## A143976.P12163829587651529721

`A152467(A098352(n+1)-1)+1`
-/

namespace A143976.P12163829587651529721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152467 (A098352 (n + 1) - 1).toNat + 1

end

end A143976.P12163829587651529721

namespace A143976

/-- `A152467(A098352(n+1)-1)+1` -/
def P12163829587651529721.Spec : Prop :=
  ∀ n, P12163829587651529721.a n = A143976 (n + 1)

end A143976

/-!
# A143977: Rectangular array R by antidiagonals: label each unit square in the first quadrant lattice by its northeast vertex (x,y) and mark squares having |x-y| == 0 (mod 3); then R(m,n) is the number of marked squares in the rectangle [0,m] X [0,n].

The programs for A143977, the canonical program `A143977.P18279534846042526588` is in `Seq.B000.C025`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A143977 has offset 1).

The definition of A143977 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A143977.P18279534846042526588

`ceil((col(n)+1)*(row(n)-col(n)+1)/3)`

The canonical program, it is in `Seq.B000.C025`.
-/

namespace A143977

/-- `ceil((col(n)+1)*(row(n)-col(n)+1)/3)` -/
def P18279534846042526588.Spec : Prop :=
  ∀ n, P18279534846042526588.a n = A143977 (n + 1)

theorem P18279534846042526588.correct : P18279534846042526588.Spec := by
  intro n
  simp only [A143977, Nat.add_sub_cancel]

end A143977

/-! ## A143977.P12984671264075313918

`floor(A059036(n)/3)+1`
-/

namespace A143977.P12984671264075313918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A059036 n : ℚ) / 3⌋ + 1

end

end A143977.P12984671264075313918

namespace A143977

/-- `floor(A059036(n)/3)+1` -/
def P12984671264075313918.Spec : Prop :=
  ∀ n, P12984671264075313918.a n = A143977 (n + 1)

end A143977

/-! ## A143977.P7665714374306699679

`ceil(A143976(1+n)/2)`
-/

namespace A143977.P7665714374306699679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A143976 (1 + n) : ℚ) / 2⌉

end

end A143977.P7665714374306699679

namespace A143977

/-- `ceil(A143976(1+n)/2)` -/
def P7665714374306699679.Spec : Prop :=
  ∀ n, P7665714374306699679.a n = A143977 (n + 1)

end A143977

/-! ## A143977.P14845036631811100991

`ceil(A003991(1+n)/3)`
-/

namespace A143977.P14845036631811100991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A003991 (1 + n) : ℚ) / 3⌉

end

end A143977.P14845036631811100991

namespace A143977

/-- `ceil(A003991(1+n)/3)` -/
def P14845036631811100991.Spec : Prop :=
  ∀ n, P14845036631811100991.a n = A143977 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14845036631811100991.correct : P14845036631811100991.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A143977] [A143977.P14845036631811100991.a, A143977.P18279534846042526588.a] [A003991, A003991.P6365127437582401781.a]

end A143977

/-! ## A143977.P10992509260994916274

`round(A143976(n+1)/2)`
-/

namespace A143977.P10992509260994916274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A143976 (n + 1) : ℚ) / 2)

end

end A143977.P10992509260994916274

namespace A143977

/-- `round(A143976(n+1)/2)` -/
def P10992509260994916274.Spec : Prop :=
  ∀ n, P10992509260994916274.a n = A143977 (n + 1)

end A143977

/-! ## A143977.P10792176393483629795

`ceil(A098352(n+1)/12)`
-/

namespace A143977.P10792176393483629795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A098352 (n + 1) : ℚ) / 12⌉

end

end A143977.P10792176393483629795

namespace A143977

/-- `ceil(A098352(n+1)/12)` -/
def P10792176393483629795.Spec : Prop :=
  ∀ n, P10792176393483629795.a n = A143977 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10792176393483629795.correct : P10792176393483629795.Spec := by
  intro n
  simp only [A143977, Nat.add_sub_cancel, A143977.P10792176393483629795.a, A143977.P18279534846042526588.a, A098352, A098352.P3707437164941693741.a, A003991, A003991.P6365127437582401781.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A143977

/-! ## A143977.P6431425700985180304

`floor((A077028(n)+comp[∑[n]]-n)/3)`
-/

namespace A143977.P6431425700985180304
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A077028 n + ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)) : ℚ) / 3⌋

end

end A143977.P6431425700985180304

namespace A143977

/-- `floor((A077028(n)+comp[∑[n]]-n)/3)` -/
def P6431425700985180304.Spec : Prop :=
  ∀ n, P6431425700985180304.a n = A143977 (n + 1)

end A143977

/-! ## A143977.P5987543919532818081

`A008620(A059036(n))`
-/

namespace A143977.P5987543919532818081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008620 (A059036 n).toNat

end

end A143977.P5987543919532818081

namespace A143977

/-- `A008620(A059036(n))` -/
def P5987543919532818081.Spec : Prop :=
  ∀ n, P5987543919532818081.a n = A143977 (n + 1)

end A143977

/-! ## A143977.P13055308153457184484

`A002264(A003991(n+1)+2)`
-/

namespace A143977.P13055308153457184484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002264 (A003991 (n + 1) + 2).toNat

end

end A143977.P13055308153457184484

namespace A143977

/-- `A002264(A003991(n+1)+2)` -/
def P13055308153457184484.Spec : Prop :=
  ∀ n, P13055308153457184484.a n = A143977 (n + 1)

end A143977

/-! ## A143977.P14544489517347474975

`A008615(A098352(n+1)/2)`
-/

namespace A143977.P14544489517347474975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008615 (SequenceMachineLib.roundAway ((A098352 (n + 1) : ℚ) / 2)).toNat

end

end A143977.P14544489517347474975

namespace A143977

/-- `A008615(A098352(n+1)/2)` -/
def P14544489517347474975.Spec : Prop :=
  ∀ n, P14544489517347474975.a n = A143977 (n + 1)

end A143977

/-! ## A143977.P15933445814608311721

`A103221(A098352(n+1)/2+1)`
-/

namespace A143977.P15933445814608311721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103221 (SequenceMachineLib.roundAway ((A098352 (n + 1) : ℚ) / 2 + 1)).toNat

end

end A143977.P15933445814608311721

namespace A143977

/-- `A103221(A098352(n+1)/2+1)` -/
def P15933445814608311721.Spec : Prop :=
  ∀ n, P15933445814608311721.a n = A143977 (n + 1)

end A143977

/-! ## A143977.P9393881496773662245

`ceil(A094053(comp[∑[n]])/3)`
-/

namespace A143977.P9393881496773662245
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A094053 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n) : ℚ) / 3⌉

end

end A143977.P9393881496773662245

namespace A143977

/-- `ceil(A094053(comp[∑[n]])/3)` -/
def P9393881496773662245.Spec : Prop :=
  ∀ n, P9393881496773662245.a n = A143977 (n + 1)

end A143977

/-! ## A143977.P10038356812813529237

`ceil(∏{e}[A036561(n), #+1]/3)`
-/

namespace A143977.P10038356812813529237
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036561 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((∏ p ∈ Nat.primeFactors (f1 n).natAbs, (Nat.factorization (f1 n).natAbs p + 1) : ℕ) : ℚ) / 3⌉

end

end A143977.P10038356812813529237

namespace A143977

/-- `ceil(∏{e}[A036561(n), #+1]/3)` -/
def P10038356812813529237.Spec : Prop :=
  ∀ n, P10038356812813529237.a n = A143977 (n + 1)

end A143977

/-!
# A143978: a(n) = floor(2*n*(n+1)/3).

The programs for A143978, the canonical program `A143978.P4130696797814227166` is in `Seq.B000.C025`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A143978 has offset 1).

The definition of A143978 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(2*(n+1)*(n+2)/3)` (program `A143978.P4130696797814227166`, by `A143978.P4130696797814227166.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A143978.P5232446905126168327

`ogf((1+2x+x^2)/(1-2x+x^2-x^3+2x^4-x^5))`
-/

namespace A143978.P5232446905126168327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 1] [1, -2, 1, -1, 2, -1] n

end

end A143978.P5232446905126168327

namespace A143978

/-- `ogf((1+2x+x^2)/(1-2x+x^2-x^3+2x^4-x^5))` -/
def P5232446905126168327.Spec : Prop :=
  ∀ n, P5232446905126168327.a n = A143978 (n + 1)

/-- Found by the tactic `generating_function_floor`. -/
theorem P5232446905126168327.correct : P5232446905126168327.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A143978, Nat.add_sub_cancel, A143978.P5232446905126168327.a, A143978.P4130696797814227166.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      try norm_cast
      try push_cast
      first | omega | (obtain ⟨k, rfl | rfl | rfl⟩ : ∃ k, m = 3 * k ∨ m = 3 * k + 1 ∨ m = 3 * k + 2 := ⟨m / 3, by omega⟩ <;> push_cast <;> ring_nf <;> omega)

end A143978

/-! ## A143978.P4130696797814227166

`floor(2*(n+1)*(n+2)/3)`

The canonical program, it is in `Seq.B000.C025`.
-/

namespace A143978

/-- `floor(2*(n+1)*(n+2)/3)` -/
def P4130696797814227166.Spec : Prop :=
  ∀ n, P4130696797814227166.a n = A143978 (n + 1)

theorem P4130696797814227166.correct : P4130696797814227166.Spec := by
  intro n
  simp only [A143978, Nat.add_sub_cancel]

end A143978

/-! ## A143978.P2297521667662092035

`(6*(n+1)²+6*(n+1)-1+(n+3)%3-(n+2)%3)/9`
-/

namespace A143978.P2297521667662092035
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((6 * (n + 1) ^ 2 + 6 * (n + 1) : ℤ) - 1 + (((n + 3) % 3 : ℕ) : ℤ) - (((n + 2) % 3 : ℕ) : ℤ) : ℚ) / 9

end

end A143978.P2297521667662092035

namespace A143978

/-- `(6*(n+1)²+6*(n+1)-1+(n+3)%3-(n+2)%3)/9` -/
def P2297521667662092035.Spec : Prop :=
  ∀ n, P2297521667662092035.a n = (A143978 (n + 1) : ℚ)

end A143978

/-! ## A143978.P13758902658485407541

`2*a(n-1)-a(n-2)+a(n-3)-2*a(n-4)+a(n-5)` with `a(0)=1, a(1)=4, a(2)=8, a(3)=13, a(4)=20`
-/

namespace A143978.P13758902658485407541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4, 8, 13, 20] fun n a =>
  2 * a (n - 1) - a (n - 2) + a (n - 3) - 2 * a (n - 4) + a (n - 5)

end

end A143978.P13758902658485407541

namespace A143978

/-- `2*a(n-1)-a(n-2)+a(n-3)-2*a(n-4)+a(n-5)` -/
def P13758902658485407541.Spec : Prop :=
  ∀ n, P13758902658485407541.a n = A143978 (n + 1)

end A143978

/-! ## A143978.P16542268474375498552

`(A131713(n+1)+A103115(n+2))/9`
-/

namespace A143978.P16542268474375498552
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A131713 (n + 1) + A103115 (n + 2) : ℚ) / 9

end

end A143978.P16542268474375498552

namespace A143978

/-- `(A131713(n+1)+A103115(n+2))/9` -/
def P16542268474375498552.Spec : Prop :=
  ∀ n, P16542268474375498552.a n = (A143978 (n + 1) : ℚ)

end A143978

/-! ## A143978.P11895629637209421307

`(A102283(n+2)-A102283(n+1)+A103115(n+2))/9`
-/

namespace A143978.P11895629637209421307
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A102283 (n + 2) - A102283 (n + 1) + A103115 (n + 2) : ℚ) / 9

end

end A143978.P11895629637209421307

namespace A143978

/-- `(A102283(n+2)-A102283(n+1)+A103115(n+2))/9` -/
def P11895629637209421307.Spec : Prop :=
  ∀ n, P11895629637209421307.a n = (A143978 (n + 1) : ℚ)

end A143978

/-! ## A143978.P9675311808944763706

`∑[comp[record[lcm(2, n)]]]`
-/

namespace A143978.P9675311808944763706
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143978.P9675311808944763706

namespace A143978

/-- `∑[comp[record[lcm(2, n)]]]` -/
def P9675311808944763706.Spec : Prop :=
  ∀ n, (P9675311808944763706.a n : ℤ) = A143978 (n + 1)

end A143978

/-! ## A143978.P785898948759887226

`∑[∑[C(2, n%3)]]`
-/

namespace A143978.P785898948759887226
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (n % 3)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143978.P785898948759887226

namespace A143978

/-- `∑[∑[C(2, n%3)]]` -/
def P785898948759887226.Spec : Prop :=
  ∀ n, (P785898948759887226.a n : ℤ) = A143978 (n + 1)

end A143978

/-! ## A143978.P7301244781698763587

`∑[∑[((n+1)%3)!]]`
-/

namespace A143978.P7301244781698763587
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial ((n + 1) % 3)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143978.P7301244781698763587

namespace A143978

/-- `∑[∑[((n+1)%3)!]]` -/
def P7301244781698763587.Spec : Prop :=
  ∀ n, (P7301244781698763587.a n : ℤ) = A143978 (n + 1)

end A143978

/-! ## A143978.P18345432138348066608

`∑[∑[(∑[n]+1)%3]]`
-/

namespace A143978.P18345432138348066608
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f3 j + 1) % 3

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143978.P18345432138348066608

namespace A143978

/-- `∑[∑[(∑[n]+1)%3]]` -/
def P18345432138348066608.Spec : Prop :=
  ∀ n, (P18345432138348066608.a n : ℤ) = A143978 (n + 1)

end A143978

/-! ## A143978.P10022775032517280391

`∑[∑[2^(∑[n]%3)]]`
-/

namespace A143978.P10022775032517280391
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ ((∑ j ∈ Finset.range (n + 1), f3 j) % 3)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143978.P10022775032517280391

namespace A143978

/-- `∑[∑[2^(∑[n]%3)]]` -/
def P10022775032517280391.Spec : Prop :=
  ∀ n, (P10022775032517280391.a n : ℤ) = A143978 (n + 1)

end A143978

/-! ## A143978.P14373885486824444996

`∑[∑[dr(∑[n]²+1)]]`
-/

namespace A143978.P14373885486824444996
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (((∑ j ∈ Finset.range (n + 1), f3 j) ^ 2 + 1 : ℕ) : ℤ)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143978.P14373885486824444996

namespace A143978

/-- `∑[∑[dr(∑[n]²+1)]]` -/
def P14373885486824444996.Spec : Prop :=
  ∀ n, (P14373885486824444996.a n : ℤ) = A143978 (n + 1)

end A143978

/-! ## A143978.P14686992950442072869

`∑[∑[runs[or(n, n+1)]]]`
-/

namespace A143978.P14686992950442072869
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor n (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143978.P14686992950442072869

namespace A143978

/-- `∑[∑[runs[or(n, n+1)]]]` -/
def P14686992950442072869.Spec : Prop :=
  ∀ n, (P14686992950442072869.a n : ℤ) = A143978 (n + 1)

end A143978

/-! ## A143978.P17001385230002576084

`∑[∑[runs[n*xor(3, n)]]]`
-/

namespace A143978.P17001385230002576084
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * Nat.xor 3 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143978.P17001385230002576084

namespace A143978

/-- `∑[∑[runs[n*xor(3, n)]]]` -/
def P17001385230002576084.Spec : Prop :=
  ∀ n, (P17001385230002576084.a n : ℤ) = A143978 (n + 1)

end A143978

/-! ## A143978.P8549625155803328242

`∑[a(n-3)+4]` with `a(0)=1, a(1)=3, a(2)=4`
-/

namespace A143978.P8549625155803328242
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 3, 4] fun n f1 =>
  f1 (n - 3) + 4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143978.P8549625155803328242

namespace A143978

/-- `∑[a(n-3)+4]` -/
def P8549625155803328242.Spec : Prop :=
  ∀ n, (P8549625155803328242.a n : ℤ) = A143978 (n + 1)

end A143978

/-! ## A143978.P10528338997280251070

`round(4/3*C(n+2, 2))`
-/

namespace A143978.P10528338997280251070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((4 : ℚ) / 3 * (Nat.choose (n + 2) 2 : ℚ))

end

end A143978.P10528338997280251070

namespace A143978

/-- `round(4/3*C(n+2, 2))` -/
def P10528338997280251070.Spec : Prop :=
  ∀ n, P10528338997280251070.a n = A143978 (n + 1)

end A143978

/-! ## A143978.P13198190997880403405

`∑[∑[abs(a(n-3))]]` with `a(0)=1, a(1)=2, a(2)=1`
-/

namespace A143978.P13198190997880403405
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 1] fun n f2 =>
  f2 (n - 3)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143978.P13198190997880403405

namespace A143978

/-- `∑[∑[abs(a(n-3))]]` -/
def P13198190997880403405.Spec : Prop :=
  ∀ n, (P13198190997880403405.a n : ℤ) = A143978 (n + 1)

end A143978

/-! ## A143978.P3587902027591803224

`∑[∑[a(n-3)!]]` with `a(0)=1, a(1)=2, a(2)=1`
-/

namespace A143978.P3587902027591803224
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 1] fun n f2 =>
  Nat.factorial (f2 (n - 3))

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143978.P3587902027591803224

namespace A143978

/-- `∑[∑[a(n-3)!]]` -/
def P3587902027591803224.Spec : Prop :=
  ∀ n, (P3587902027591803224.a n : ℤ) = A143978 (n + 1)

end A143978

/-! ## A143978.P16635061224721026043

`∑[∑[floor(a(n-3))]]` with `a(0)=1, a(1)=2, a(2)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A143978.P16635061224721026043
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 1] fun n f2 =>
  f2 (n - 3)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143978.P16635061224721026043

namespace A143978

/-- `∑[∑[floor(a(n-3))]]` -/
def P16635061224721026043.Spec : Prop :=
  ∀ n, (P16635061224721026043.a n : ℤ) = A143978 (n + 1)

end A143978

/-! ## A143978.P18092583094724319509

`∑[∑[ceil(a(n-3))]]` with `a(0)=1, a(1)=2, a(2)=1`

`ceil` is left out, it is the identity on integers.
-/

namespace A143978.P18092583094724319509
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 1] fun n f2 =>
  f2 (n - 3)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143978.P18092583094724319509

namespace A143978

/-- `∑[∑[ceil(a(n-3))]]` -/
def P18092583094724319509.Spec : Prop :=
  ∀ n, (P18092583094724319509.a n : ℤ) = A143978 (n + 1)

end A143978

/-!
# A143979: Rectangular array R by antidiagonals: label each unit square in the first quadrant lattice by its northeast vertex (x,y) and mark squares having |x-y| = 0 (mod 3); then R(m,n) is the number of UNmarked squares in the rectangle [0,m] X [0,n].

The programs for A143979, the canonical program `A143979.P17731760772649205582` is in `Seq.B000.C025`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A143979 has offset 1).

The definition of A143979 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A143979.P17731760772649205582

`(col(n)+1)*(row(n)-col(n)+1)-ceil((col(n)+1)*(row(n)-col(n)+1)/3)`

The canonical program, it is in `Seq.B000.C025`.
-/

namespace A143979

/-- `(col(n)+1)*(row(n)-col(n)+1)-ceil((col(n)+1)*(row(n)-col(n)+1)/3)` -/
def P17731760772649205582.Spec : Prop :=
  ∀ n, P17731760772649205582.a n = A143979 (n + 1)

theorem P17731760772649205582.correct : P17731760772649205582.Spec := by
  intro n
  simp only [A143979, Nat.add_sub_cancel]

end A143979

/-! ## A143979.P10130823166673655708

`floor(4*(col(n)+1)*(row(n)+1-col(n))/6)`
-/

namespace A143979.P10130823166673655708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((4 * (SequenceMachineLib.triCol n + 1) : ℤ) * ((SequenceMachineLib.triRow n + 1 : ℤ) - (SequenceMachineLib.triCol n : ℤ)) : ℚ) / 6⌋

end

end A143979.P10130823166673655708

namespace A143979

/-- `floor(4*(col(n)+1)*(row(n)+1-col(n))/6)` -/
def P10130823166673655708.Spec : Prop :=
  ∀ n, P10130823166673655708.a n = A143979 (n + 1)

end A143979

/-! ## A143979.P7177839430345826296

`ceil(A059036(n)/atan(15))`
-/

namespace A143979.P7177839430345826296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A059036 n : ℝ) / Real.arctan (15 : ℝ)⌉

end

end A143979.P7177839430345826296

namespace A143979

/-- `ceil(A059036(n)/atan(15))` -/
def P7177839430345826296.Spec : Prop :=
  ∀ n, P7177839430345826296.a n = A143979 (n + 1)

end A143979

/-! ## A143979.P16685573587052319530

`floor(A098352(1+n)/6)`
-/

namespace A143979.P16685573587052319530
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A098352 (1 + n) : ℚ) / 6⌋

end

end A143979.P16685573587052319530

namespace A143979

/-- `floor(A098352(1+n)/6)` -/
def P16685573587052319530.Spec : Prop :=
  ∀ n, P16685573587052319530.a n = A143979 (n + 1)

end A143979

/-! ## A143979.P1076789004321486732

`floor(A003991(n+1)/atan(12))`
-/

namespace A143979.P1076789004321486732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A003991 (n + 1) : ℝ) / Real.arctan (12 : ℝ)⌋

end

end A143979.P1076789004321486732

namespace A143979

/-- `floor(A003991(n+1)/atan(12))` -/
def P1076789004321486732.Spec : Prop :=
  ∀ n, P1076789004321486732.a n = A143979 (n + 1)

end A143979

/-! ## A143979.P11692416507808691208

`ceil(2*log2(A300182(n+1))/3)`
-/

namespace A143979.P11692416507808691208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈2 * (Real.logb 2 (A300182 (n + 1) : ℝ) / 3)⌉

end

end A143979.P11692416507808691208

namespace A143979

/-- `ceil(2*log2(A300182(n+1))/3)` -/
def P11692416507808691208.Spec : Prop :=
  ∀ n, P11692416507808691208.a n = A143979 (n + 1)

end A143979

/-! ## A143979.P16906467347580883729

`A004523(A003991(n+1))`
-/

namespace A143979.P16906467347580883729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004523 (A003991 (n + 1)).toNat

end

end A143979.P16906467347580883729

namespace A143979

/-- `A004523(A003991(n+1))` -/
def P16906467347580883729.Spec : Prop :=
  ∀ n, P16906467347580883729.a n = A143979 (n + 1)

end A143979

/-! ## A143979.P17665990472288312730

`A152467(A098352(n+1))`
-/

namespace A143979.P17665990472288312730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152467 (A098352 (n + 1)).toNat

end

end A143979.P17665990472288312730

namespace A143979

/-- `A152467(A098352(n+1))` -/
def P17665990472288312730.Spec : Prop :=
  ∀ n, P17665990472288312730.a n = A143979 (n + 1)

end A143979

/-! ## A143979.P764863009345426244

`A008615(A098352(n+1)-1)`
-/

namespace A143979.P764863009345426244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008615 (A098352 (n + 1) - 1).toNat

end

end A143979.P764863009345426244

namespace A143979

/-- `A008615(A098352(n+1)-1)` -/
def P764863009345426244.Spec : Prop :=
  ∀ n, P764863009345426244.a n = A143979 (n + 1)

end A143979

/-! ## A143979.P1481601423635503173

`A004396(A059036(n)+2)-1`
-/

namespace A143979.P1481601423635503173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004396 (A059036 n + 2).toNat - 1

end

end A143979.P1481601423635503173

namespace A143979

/-- `A004396(A059036(n)+2)-1` -/
def P1481601423635503173.Spec : Prop :=
  ∀ n, P1481601423635503173.a n = A143979 (n + 1)

end A143979

/-!
# A143980: Binomial transform of A079260.

The programs for A143980, the canonical program `A143980.P980321377614128510` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A143980 has offset 1).

The definition of A143980 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A079260, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A143980.P980321377614128510

`∑{#}[n-4, C(n+1, #+5)*A079260(#+5)]`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A143980

/-- `∑{#}[n-4, C(n+1, #+5)*A079260(#+5)]` -/
def P980321377614128510.Spec : Prop :=
  ∀ n, P980321377614128510.a n = A143980 (n + 1)

theorem P980321377614128510.correct : P980321377614128510.Spec := by
  intro n
  simp only [A143980, Nat.add_sub_cancel]

end A143980

/-! ## A143980.P7563349790719801333

`∑{p}[A000448(n+1), C(n+1, #)]`
-/

namespace A143980.P7563349790719801333
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000448 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.choose (n + 1) p

end

end A143980.P7563349790719801333

namespace A143980

/-- `∑{p}[A000448(n+1), C(n+1, #)]` -/
def P7563349790719801333.Spec : Prop :=
  ∀ n, (P7563349790719801333.a n : ℤ) = A143980 (n + 1)

end A143980

/-! ## A143980.P12920995134876517346

`Δ[A020710(Δ[A290995(n+1)])]`
-/

namespace A143980.P12920995134876517346
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290995 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020710 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A143980.P12920995134876517346

namespace A143980

/-- `Δ[A020710(Δ[A290995(n+1)])]` -/
def P12920995134876517346.Spec : Prop :=
  ∀ n, P12920995134876517346.a n = A143980 (n + 1)

end A143980

/-! ## A143980.P5572942439870580347

`∑[A306859(n)]-A099587(A187829(n+1))`
-/

namespace A143980.P5572942439870580347
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306859 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A099587 (A187829 (n + 1)).toNat

end

end A143980.P5572942439870580347

namespace A143980

/-- `∑[A306859(n)]-A099587(A187829(n+1))` -/
def P5572942439870580347.Spec : Prop :=
  ∀ n, P5572942439870580347.a n = A143980 (n + 1)

end A143980

/-! ## A143980.P16508977152865443483

`A140201(C(A161951(n+1), 5))`
-/

namespace A143980.P16508977152865443483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140201 (Nat.choose (A161951 (n + 1)).toNat 5)

end

end A143980.P16508977152865443483

namespace A143980

/-- `A140201(C(A161951(n+1), 5))` -/
def P16508977152865443483.Spec : Prop :=
  ∀ n, P16508977152865443483.a n = A143980 (n + 1)

end A143980

/-!
# A143981: The number of unigraphical partitions of 2m; that is, the number of partitions of 2m which are realizable as the degree sequence of one and only one graph (where loops are not allowed but multiple edges are allowed).

The programs for A143981, there is no canonical definition to state claims against.
-/

/-! ## A143981.P1977529657750531392

`∑[A087855(A137461(n+1))]`
-/

namespace A143981.P1977529657750531392
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087855 (A137461 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143981.P1977529657750531392

/-! ## A143981.P16691439455437430774

`A083375(A000040(n+1)*A343017(n+1))`
-/

namespace A143981.P16691439455437430774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083375 (A000040 (n + 1) * A343017 (n + 1)).toNat

end

end A143981.P16691439455437430774

/-! ## A143981.P16640445934144784397

`A122921(A278355(2*n+1)-A001006(n))`
-/

namespace A143981.P16640445934144784397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122921 (A278355 (2 * n + 1) - A001006 n).toNat

end

end A143981.P16640445934144784397

/-! ## A143981.P291859427455427084

`A018819(2*n+3)-A101455(A328432(n))`
-/

namespace A143981.P291859427455427084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018819 (2 * n + 3) - A101455 (A328432 n).toNat

end

end A143981.P291859427455427084

/-! ## A143981.P6935742775630636155

`A103677(lt[A286216(2*n+3), A000045(n)])`
-/

namespace A143981.P6935742775630636155
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286216 (2 * n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103677 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A143981.P6935742775630636155

/-!
# A143982: Binomial transform of A079261.

The programs for A143982, the canonical program `A143982.P2506306812659195953` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A143982 has offset 1).

The definition of A143982 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A079261, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A143982.P2506306812659195953

`∑{#}[n-2, C(n+1, #+3)*A079261(#+3)]`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A143982

/-- `∑{#}[n-2, C(n+1, #+3)*A079261(#+3)]` -/
def P2506306812659195953.Spec : Prop :=
  ∀ n, P2506306812659195953.a n = A143982 (n + 1)

theorem P2506306812659195953.correct : P2506306812659195953.Spec := by
  intro n
  simp only [A143982, Nat.add_sub_cancel]

end A143982

/-! ## A143982.P8972493784200742629

`A099423(A025442(n)+A016825(n))`
-/

namespace A143982.P8972493784200742629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099423 (A025442 n + A016825 n).toNat

end

end A143982.P8972493784200742629

namespace A143982

/-- `A099423(A025442(n)+A016825(n))` -/
def P8972493784200742629.Spec : Prop :=
  ∀ n, P8972493784200742629.a n = A143982 (n + 1)

end A143982

/-! ## A143982.P1435588737200868009

`Δ[A268383(2^n)]`
-/

namespace A143982.P1435588737200868009
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268383 (2 ^ n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A143982.P1435588737200868009

namespace A143982

/-- `Δ[A268383(2^n)]` -/
def P1435588737200868009.Spec : Prop :=
  ∀ n, P1435588737200868009.a n = A143982 (n + 1)

end A143982

/-! ## A143982.P8679285859860757679

`A306607(A265381(n+1))`
-/

namespace A143982.P8679285859860757679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306607 (A265381 (n + 1)).toNat

end

end A143982.P8679285859860757679

namespace A143982

/-- `A306607(A265381(n+1))` -/
def P8679285859860757679.Spec : Prop :=
  ∀ n, P8679285859860757679.a n = A143982 (n + 1)

end A143982

/-!
# A143983: Triangle T(n,k), n>=1, 1<=k<=n, read by rows, where sequence a_k of column k has a_k(0)=1, followed by (k-1)-fold 0 and a_k(n) shifts k places down under binomial transform.

The programs for A143983, there is no canonical definition to state claims against.
-/

/-! ## A143983.P10292652984308275572

`A000110(A210992(n))-A321936(A069777(n))`
-/

namespace A143983.P10292652984308275572
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000110 (A210992 n).toNat - A321936 (A069777 n).toNat

end

end A143983.P10292652984308275572

/-! ## A143983.P17180813525228537587

`A000110(A210992(n))-A025466(A126120(n))`
-/

namespace A143983.P17180813525228537587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000110 (A210992 n).toNat - A025466 (A126120 n).toNat

end

end A143983.P17180813525228537587

/-! ## A143983.P9498540416406635775

`gcd(A061358(A000105(n)), A137650(n+1))`
-/

namespace A143983.P9498540416406635775
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A061358 (A000105 n).toNat) (A137650 (n + 1))

end

end A143983.P9498540416406635775

/-! ## A143983.P10328072310151109725

`gcd(A109251(A368602(n)), A208466(n+1))`
-/

namespace A143983.P10328072310151109725
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A109251 (A368602 n).toNat) (A208466 (n + 1))

end

end A143983.P10328072310151109725

/-!
# A143984: a(0) = 0; thereafter, a(n) = (a(n - 1) - 2)^2 - n.

The programs for A143984, the canonical program `A143984.P17902868996798147111` is in `Seq.B000.C025`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A143984 has offset 0).

The definition of A143984 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(a(n-1)-2)²-n` (program `A143984.P17902868996798147111`, by `A143984.P17902868996798147111.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A143984.P17902868996798147111

`(a(n-1)-2)²-n` with `a(0)=0`

The canonical program, it is in `Seq.B000.C025`.
-/

namespace A143984

/-- `(a(n-1)-2)²-n` -/
def P17902868996798147111.Spec : Prop :=
  ∀ n, P17902868996798147111.a n = A143984 n

theorem P17902868996798147111.correct : P17902868996798147111.Spec := by
  intro n
  simp only [A143984]

end A143984

/-! ## A143984.P15411571538761809527

`(2-a(n-1))²-n` with `a(0)=0`
-/

namespace A143984.P15411571538761809527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (2 - a (n - 1)) ^ 2 - (n : ℤ)

end

end A143984.P15411571538761809527

namespace A143984

/-- `(2-a(n-1))²-n` -/
def P15411571538761809527.Spec : Prop :=
  ∀ n, P15411571538761809527.a n = A143984 n

/-- Found by the tactic `unfold_ring`. -/
theorem P15411571538761809527.correct : P15411571538761809527.Spec := by
  intro n
  simp only [A143984, Nat.add_sub_cancel, A143984.P15411571538761809527.a, A143984.P17902868996798147111.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A143984

/-! ## A143984.P17098823603887204673

`(2-a(n-1))^2-n` with `a(0)=0`
-/

namespace A143984.P17098823603887204673
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (2 - a (n - 1)) ^ 2 - (n : ℤ)

end

end A143984.P17098823603887204673

namespace A143984

/-- `(2-a(n-1))^2-n` -/
def P17098823603887204673.Spec : Prop :=
  ∀ n, P17098823603887204673.a n = A143984 n

/-- Found by the tactic `unfold_ring`. -/
theorem P17098823603887204673.correct : P17098823603887204673.Spec := by
  intro n
  simp only [A143984, Nat.add_sub_cancel, A143984.P17098823603887204673.a, A143984.P17902868996798147111.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A143984

/-! ## A143984.P5464248857003277516

`(2-a(n-1))*(2-a(n-1))-n` with `a(0)=0`
-/

namespace A143984.P5464248857003277516
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (2 - a (n - 1)) * (2 - a (n - 1)) - (n : ℤ)

end

end A143984.P5464248857003277516

namespace A143984

/-- `(2-a(n-1))*(2-a(n-1))-n` -/
def P5464248857003277516.Spec : Prop :=
  ∀ n, P5464248857003277516.a n = A143984 n

/-- Found by the tactic `unfold_ring`. -/
theorem P5464248857003277516.correct : P5464248857003277516.Spec := by
  intro n
  simp only [A143984, Nat.add_sub_cancel, A143984.P5464248857003277516.a, A143984.P17902868996798147111.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A143984

/-! ## A143984.P9012852313890082466

`A086851(n+3)+2`
-/

namespace A143984.P9012852313890082466
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086851 (n + 3) + 2

end

end A143984.P9012852313890082466

namespace A143984

/-- `A086851(n+3)+2` -/
def P9012852313890082466.Spec : Prop :=
  ∀ n, P9012852313890082466.a n = A143984 n

end A143984

/-!
# A143985: a(0) = 0; thereafter, a(n) = (a(n - 1) + 2)^2 - n.

The programs for A143985, the canonical program `A143985.P17456414753200187811` is in `Seq.B000.C025`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A143985 has offset 0).

The definition of A143985 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(a(n-1)+2)²-n` (program `A143985.P17456414753200187811`, by `A143985.P17456414753200187811.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A143985.P17456414753200187811

`(a(n-1)+2)²-n` with `a(0)=0`

The canonical program, it is in `Seq.B000.C025`.
-/

namespace A143985

/-- `(a(n-1)+2)²-n` -/
def P17456414753200187811.Spec : Prop :=
  ∀ n, P17456414753200187811.a n = A143985 n

theorem P17456414753200187811.correct : P17456414753200187811.Spec := by
  intro n
  simp only [A143985]

end A143985

/-! ## A143985.P915390750501697541

`(a(n-1)+2)^(4/2)-n` with `a(0)=0`
-/

namespace A143985.P915390750501697541
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.rec [0] fun n a =>
  (a (n - 1) + 2) ^ ((4 : ℚ) / 2 : ℝ) - (n : ℝ)

end

end A143985.P915390750501697541

namespace A143985

/-- `(a(n-1)+2)^(4/2)-n` -/
def P915390750501697541.Spec : Prop :=
  ∀ n, P915390750501697541.a n = (A143985 n : ℝ)

end A143985

/-! ## A143985.P2571682680001895691

`(a(n-1)+2)*(a(n-1)+2)-n` with `a(0)=0`
-/

namespace A143985.P2571682680001895691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (a (n - 1) + 2) * (a (n - 1) + 2) - (n : ℤ)

end

end A143985.P2571682680001895691

namespace A143985

/-- `(a(n-1)+2)*(a(n-1)+2)-n` -/
def P2571682680001895691.Spec : Prop :=
  ∀ n, P2571682680001895691.a n = A143985 n

/-- Found by the tactic `unfold_ring`. -/
theorem P2571682680001895691.correct : P2571682680001895691.Spec := by
  intro n
  simp only [A143985, Nat.add_sub_cancel, A143985.P2571682680001895691.a, A143985.P17456414753200187811.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A143985

/-!
# A143988: Numbers congruent to {5, 13} mod 18.

The programs for A143988, the canonical program `A143988.P13717096899063275259` is in `Seq.B000.C025`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A143988 has offset 1).

The definition of A143988 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A143988.anchor (n : ℕ) (hn : 1 ≤ n) : A143988 n = (Nat.nth (fun k => k % 18 ∈ ({5, 13} : Finset ℕ)) (n - 1) : ℤ)` in `Proof.A143.A143988`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A143988.P13717096899063275259

`18*n-a(n-1)` with `a(0)=5`

The canonical program, it is in `Seq.B000.C025`.
-/

namespace A143988

/-- `18*n-a(n-1)` -/
def P13717096899063275259.Spec : Prop :=
  ∀ n, P13717096899063275259.a n = A143988 (n + 1)

theorem P13717096899063275259.correct : P13717096899063275259.Spec := by
  intro n
  simp only [A143988, Nat.add_sub_cancel]

end A143988

/-! ## A143988.P2741364087966740805

`ogf((5+8x+5x^2)/(1-x-x^2+x^3))`
-/

namespace A143988.P2741364087966740805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, 8, 5] [1, -1, -1, 1] n

end

end A143988.P2741364087966740805

namespace A143988

/-- `ogf((5+8x+5x^2)/(1-x-x^2+x^3))` -/
def P2741364087966740805.Spec : Prop :=
  ∀ n, P2741364087966740805.a n = A143988 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P2741364087966740805.correct : P2741364087966740805.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A143988, Nat.add_sub_cancel, A143988.P2741364087966740805.a, A143988.P13717096899063275259.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A143988

/-! ## A143988.P8808330841604348470

`((-1)^(1+n+1)+18*(n+1)-9)/2`
-/

namespace A143988.P8808330841604348470
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((-1) ^ (1 + (n + 1)) + (18 * (n + 1) : ℤ) - 9 : ℚ) / 2

end

end A143988.P8808330841604348470

namespace A143988

/-- `((-1)^(1+n+1)+18*(n+1)-9)/2` -/
def P8808330841604348470.Spec : Prop :=
  ∀ n, P8808330841604348470.a n = (A143988 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P8808330841604348470.correct : P8808330841604348470.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A143988, Nat.add_sub_cancel, A143988.P8808330841604348470.a, A143988.P13717096899063275259.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A143988, Nat.add_sub_cancel, A143988.P8808330841604348470.a, A143988.P13717096899063275259.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A143988

/-! ## A143988.P10424110066158663457

`or(1, 4+9*n)`
-/

namespace A143988.P10424110066158663457
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (4 + 9 * n)

end

end A143988.P10424110066158663457

namespace A143988

/-- `or(1, 4+9*n)` -/
def P10424110066158663457.Spec : Prop :=
  ∀ n, (P10424110066158663457.a n : ℤ) = A143988 (n + 1)

end A143988

/-! ## A143988.P1092295568512077717

`and(9*n, -2)+5`
-/

namespace A143988.P1092295568512077717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (9 * n : ℤ) (-2) + 5

end

end A143988.P1092295568512077717

namespace A143988

/-- `and(9*n, -2)+5` -/
def P1092295568512077717.Spec : Prop :=
  ∀ n, P1092295568512077717.a n = A143988 (n + 1)

end A143988

/-! ## A143988.P13201748599746144300

`a(n-2)+18` with `a(0)=5, a(1)=13`
-/

namespace A143988.P13201748599746144300
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [5, 13] fun n a =>
  a (n - 2) + 18

end

end A143988.P13201748599746144300

namespace A143988

/-- `a(n-2)+18` -/
def P13201748599746144300.Spec : Prop :=
  ∀ n, (P13201748599746144300.a n : ℤ) = A143988 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P13201748599746144300.correct : P13201748599746144300.Spec := by
  sequence_tactic Tactics.keepers_merged [A143988] [A143988.P13201748599746144300.a, A143988.P13717096899063275259.a] []

end A143988

/-! ## A143988.P7732987969834725932

`∑[abs(a(n-2))]` with `a(0)=5, a(1)=8, a(2)=10`
-/

namespace A143988.P7732987969834725932
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [5, 8, 10] fun n f1 =>
  f1 (n - 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143988.P7732987969834725932

namespace A143988

/-- `∑[abs(a(n-2))]` -/
def P7732987969834725932.Spec : Prop :=
  ∀ n, (P7732987969834725932.a n : ℤ) = A143988 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P7732987969834725932.correct : P7732987969834725932.Spec := by
  sequence_tactic Tactics.keepers_merged [A143988] [A143988.P7732987969834725932.f1, A143988.P7732987969834725932.a, A143988.P13717096899063275259.a] []

end A143988

/-! ## A143988.P11409748239031096101

`∑[lcm(2, a(n-2))]` with `a(0)=5, a(1)=8`
-/

namespace A143988.P11409748239031096101
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [5, 8] fun n f1 =>
  Nat.lcm 2 (f1 (n - 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143988.P11409748239031096101

namespace A143988

/-- `∑[lcm(2, a(n-2))]` -/
def P11409748239031096101.Spec : Prop :=
  ∀ n, (P11409748239031096101.a n : ℤ) = A143988 (n + 1)

end A143988

/-! ## A143988.P6436233995617126477

`∑[18-a(n-1)]` with `a(0)=5, a(1)=8`
-/

namespace A143988.P6436233995617126477
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [5, 8] fun n f1 =>
  18 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143988.P6436233995617126477

namespace A143988

/-- `∑[18-a(n-1)]` -/
def P6436233995617126477.Spec : Prop :=
  ∀ n, P6436233995617126477.a n = A143988 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P6436233995617126477.correct : P6436233995617126477.Spec := by
  sequence_tactic Tactics.keepers_merged [A143988] [A143988.P6436233995617126477.f1, A143988.P6436233995617126477.a, A143988.P13717096899063275259.a] []

end A143988

/-! ## A143988.P8721617380059006095

`∑[∑[ogf((5+8x+5x^2)/(1+x))]]`
-/

namespace A143988.P8721617380059006095
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, 8, 5] [1, 1] n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143988.P8721617380059006095

namespace A143988

/-- `∑[∑[ogf((5+8x+5x^2)/(1+x))]]` -/
def P8721617380059006095.Spec : Prop :=
  ∀ n, P8721617380059006095.a n = A143988 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P8721617380059006095.correct : P8721617380059006095.Spec := by
  sequence_tactic Tactics.keepers_merged [A143988] [A143988.P8721617380059006095.f2, A143988.P8721617380059006095.f1, A143988.P8721617380059006095.a, A143988.P13717096899063275259.a] []

end A143988

/-! ## A143988.P10430986243857460235

`∑[2*(gcd(2, n)+3)]-5`
-/

namespace A143988.P10430986243857460235
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (Nat.gcd 2 n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 5

end

end A143988.P10430986243857460235

namespace A143988

/-- `∑[2*(gcd(2, n)+3)]-5` -/
def P10430986243857460235.Spec : Prop :=
  ∀ n, P10430986243857460235.a n = A143988 (n + 1)

end A143988

/-! ## A143988.P14078956135827081049

`∑[2*(5-n%2)]-5`
-/

namespace A143988.P14078956135827081049
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (5 - ((n % 2 : ℕ) : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 5

end

end A143988.P14078956135827081049

namespace A143988

/-- `∑[2*(5-n%2)]-5` -/
def P14078956135827081049.Spec : Prop :=
  ∀ n, P14078956135827081049.a n = A143988 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P14078956135827081049.correct : P14078956135827081049.Spec := by
  sequence_tactic Tactics.keepers_merged [A143988] [A143988.P14078956135827081049.f1, A143988.P14078956135827081049.a, A143988.P13717096899063275259.a] []

end A143988

/-! ## A143988.P2844561995479555674

`or(1, n)-Δ[-(2*n)²]`
-/

namespace A143988.P2844561995479555674
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -((2 * n) ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor 1 n : ℤ) - (f1 (n + 1) - f1 n)

end

end A143988.P2844561995479555674

namespace A143988

/-- `or(1, n)-Δ[-(2*n)²]` -/
def P2844561995479555674.Spec : Prop :=
  ∀ n, P2844561995479555674.a n = A143988 (n + 1)

end A143988

/-! ## A143988.P8350752147766258766

`filter[2*n+1, dr(#²+3)]`
-/

namespace A143988.P8350752147766258766
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => SequenceMachineLib.digitalRoot (f1 j ^ 2 + 3 : ℤ) = 1) n)

end

end A143988.P8350752147766258766

namespace A143988

/-- `filter[2*n+1, dr(#²+3)]` -/
def P8350752147766258766.Spec : Prop :=
  ∀ n, (P8350752147766258766.a n : ℤ) = A143988 (n + 1)

end A143988

/-! ## A143988.P17416744121158841493

`filter[2*n+1, dr(#^4)-3]`
-/

namespace A143988.P17416744121158841493
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (SequenceMachineLib.digitalRoot (f1 j ^ 4 : ℤ) : ℤ) - 3 = 1) n)

end

end A143988.P17416744121158841493

namespace A143988

/-- `filter[2*n+1, dr(#^4)-3]` -/
def P17416744121158841493.Spec : Prop :=
  ∀ n, (P17416744121158841493.a n : ℤ) = A143988 (n + 1)

end A143988

/-! ## A143988.P5345464990537389574

`5*(2*n+1)-fp[xor(1, n)]`
-/

namespace A143988.P5345464990537389574
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (5 * (2 * n + 1) : ℤ) - (SequenceMachineLib.nth (fun j => n < f1 j) 0 : ℤ)

end

end A143988.P5345464990537389574

namespace A143988

/-- `5*(2*n+1)-fp[xor(1, n)]` -/
def P5345464990537389574.Spec : Prop :=
  ∀ n, P5345464990537389574.a n = A143988 (n + 1)

end A143988

/-! ## A143988.P17555791949105905954

`∑[A168428(n)+4]`
-/

namespace A143988.P17555791949105905954
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168428 n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143988.P17555791949105905954

namespace A143988

/-- `∑[A168428(n)+4]` -/
def P17555791949105905954.Spec : Prop :=
  ∀ n, P17555791949105905954.a n = A143988 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17555791949105905954.correct : P17555791949105905954.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A143988] [A143988.P17555791949105905954.f1, A143988.P17555791949105905954.a, A143988.P13717096899063275259.a] [A168428, A168428.P17459803525817597591.a]

end A143988

/-! ## A143988.P9457313569515042302

`xor(1, A173512(n))+n`
-/

namespace A143988.P9457313569515042302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A173512 n) + (n : ℤ)

end

end A143988.P9457313569515042302

namespace A143988

/-- `xor(1, A173512(n))+n` -/
def P9457313569515042302.Spec : Prop :=
  ∀ n, P9457313569515042302.a n = A143988 (n + 1)

end A143988

/-! ## A143988.P615749226062198188

`∑[A141745(a(n-1))]` with `a(0)=5`
-/

namespace A143988.P615749226062198188
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [5] fun n f1 =>
  A141745 (f1 (n - 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143988.P615749226062198188

namespace A143988

/-- `∑[A141745(a(n-1))]` -/
def P615749226062198188.Spec : Prop :=
  ∀ n, P615749226062198188.a n = A143988 (n + 1)

end A143988

/-! ## A143988.P13391866859549388615

`∑[A259556(a(n-1))]` with `a(0)=5`
-/

namespace A143988.P13391866859549388615
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [5] fun n f1 =>
  A259556 (f1 (n - 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143988.P13391866859549388615

namespace A143988

/-- `∑[A259556(a(n-1))]` -/
def P13391866859549388615.Spec : Prop :=
  ∀ n, P13391866859549388615.a n = A143988 (n + 1)

end A143988

/-!
# A143989: Numbers having a unique representation as a sum of a prime and a square.

The programs for A143989, there is no canonical definition to state claims against.
-/

/-! ## A143989.P120974393758605514

`eq[1, A002471(n+1)]+1`
-/

namespace A143989.P120974393758605514
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002471 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A143989.P120974393758605514

/-! ## A143989.P6592483665415552905

`eq[n, n-a(A002471(n))]` with `a(0)=1`
-/

namespace A143989.P6592483665415552905
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f2 =>
  (n : ℤ) - f2 (A002471 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A143989.P6592483665415552905

/-! ## A143989.P13793173042607608002

`eq[1, A002471(A028310(n))]`
-/

namespace A143989.P13793173042607608002
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002471 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A143989.P13793173042607608002

/-! ## A143989.P12686164122471975320

`eq[1, A001045(A283183(n+1))]+1`
-/

namespace A143989.P12686164122471975320
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001045 (A283183 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A143989.P12686164122471975320

/-! ## A143989.P4404862941317484809

`eq[1, A002471(A065033(2*n))]`
-/

namespace A143989.P4404862941317484809
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002471 (A065033 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A143989.P4404862941317484809

/-! ## A143989.P13806999074452040499

`A000720(p?[A000040(n+1)*A002471(n+1)])`
-/

namespace A143989.P13806999074452040499
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) * A002471 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A143989.P13806999074452040499

/-!
# A143990: a(n) = n!*A001515(n-1) with a(0) = 1.

The programs for A143990, the canonical program `A143990.P5041620031029898674` is in `Seq.B000.C025`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A143990 has offset 0).

The definition of A143990 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A143990.P5041620031029898674

`n*(2*n-3)*a(n-1)+n*(n-1)*a(n-2)` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B000.C025`.
-/

namespace A143990

/-- `n*(2*n-3)*a(n-1)+n*(n-1)*a(n-2)` -/
def P5041620031029898674.Spec : Prop :=
  ∀ n, P5041620031029898674.a n = A143990 n

theorem P5041620031029898674.correct : P5041620031029898674.Spec := by
  intro n
  simp only [A143990]

end A143990

/-! ## A143990.P16489508396173528993

`n!*A144301(n)`
-/

namespace A143990.P16489508396173528993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) * A144301 n

end

end A143990.P16489508396173528993

namespace A143990

/-- `n!*A144301(n)` -/
def P16489508396173528993.Spec : Prop :=
  ∀ n, P16489508396173528993.a n = A143990 n

end A143990

/-! ## A143990.P18056348474060599018

`n!*A001515((n-1)%(n+1))`
-/

namespace A143990.P18056348474060599018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) * A001515 (Int.tmod ((n : ℤ) - 1) (n + 1 : ℤ)).toNat

end

end A143990.P18056348474060599018

namespace A143990

/-- `n!*A001515((n-1)%(n+1))` -/
def P18056348474060599018.Spec : Prop :=
  ∀ n, P18056348474060599018.a n = A143990 n

end A143990

/-! ## A143990.P15958495627876001304

`A000142(n)*A144301(n)`
-/

namespace A143990.P15958495627876001304
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 n * A144301 n

end

end A143990.P15958495627876001304

namespace A143990

/-- `A000142(n)*A144301(n)` -/
def P15958495627876001304.Spec : Prop :=
  ∀ n, P15958495627876001304.a n = A143990 n

end A143990

/-!
# A143991: Numerators of numbers with g.f. exp(1-(1-x)^(1/2)).

The programs for A143991, there is no canonical definition to state claims against.
-/

/-! ## A143991.P12510366719983118637

`gcd(A144301(n), A144525(n))`
-/

namespace A143991.P12510366719983118637
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A144301 n) (A144525 n)

end

end A143991.P12510366719983118637

/-! ## A143991.P5300643666581368662

`lcm(A000142(n), A144301(n))/A000142(n)`
-/

namespace A143991.P5300643666581368662
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm (A000142 n) (A144301 n) : ℚ) / (A000142 n : ℚ)

end

end A143991.P5300643666581368662

/-! ## A143991.P12925297803567808393

`A144301(n)/A001511(A041673(n))`
-/

namespace A143991.P12925297803567808393
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A144301 n : ℚ) / (A001511 (A041673 n).toNat : ℚ)

end

end A143991.P12925297803567808393

/-! ## A143991.P12355360111907646906

`A144301(n)/A177704(A018033(n))`
-/

namespace A143991.P12355360111907646906
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A144301 n : ℚ) / (A177704 (A018033 n).toNat : ℚ)

end

end A143991.P12355360111907646906

/-!
# A143993: Composite numbers n such that the sum of prime factors of n (counted with multiplicity) terminates n as a substring.

The programs for A143993, there is no canonical definition to state claims against.
-/

/-! ## A143993.P12902142439835110296

`A071173(n+2)`
-/

namespace A143993.P12902142439835110296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071173 (n + 2)

end

end A143993.P12902142439835110296

/-! ## A143993.P3010592224752806366

`record[A071173(A080513(xor(1, n)))]`
-/

namespace A143993.P3010592224752806366
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071173 (A080513 (Nat.xor 1 n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A143993.P3010592224752806366

/-! ## A143993.P6011365897628748073

`record[A071173(2-(A030451(n)-n))]`
-/

namespace A143993.P6011365897628748073
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071173 (2 - (A030451 n - (n : ℤ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A143993.P6011365897628748073

/-! ## A143993.P14103540587523710673

`record[A071173(A080513(A007599(n)))]`
-/

namespace A143993.P14103540587523710673
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071173 (A080513 (A007599 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A143993.P14103540587523710673

/-! ## A143993.P17913607000860493521

`record[A071173(A000267(A004442(n)))]`
-/

namespace A143993.P17913607000860493521
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071173 (A000267 (A004442 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A143993.P17913607000860493521

/-! ## A143993.P15892559300434463817

`record[A071173(A028920(A005408(n)))]`
-/

namespace A143993.P15892559300434463817
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071173 (A028920 (A005408 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A143993.P15892559300434463817

/-!
# A143994: Years in which there are five Tuesdays in the month of February.

The programs for A143994, there is no canonical definition to state claims against.
-/

/-! ## A143994.P10749183176264224415

`A119406(1+n)-4`
-/

namespace A143994.P10749183176264224415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119406 (1 + n) - 4

end

end A143994.P10749183176264224415

/-! ## A143994.P11731879816600615190

`A224951(n+6)`
-/

namespace A143994.P11731879816600615190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224951 (n + 6)

end

end A143994.P11731879816600615190

/-! ## A143994.P1617296661424292624

`A224949(n+6)-4`
-/

namespace A143994.P1617296661424292624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224949 (n + 6) - 4

end

end A143994.P1617296661424292624

/-! ## A143994.P2378019015679249949

`A023446(A119406(n+1))`
-/

namespace A143994.P2378019015679249949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023446 (A119406 (n + 1)).toNat

end

end A143994.P2378019015679249949

/-! ## A143994.P10994603642806589495

`A023447(A119406(n+1)+1)`
-/

namespace A143994.P10994603642806589495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023447 (A119406 (n + 1) + 1).toNat

end

end A143994.P10994603642806589495

/-! ## A143994.P1852809079813538146

`A023450(A119406(n+1)+4)`
-/

namespace A143994.P1852809079813538146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023450 (A119406 (n + 1) + 4).toNat

end

end A143994.P1852809079813538146

/-!
# A143995: Years in which there are five Thursdays in the month of February, in the Gregorian calendar.

The programs for A143995, there is no canonical definition to state claims against.
-/

/-! ## A143995.P2981160414929919099

`A143994(2+n)-4`
-/

namespace A143995.P2981160414929919099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143994 (2 + n) - 4

end

end A143995.P2981160414929919099

/-! ## A143995.P11378949901401781178

`A119406(2+n)-8`
-/

namespace A143995.P11378949901401781178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119406 (2 + n) - 8

end

end A143995.P11378949901401781178

/-! ## A143995.P17861563139339776622

`A224946(7+n)`
-/

namespace A143995.P17861563139339776622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224946 (7 + n)

end

end A143995.P17861563139339776622

/-! ## A143995.P7443865081381449156

`A224951(n+7)-4`
-/

namespace A143995.P7443865081381449156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224951 (n + 7) - 4

end

end A143995.P7443865081381449156

/-! ## A143995.P13504053063394434638

`A005843(A143994(n+2))%A119406(n+2)`
-/

namespace A143995.P13504053063394434638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A005843 (A143994 (n + 2)).toNat) (A119406 (n + 2))

end

end A143995.P13504053063394434638

/-! ## A143995.P10736424233889008700

`A023450(A119406(n+2))`
-/

namespace A143995.P10736424233889008700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023450 (A119406 (n + 2)).toNat

end

end A143995.P10736424233889008700

/-! ## A143995.P16458676096555325598

`A023446(A143994(n+2))`
-/

namespace A143995.P16458676096555325598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023446 (A143994 (n + 2)).toNat

end

end A143995.P16458676096555325598

/-!
# A143996: Rectangular array by antidiagonals: label each unit square in the first quadrant lattice by its northeast vertex (x,y) and mark squares for which (x,y) is congruent mod 4 to one of the following: (1,4), (2,2), (3,3), (4,1); then R(m,n) is the number of marked squares in the rectangle [0,m]x[0,n].

The programs for A143996, the canonical program `A143996.P11602504782333839327` is in `Seq.B000.C025`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A143996 has offset 1).

The definition of A143996 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A143996.P11602504782333839327

`floor((col(n)+1)*(row(n)-col(n)+1)/4)`

The canonical program, it is in `Seq.B000.C025`.
-/

namespace A143996

/-- `floor((col(n)+1)*(row(n)-col(n)+1)/4)` -/
def P11602504782333839327.Spec : Prop :=
  ∀ n, P11602504782333839327.a n = A143996 (n + 1)

theorem P11602504782333839327.correct : P11602504782333839327.Spec := by
  intro n
  simp only [A143996, Nat.add_sub_cancel]

end A143996

/-! ## A143996.P1713039314102172844

`floor(A143902(1+n)/2)`
-/

namespace A143996.P1713039314102172844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A143902 (1 + n) : ℚ) / 2⌋

end

end A143996.P1713039314102172844

namespace A143996

/-- `floor(A143902(1+n)/2)` -/
def P1713039314102172844.Spec : Prop :=
  ∀ n, P1713039314102172844.a n = A143996 (n + 1)

end A143996

/-! ## A143996.P4763211669878807542

`floor(A143998(1+n)/3)`
-/

namespace A143996.P4763211669878807542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A143998 (1 + n) : ℚ) / 3⌋

end

end A143996.P4763211669878807542

namespace A143996

/-- `floor(A143998(1+n)/3)` -/
def P4763211669878807542.Spec : Prop :=
  ∀ n, P4763211669878807542.a n = A143996 (n + 1)

end A143996

/-! ## A143996.P3360573192060355298

`floor(A003991(1+n)/4)`
-/

namespace A143996.P3360573192060355298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A003991 (1 + n) : ℚ) / 4⌋

end

end A143996.P3360573192060355298

namespace A143996

/-- `floor(A003991(1+n)/4)` -/
def P3360573192060355298.Spec : Prop :=
  ∀ n, P3360573192060355298.a n = A143996 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3360573192060355298.correct : P3360573192060355298.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A143996] [A143996.P3360573192060355298.a, A143996.P11602504782333839327.a] [A003991, A003991.P6365127437582401781.a]

end A143996

/-! ## A143996.P6425984682360375754

`floor((1+A059036(n))/4)`
-/

namespace A143996.P6425984682360375754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(1 + A059036 n : ℚ) / 4⌋

end

end A143996.P6425984682360375754

namespace A143996

/-- `floor((1+A059036(n))/4)` -/
def P6425984682360375754.Spec : Prop :=
  ∀ n, P6425984682360375754.a n = A143996 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6425984682360375754.correct : P6425984682360375754.Spec := by
  intro n
  simp only [A143996, Nat.add_sub_cancel, A143996.P6425984682360375754.a, A143996.P11602504782333839327.a, A059036, A059036.P14090632459187506294.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A143996

/-! ## A143996.P13924157312008460355

`A002265((col(n)+1)*(row(n)-col(n)+1))`
-/

namespace A143996.P13924157312008460355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 ((SequenceMachineLib.triCol n + 1 : ℤ) * ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1)).toNat

end

end A143996.P13924157312008460355

namespace A143996

/-- `A002265((col(n)+1)*(row(n)-col(n)+1))` -/
def P13924157312008460355.Spec : Prop :=
  ∀ n, P13924157312008460355.a n = A143996 (n + 1)

end A143996

/-! ## A143996.P8464239742344491524

`A002264(A143998(n+1))`
-/

namespace A143996.P8464239742344491524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002264 (A143998 (n + 1)).toNat

end

end A143996.P8464239742344491524

namespace A143996

/-- `A002264(A143998(n+1))` -/
def P8464239742344491524.Spec : Prop :=
  ∀ n, P8464239742344491524.a n = A143996 (n + 1)

end A143996

/-! ## A143996.P1941424392617227508

`A004526(A143902(n+1))`
-/

namespace A143996.P1941424392617227508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A143902 (n + 1)).toNat

end

end A143996.P1941424392617227508

namespace A143996

/-- `A004526(A143902(n+1))` -/
def P1941424392617227508.Spec : Prop :=
  ∀ n, P1941424392617227508.a n = A143996 (n + 1)

end A143996

/-! ## A143996.P14368368077004131039

`A110655(A003991(n+1)+1)-1`
-/

namespace A143996.P14368368077004131039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110655 (A003991 (n + 1) + 1).toNat - 1

end

end A143996.P14368368077004131039

namespace A143996

/-- `A110655(A003991(n+1)+1)-1` -/
def P14368368077004131039.Spec : Prop :=
  ∀ n, P14368368077004131039.a n = A143996 (n + 1)

end A143996

/-! ## A143996.P12819588933415014980

`A106466(or(1, A003991(n+1)))-1`
-/

namespace A143996.P12819588933415014980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106466 (Int.lor 1 (A003991 (n + 1))).toNat - 1

end

end A143996.P12819588933415014980

namespace A143996

/-- `A106466(or(1, A003991(n+1)))-1` -/
def P12819588933415014980.Spec : Prop :=
  ∀ n, P12819588933415014980.a n = A143996 (n + 1)

end A143996

/-! ## A143996.P18248993067511412255

`A003991(n+1)-A143997(n+1)`
-/

namespace A143996.P18248993067511412255
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003991 (n + 1) - A143997 (n + 1)

end

end A143996.P18248993067511412255

namespace A143996

/-- `A003991(n+1)-A143997(n+1)` -/
def P18248993067511412255.Spec : Prop :=
  ∀ n, P18248993067511412255.a n = A143996 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P18248993067511412255.correct : P18248993067511412255.Spec := by
  intro n
  simp only [A143996, Nat.add_sub_cancel, A143996.P18248993067511412255.a, A143996.P11602504782333839327.a, A003991, A003991.P6365127437582401781.a, A143997, A143997.P13229181456921939878.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A143996

/-! ## A143996.P933690164751690704

`floor(floor((A049627(n)+A049615(n))/2)/2)`
-/

namespace A143996.P933690164751690704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(⌊(A049627 n + A049615 n : ℚ) / 2⌋ : ℚ) / 2⌋

end

end A143996.P933690164751690704

namespace A143996

/-- `floor(floor((A049627(n)+A049615(n))/2)/2)` -/
def P933690164751690704.Spec : Prop :=
  ∀ n, P933690164751690704.a n = A143996 (n + 1)

end A143996

/-! ## A143996.P610608544751178610

`floor(A002260(n+1)*A004736(n+1)/4)`
-/

namespace A143996.P610608544751178610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A002260 (n + 1) * A004736 (n + 1) : ℚ) / 4⌋

end

end A143996.P610608544751178610

namespace A143996

/-- `floor(A002260(n+1)*A004736(n+1)/4)` -/
def P610608544751178610.Spec : Prop :=
  ∀ n, P610608544751178610.a n = A143996 (n + 1)

end A143996

/-! ## A143996.P11819846640612629246

`A003991(n+1)-A057353(A003991(n+1)+1)`
-/

namespace A143996.P11819846640612629246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003991 (n + 1) - A057353 (A003991 (n + 1) + 1).toNat

end

end A143996.P11819846640612629246

namespace A143996

/-- `A003991(n+1)-A057353(A003991(n+1)+1)` -/
def P11819846640612629246.Spec : Prop :=
  ∀ n, P11819846640612629246.a n = A143996 (n + 1)

end A143996

/-! ## A143996.P14489080822626165908

`A143998(n+1)+A143999(n+1)-A143997(n+1)`
-/

namespace A143996.P14489080822626165908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143998 (n + 1) + (A143999 (n + 1) - A143997 (n + 1))

end

end A143996.P14489080822626165908

namespace A143996

/-- `A143998(n+1)+A143999(n+1)-A143997(n+1)` -/
def P14489080822626165908.Spec : Prop :=
  ∀ n, P14489080822626165908.a n = A143996 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14489080822626165908.correct : P14489080822626165908.Spec := by
  intro n
  simp only [A143996, Nat.add_sub_cancel, A143996.P14489080822626165908.a, A143996.P11602504782333839327.a, A143997, A143997.P13229181456921939878.a, A143998, A143998.P9054560552346615886.a, A143999, A143999.P856917014433707653.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A143996

/-! ## A143996.P15813745702788008992

`A144001(n+1)+A144000(n+1)-A143997(n+1)`
-/

namespace A143996.P15813745702788008992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144001 (n + 1) + A144000 (n + 1) - A143997 (n + 1)

end

end A143996.P15813745702788008992

namespace A143996

/-- `A144001(n+1)+A144000(n+1)-A143997(n+1)` -/
def P15813745702788008992.Spec : Prop :=
  ∀ n, P15813745702788008992.a n = A143996 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15813745702788008992.correct : P15813745702788008992.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A143996] [A143996.P15813745702788008992.a, A143996.P11602504782333839327.a] [A143997, A143997.P13229181456921939878.a, A144000, A144000.P3669752962200550520.a, A144001, A144001.P3234559141276575693.a, A003991, A003991.P6365127437582401781.a, A010882, A010882.P12866504876025852019.a, A098352, A098352.P3707437164941693741.a]

end A143996

/-!
# A143997: Rectangular array by antidiagonals: label each unit square in the first quadrant lattice by its northeast vertex (x,y) and mark squares for which (x,y) is congruent mod 4 to one of the following: (1,4), (2,2), (3,3), (4,1); then R(m,n) is the number of UNmarked squares in the rectangle [0,m]x[0,n].

The programs for A143997, the canonical program `A143997.P13229181456921939878` is in `Seq.B000.C025`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A143997 has offset 1).

The definition of A143997 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A143997.P13229181456921939878

`(col(n)+1)*(row(n)-col(n)+1)-floor((col(n)+1)*(row(n)-col(n)+1)/4)`

The canonical program, it is in `Seq.B000.C025`.
-/

namespace A143997

/-- `(col(n)+1)*(row(n)-col(n)+1)-floor((col(n)+1)*(row(n)-col(n)+1)/4)` -/
def P13229181456921939878.Spec : Prop :=
  ∀ n, P13229181456921939878.a n = A143997 (n + 1)

theorem P13229181456921939878.correct : P13229181456921939878.Spec := by
  intro n
  simp only [A143997, Nat.add_sub_cancel]

end A143997

/-! ## A143997.P14311638540134089041

`A057353(A003991(1+n)+1)`
-/

namespace A143997.P14311638540134089041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057353 (A003991 (1 + n) + 1).toNat

end

end A143997.P14311638540134089041

namespace A143997

/-- `A057353(A003991(1+n)+1)` -/
def P14311638540134089041.Spec : Prop :=
  ∀ n, P14311638540134089041.a n = A143997 (n + 1)

end A143997

/-! ## A143997.P2597065820881066930

`A110655(3*A003991(1+n))`
-/

namespace A143997.P2597065820881066930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110655 (3 * A003991 (1 + n)).toNat

end

end A143997.P2597065820881066930

namespace A143997

/-- `A110655(3*A003991(1+n))` -/
def P2597065820881066930.Spec : Prop :=
  ∀ n, P2597065820881066930.a n = A143997 (n + 1)

end A143997

/-! ## A143997.P16862599521300697112

`A002265(3*(A003991(n+1)+1))`
-/

namespace A143997.P16862599521300697112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 (3 * (A003991 (n + 1) + 1)).toNat

end

end A143997.P16862599521300697112

namespace A143997

/-- `A002265(3*(A003991(n+1)+1))` -/
def P16862599521300697112.Spec : Prop :=
  ∀ n, P16862599521300697112.a n = A143997 (n + 1)

end A143997

/-! ## A143997.P6729495824245769705

`A003991(n+1)-A143996(n+1)`
-/

namespace A143997.P6729495824245769705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003991 (n + 1) - A143996 (n + 1)

end

end A143997.P6729495824245769705

namespace A143997

/-- `A003991(n+1)-A143996(n+1)` -/
def P6729495824245769705.Spec : Prop :=
  ∀ n, P6729495824245769705.a n = A143997 (n + 1)

end A143997

/-! ## A143997.P863517188103637395

`A143901(n+1)+A110654(A143902(n+1))`
-/

namespace A143997.P863517188103637395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143901 (n + 1) + A110654 (A143902 (n + 1)).toNat

end

end A143997.P863517188103637395

namespace A143997

/-- `A143901(n+1)+A110654(A143902(n+1))` -/
def P863517188103637395.Spec : Prop :=
  ∀ n, P863517188103637395.a n = A143997 (n + 1)

end A143997

/-! ## A143997.P5778980723401352719

`A110656(A098352(n+1)+A098352(n+1)/2)`
-/

namespace A143997.P5778980723401352719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110656 (SequenceMachineLib.roundAway ((A098352 (n + 1) : ℚ) + (A098352 (n + 1) : ℚ) / 2)).toNat

end

end A143997.P5778980723401352719

namespace A143997

/-- `A110656(A098352(n+1)+A098352(n+1)/2)` -/
def P5778980723401352719.Spec : Prop :=
  ∀ n, P5778980723401352719.a n = A143997 (n + 1)

end A143997

/-! ## A143997.P8440549621159865234

`A143998(n+1)+A143999(n+1)-A143996(n+1)`
-/

namespace A143997.P8440549621159865234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143998 (n + 1) + (A143999 (n + 1) - A143996 (n + 1))

end

end A143997.P8440549621159865234

namespace A143997

/-- `A143998(n+1)+A143999(n+1)-A143996(n+1)` -/
def P8440549621159865234.Spec : Prop :=
  ∀ n, P8440549621159865234.a n = A143997 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8440549621159865234.correct : P8440549621159865234.Spec := by
  intro n
  simp only [A143997, Nat.add_sub_cancel, A143997.P8440549621159865234.a, A143997.P13229181456921939878.a, A143996, A143996.P11602504782333839327.a, A143998, A143998.P9054560552346615886.a, A143999, A143999.P856917014433707653.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A143997

/-! ## A143997.P3950000285672742626

`A144000(n+1)+A144001(n+1)-A143996(n+1)`
-/

namespace A143997.P3950000285672742626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144000 (n + 1) + (A144001 (n + 1) - A143996 (n + 1))

end

end A143997.P3950000285672742626

namespace A143997

/-- `A144000(n+1)+A144001(n+1)-A143996(n+1)` -/
def P3950000285672742626.Spec : Prop :=
  ∀ n, P3950000285672742626.a n = A143997 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3950000285672742626.correct : P3950000285672742626.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A143997] [A143997.P3950000285672742626.a, A143997.P13229181456921939878.a] [A143996, A143996.P11602504782333839327.a, A144000, A144000.P3669752962200550520.a, A144001, A144001.P3234559141276575693.a, A003991, A003991.P6365127437582401781.a, A010882, A010882.P12866504876025852019.a, A098352, A098352.P3707437164941693741.a]

end A143997

/-! ## A143997.P6834643093513812525

`A143996(A185871(n+1))-A143996(n+1)`
-/

namespace A143997.P6834643093513812525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143996 (A185871 (n + 1)).toNat - A143996 (n + 1)

end

end A143997.P6834643093513812525

namespace A143997

/-- `A143996(A185871(n+1))-A143996(n+1)` -/
def P6834643093513812525.Spec : Prop :=
  ∀ n, P6834643093513812525.a n = A143997 (n + 1)

end A143997

/-!
# A143998: Rectangular array by antidiagonals: label each unit square in the first quadrant lattice by its northeast vertex (x,y) and mark squares for which (x,y) is congruent mod 4 to one of the following: (1,1), (2,3), (3,2), (4,0); then R(m,n) is the number of marked squares in the rectangle [0,m]x[0,n].

The programs for A143998, the canonical program `A143998.P9054560552346615886` is in `Seq.B000.C025`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A143998 has offset 1).

The definition of A143998 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A143998.P9054560552346615886

`floor(3*(col(n)+1)*(row(n)-col(n)+1)/4)`

The canonical program, it is in `Seq.B000.C025`.
-/

namespace A143998

/-- `floor(3*(col(n)+1)*(row(n)-col(n)+1)/4)` -/
def P9054560552346615886.Spec : Prop :=
  ∀ n, P9054560552346615886.a n = A143998 (n + 1)

theorem P9054560552346615886.correct : P9054560552346615886.Spec := by
  intro n
  simp only [A143998, Nat.add_sub_cancel]

end A143998

/-! ## A143998.P2440036411916309485

`floor(3*A003991(n+1)/4)`
-/

namespace A143998.P2440036411916309485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊3 * ((A003991 (n + 1) : ℚ) / 4)⌋

end

end A143998.P2440036411916309485

namespace A143998

/-- `floor(3*A003991(n+1)/4)` -/
def P2440036411916309485.Spec : Prop :=
  ∀ n, P2440036411916309485.a n = A143998 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2440036411916309485.correct : P2440036411916309485.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A143998] [A143998.P2440036411916309485.a, A143998.P9054560552346615886.a] [A003991, A003991.P6365127437582401781.a]

end A143998

/-! ## A143998.P5538815165014079272

`floor(3*A098352(n+1)/4/4)`
-/

namespace A143998.P5538815165014079272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊3 * ((A098352 (n + 1) : ℚ) / 4) / 4⌋

end

end A143998.P5538815165014079272

namespace A143998

/-- `floor(3*A098352(n+1)/4/4)` -/
def P5538815165014079272.Spec : Prop :=
  ∀ n, P5538815165014079272.a n = A143998 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5538815165014079272.correct : P5538815165014079272.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A143998] [A143998.P5538815165014079272.a, A143998.P9054560552346615886.a] [A098352, A098352.P3707437164941693741.a, A003991, A003991.P6365127437582401781.a]

end A143998

/-! ## A143998.P13737828175391014101

`A057353(A003991(n+1))`
-/

namespace A143998.P13737828175391014101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057353 (A003991 (n + 1)).toNat

end

end A143998.P13737828175391014101

namespace A143998

/-- `A057353(A003991(n+1))` -/
def P13737828175391014101.Spec : Prop :=
  ∀ n, P13737828175391014101.a n = A143998 (n + 1)

end A143998

/-! ## A143998.P5627189587075564379

`A002265(3*A003991(n+1))`
-/

namespace A143998.P5627189587075564379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 (3 * A003991 (n + 1)).toNat

end

end A143998.P5627189587075564379

namespace A143998

/-- `A002265(3*A003991(n+1))` -/
def P5627189587075564379.Spec : Prop :=
  ∀ n, P5627189587075564379.a n = A143998 (n + 1)

end A143998

/-! ## A143998.P17751081411446261993

`A003991(n+1)-A143999(n+1)`
-/

namespace A143998.P17751081411446261993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003991 (n + 1) - A143999 (n + 1)

end

end A143998.P17751081411446261993

namespace A143998

/-- `A003991(n+1)-A143999(n+1)` -/
def P17751081411446261993.Spec : Prop :=
  ∀ n, P17751081411446261993.a n = A143998 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17751081411446261993.correct : P17751081411446261993.Spec := by
  intro n
  simp only [A143998, Nat.add_sub_cancel, A143998.P17751081411446261993.a, A143998.P9054560552346615886.a, A003991, A003991.P6365127437582401781.a, A143999, A143999.P856917014433707653.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A143998

/-! ## A143998.P4620731635270909522

`A003991(n+1)-A008621(A003991(n+1)-1)`
-/

namespace A143998.P4620731635270909522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003991 (n + 1) - A008621 (A003991 (n + 1) - 1).toNat

end

end A143998.P4620731635270909522

namespace A143998

/-- `A003991(n+1)-A008621(A003991(n+1)-1)` -/
def P4620731635270909522.Spec : Prop :=
  ∀ n, P4620731635270909522.a n = A143998 (n + 1)

end A143998

/-! ## A143998.P17764199842754277922

`A003991(n+1)-A002265(A003991(n+1)+3)`
-/

namespace A143998.P17764199842754277922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003991 (n + 1) - A002265 (A003991 (n + 1) + 3).toNat

end

end A143998.P17764199842754277922

namespace A143998

/-- `A003991(n+1)-A002265(A003991(n+1)+3)` -/
def P17764199842754277922.Spec : Prop :=
  ∀ n, P17764199842754277922.a n = A143998 (n + 1)

end A143998

/-! ## A143998.P11428000258145936579

`A143996(n+1)+A143997(n+1)-A143999(n+1)`
-/

namespace A143998.P11428000258145936579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143996 (n + 1) + (A143997 (n + 1) - A143999 (n + 1))

end

end A143998.P11428000258145936579

namespace A143998

/-- `A143996(n+1)+A143997(n+1)-A143999(n+1)` -/
def P11428000258145936579.Spec : Prop :=
  ∀ n, P11428000258145936579.a n = A143998 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11428000258145936579.correct : P11428000258145936579.Spec := by
  intro n
  simp only [A143998, Nat.add_sub_cancel, A143998.P11428000258145936579.a, A143998.P9054560552346615886.a, A143996, A143996.P11602504782333839327.a, A143997, A143997.P13229181456921939878.a, A143999, A143999.P856917014433707653.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A143998

/-! ## A143998.P12795246054906227050

`A144000(n+1)+A144001(n+1)-A143999(n+1)`
-/

namespace A143998.P12795246054906227050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144000 (n + 1) + (A144001 (n + 1) - A143999 (n + 1))

end

end A143998.P12795246054906227050

namespace A143998

/-- `A144000(n+1)+A144001(n+1)-A143999(n+1)` -/
def P12795246054906227050.Spec : Prop :=
  ∀ n, P12795246054906227050.a n = A143998 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12795246054906227050.correct : P12795246054906227050.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A143998] [A143998.P12795246054906227050.a, A143998.P9054560552346615886.a] [A143999, A143999.P856917014433707653.a, A144000, A144000.P3669752962200550520.a, A144001, A144001.P3234559141276575693.a, A003991, A003991.P6365127437582401781.a, A010882, A010882.P12866504876025852019.a, A098352, A098352.P3707437164941693741.a]

end A143998

/-!
# A143999: Rectangular array by antidiagonals: label each unit square in the first quadrant lattice by its northeast vertex (x,y) and mark squares for which (x,y) is congruent mod 4 to one of the following: (1,1), (2,3), (3,2), (4,0); then R(m,n) is the number of UNmarked squares in the rectangle [0,m]x[0,n].

The programs for A143999, the canonical program `A143999.P856917014433707653` is in `Seq.B000.C025`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A143999 has offset 1).

The definition of A143999 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A143999.P856917014433707653

`(col(n)+1)*(row(n)-col(n)+1)-floor(3*(col(n)+1)*(row(n)-col(n)+1)/4)`

The canonical program, it is in `Seq.B000.C025`.
-/

namespace A143999

/-- `(col(n)+1)*(row(n)-col(n)+1)-floor(3*(col(n)+1)*(row(n)-col(n)+1)/4)` -/
def P856917014433707653.Spec : Prop :=
  ∀ n, P856917014433707653.a n = A143999 (n + 1)

theorem P856917014433707653.correct : P856917014433707653.Spec := by
  intro n
  simp only [A143999, Nat.add_sub_cancel]

end A143999

/-! ## A143999.P5900825112054328720

`ceil((col(n)+1)*(row(n)-col(n)+1)/4)`
-/

namespace A143999.P5900825112054328720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((SequenceMachineLib.triCol n + 1 : ℤ) * ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1) : ℚ) / 4⌉

end

end A143999.P5900825112054328720

namespace A143999

/-- `ceil((col(n)+1)*(row(n)-col(n)+1)/4)` -/
def P5900825112054328720.Spec : Prop :=
  ∀ n, P5900825112054328720.a n = A143999 (n + 1)

end A143999

/-! ## A143999.P17473361228563633457

`ceil(A143901(1+n)/2)`
-/

namespace A143999.P17473361228563633457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A143901 (1 + n) : ℚ) / 2⌉

end

end A143999.P17473361228563633457

namespace A143999

/-- `ceil(A143901(1+n)/2)` -/
def P17473361228563633457.Spec : Prop :=
  ∀ n, P17473361228563633457.a n = A143999 (n + 1)

end A143999

/-! ## A143999.P148352434133010412

`1+floor(A059036(n)/4)`
-/

namespace A143999.P148352434133010412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + ⌊(A059036 n : ℚ) / 4⌋

end

end A143999.P148352434133010412

namespace A143999

/-- `1+floor(A059036(n)/4)` -/
def P148352434133010412.Spec : Prop :=
  ∀ n, P148352434133010412.a n = A143999 (n + 1)

end A143999

/-! ## A143999.P17486661267394686624

`ceil(A003991(n+1)/4)`
-/

namespace A143999.P17486661267394686624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A003991 (n + 1) : ℚ) / 4⌉

end

end A143999.P17486661267394686624

namespace A143999

/-- `ceil(A003991(n+1)/4)` -/
def P17486661267394686624.Spec : Prop :=
  ∀ n, P17486661267394686624.a n = A143999 (n + 1)

end A143999

/-! ## A143999.P14180836322767518319

`A008621(A059036(n))`
-/

namespace A143999.P14180836322767518319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008621 (A059036 n).toNat

end

end A143999.P14180836322767518319

namespace A143999

/-- `A008621(A059036(n))` -/
def P14180836322767518319.Spec : Prop :=
  ∀ n, P14180836322767518319.a n = A143999 (n + 1)

end A143999

/-! ## A143999.P1824169366877774310

`A110655(A003991(n+1))`
-/

namespace A143999.P1824169366877774310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110655 (A003991 (n + 1)).toNat

end

end A143999.P1824169366877774310

namespace A143999

/-- `A110655(A003991(n+1))` -/
def P1824169366877774310.Spec : Prop :=
  ∀ n, P1824169366877774310.a n = A143999 (n + 1)

end A143999

/-! ## A143999.P7870960687083855071

`A110654(A143901(n+1))`
-/

namespace A143999.P7870960687083855071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (A143901 (n + 1)).toNat

end

end A143999.P7870960687083855071

namespace A143999

/-- `A110654(A143901(n+1))` -/
def P7870960687083855071.Spec : Prop :=
  ∀ n, P7870960687083855071.a n = A143999 (n + 1)

end A143999

/-! ## A143999.P18400355830430614217

`A004526(A143901(n+1)+1)`
-/

namespace A143999.P18400355830430614217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A143901 (n + 1) + 1).toNat

end

end A143999.P18400355830430614217

namespace A143999

/-- `A004526(A143901(n+1)+1)` -/
def P18400355830430614217.Spec : Prop :=
  ∀ n, P18400355830430614217.a n = A143999 (n + 1)

end A143999

/-! ## A143999.P16423173639160457450

`A110656(A098352(n+1)/2)`
-/

namespace A143999.P16423173639160457450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110656 (SequenceMachineLib.roundAway ((A098352 (n + 1) : ℚ) / 2)).toNat

end

end A143999.P16423173639160457450

namespace A143999

/-- `A110656(A098352(n+1)/2)` -/
def P16423173639160457450.Spec : Prop :=
  ∀ n, P16423173639160457450.a n = A143999 (n + 1)

end A143999

/-! ## A143999.P13440077789028734756

`A002265(A003991(n+1)-1)+1`
-/

namespace A143999.P13440077789028734756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 (A003991 (n + 1) - 1).toNat + 1

end

end A143999.P13440077789028734756

namespace A143999

/-- `A002265(A003991(n+1)-1)+1` -/
def P13440077789028734756.Spec : Prop :=
  ∀ n, P13440077789028734756.a n = A143999 (n + 1)

end A143999

/-! ## A143999.P4717417005854010236

`A106466(or(1, A003991(n+1)-1))`
-/

namespace A143999.P4717417005854010236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106466 (Int.lor 1 (A003991 (n + 1) - 1)).toNat

end

end A143999.P4717417005854010236

namespace A143999

/-- `A106466(or(1, A003991(n+1)-1))` -/
def P4717417005854010236.Spec : Prop :=
  ∀ n, P4717417005854010236.a n = A143999 (n + 1)

end A143999

/-! ## A143999.P5984691223282951660

`A003991(n+1)-A143998(n+1)`
-/

namespace A143999.P5984691223282951660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003991 (n + 1) - A143998 (n + 1)

end

end A143999.P5984691223282951660

namespace A143999

/-- `A003991(n+1)-A143998(n+1)` -/
def P5984691223282951660.Spec : Prop :=
  ∀ n, P5984691223282951660.a n = A143999 (n + 1)

end A143999

/-! ## A143999.P15438477977216264373

`round(round((A049627(n)+A049615(n))/2)/2)`
-/

namespace A143999.P15438477977216264373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((SequenceMachineLib.roundAway ((A049627 n + A049615 n : ℚ) / 2) : ℚ) / 2)

end

end A143999.P15438477977216264373

namespace A143999

/-- `round(round((A049627(n)+A049615(n))/2)/2)` -/
def P15438477977216264373.Spec : Prop :=
  ∀ n, P15438477977216264373.a n = A143999 (n + 1)

end A143999

/-! ## A143999.P12636112003927809950

`round(round(A002260(n+1)*A004736(n+1)/2)/2)`
-/

namespace A143999.P12636112003927809950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((SequenceMachineLib.roundAway ((A002260 (n + 1) * A004736 (n + 1) : ℚ) / 2) : ℚ) / 2)

end

end A143999.P12636112003927809950

namespace A143999

/-- `round(round(A002260(n+1)*A004736(n+1)/2)/2)` -/
def P12636112003927809950.Spec : Prop :=
  ∀ n, P12636112003927809950.a n = A143999 (n + 1)

end A143999

/-! ## A143999.P12288557846845567107

`A143996(n+1)+A143997(n+1)-A143998(n+1)`
-/

namespace A143999.P12288557846845567107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143996 (n + 1) + (A143997 (n + 1) - A143998 (n + 1))

end

end A143999.P12288557846845567107

namespace A143999

/-- `A143996(n+1)+A143997(n+1)-A143998(n+1)` -/
def P12288557846845567107.Spec : Prop :=
  ∀ n, P12288557846845567107.a n = A143999 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12288557846845567107.correct : P12288557846845567107.Spec := by
  intro n
  simp only [A143999, Nat.add_sub_cancel, A143999.P12288557846845567107.a, A143999.P856917014433707653.a, A143996, A143996.P11602504782333839327.a, A143997, A143997.P13229181456921939878.a, A143998, A143998.P9054560552346615886.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A143999

/-! ## A143999.P18162633641043247471

`A144000(n+1)+A144001(n+1)-A143998(n+1)`
-/

namespace A143999.P18162633641043247471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144000 (n + 1) + (A144001 (n + 1) - A143998 (n + 1))

end

end A143999.P18162633641043247471

namespace A143999

/-- `A144000(n+1)+A144001(n+1)-A143998(n+1)` -/
def P18162633641043247471.Spec : Prop :=
  ∀ n, P18162633641043247471.a n = A143999 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18162633641043247471.correct : P18162633641043247471.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A143999] [A143999.P18162633641043247471.a, A143999.P856917014433707653.a] [A143998, A143998.P9054560552346615886.a, A144000, A144000.P3669752962200550520.a, A144001, A144001.P3234559141276575693.a, A003991, A003991.P6365127437582401781.a, A010882, A010882.P12866504876025852019.a, A098352, A098352.P3707437164941693741.a]

end A143999

/-! ## A143999.P8620369886158993737

`A143901(A214928(A143901(n+1)²))`
-/

namespace A143999.P8620369886158993737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143901 (A214928 (A143901 (n + 1) ^ 2).toNat).toNat

end

end A143999.P8620369886158993737

namespace A143999

/-- `A143901(A214928(A143901(n+1)²))` -/
def P8620369886158993737.Spec : Prop :=
  ∀ n, P8620369886158993737.a n = A143999 (n + 1)

end A143999

