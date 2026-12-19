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
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C047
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
import Seq.B001.C011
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
import Seq.B006.C002
import Seq.B007.C000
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
# A126200: Numbers k such that k^2 is a sum of consecutive cubes larger than 1.

The programs for A126200, there is no canonical definition to state claims against.
-/

/-! ## A126200.P17861209875003318368

`filter[A343409(n+2), A123110(#)]`
-/

namespace A126200.P17861209875003318368
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343409 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A123110 (f1 j).toNat = 1) n)

end

end A126200.P17861209875003318368

/-! ## A126200.P14159326610739866744

`∩[A014132(n+1), A343409(n+1)]`
-/

namespace A126200.P14159326610739866744
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014132 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343409 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A126200.P14159326610739866744

/-!
# A126201: Number of rooted connected unlabeled planar graphs on n nodes.

The programs for A126201, there is no canonical definition to state claims against.
-/

/-! ## A126201.P6591088361099654074

`or(1, A049093(n*a(n-1)))` with `a(0)=1`
-/

namespace A126201.P6591088361099654074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.lor 1 (A049093 ((n : ℤ) * a (n - 1)).toNat)

end

end A126201.P6591088361099654074

/-! ## A126201.P18370682579300199509

`or(1, A081399(ceil(2^(n-1)*n!)))`
-/

namespace A126201.P18370682579300199509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A081399 ⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * (Nat.factorial n : ℚ)⌉.toNat)

end

end A126201.P18370682579300199509

/-!
# A126202: Number of pointed polyominoes with n cells.

The programs for A126202, there is no canonical definition to state claims against.
-/

/-! ## A126202.P16823212678253869171

`A165190(xor(8, ∏[4-2/(n+1)]-2))`
-/

namespace A126202.P16823212678253869171
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  4 - 2 / (n + 1 : ℚ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165190 (Int.xor 8 (SequenceMachineLib.roundAway (∏ j ∈ Finset.range (n + 1), f1 j - 2))).toNat

end

end A126202.P16823212678253869171

/-! ## A126202.P12135749887009825156

`A331873(A101308(n))`
-/

namespace A126202.P12135749887009825156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331873 (A101308 n).toNat

end

end A126202.P12135749887009825156

/-! ## A126202.P1197214888933793074

`A385890(A298539(n+1))`
-/

namespace A126202.P1197214888933793074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385890 (A298539 (n + 1)).toNat

end

end A126202.P1197214888933793074

/-!
# A126203: Middle number of a set of 5 consecutive integers whose sum of cubes is a square.

The programs for A126203, there is no canonical definition to state claims against.
-/

/-! ## A126203.P10264639511240168437

`A134588(A022306(n))%(9^n)`
-/

namespace A126203.P10264639511240168437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A134588 (A022306 n).toNat) (9 ^ n : ℤ)

end

end A126203.P10264639511240168437

/-!
# A126204: Least prime representable as the arithmetic mean of two other primes in n different ways.

The programs for A126204, there is no canonical definition to state claims against.
-/

/-! ## A126204.P4658552072115225896

`p?[A298990(n)]`
-/

namespace A126204.P4658552072115225896
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298990 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A126204.P4658552072115225896

/-! ## A126204.P95274441069687187

`A298990(Δ[n²])`
-/

namespace A126204.P95274441069687187
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298990 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A126204.P95274441069687187

/-! ## A126204.P13293965188238331534

`A378917(Δ[n²])%(8*a(n-1))` with `a(0)=2`
-/

namespace A126204.P13293965188238331534
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  Int.tmod (A378917 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat) (8 * a (n - 1))

end

end A126204.P13293965188238331534

/-! ## A126204.P11937210164644200906

`filter[A298990(n), A001222(#)]`
-/

namespace A126204.P11937210164644200906
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298990 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A001222 (f1 j).toNat = 1) n)

end

end A126204.P11937210164644200906

/-! ## A126204.P1411354094200429629

`filter[A298990(n), A010051(#)]`
-/

namespace A126204.P1411354094200429629
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298990 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A126204.P1411354094200429629

/-! ## A126204.P9049865980920837523

`filter[A298990(n+1), A359377(#)]`
-/

namespace A126204.P9049865980920837523
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298990 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359377 (f1 j).toNat = 1) n)

end

end A126204.P9049865980920837523

/-! ## A126204.P16130826975818576576

`filter[A298990(n+1), A373486(#)]`
-/

namespace A126204.P16130826975818576576
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298990 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373486 (f1 j).toNat = 1) n)

end

end A126204.P16130826975818576576

/-! ## A126204.P2148305686968956965

`filter[A298990(n+1), A380467(#)]`
-/

namespace A126204.P2148305686968956965
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298990 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380467 (f1 j).toNat = 1) n)

end

end A126204.P2148305686968956965

/-! ## A126204.P17680202310732155395

`filter[A298990(n), A283991(#)]`
-/

namespace A126204.P17680202310732155395
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298990 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A283991 (f1 j).toNat = 1) n)

end

end A126204.P17680202310732155395

/-! ## A126204.P16258616522227672283

`filter[A298990(n), A323153(#)]`
-/

namespace A126204.P16258616522227672283
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298990 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323153 (f1 j).toNat = 1) n)

end

end A126204.P16258616522227672283

/-! ## A126204.P26014796021963101

`filter[A298990(n+1), A080339(#)]`
-/

namespace A126204.P26014796021963101
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298990 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A080339 (f1 j).toNat = 1) n)

end

end A126204.P26014796021963101

/-! ## A126204.P17580878861351448579

`filter[A298990(n+1), A360120(#)]`
-/

namespace A126204.P17580878861351448579
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298990 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A360120 (f1 j).toNat = 1) n)

end

end A126204.P17580878861351448579

/-! ## A126204.P32838194883090202

`A073611(Δ[n²])/2`
-/

namespace A126204.P32838194883090202
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A073611 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat : ℚ) / 2

end

end A126204.P32838194883090202

/-! ## A126204.P1898452400478968234

`A216049(n+1)/A178815(n+1)`
-/

namespace A126204.P1898452400478968234
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A216049 (n + 1) : ℚ) / (A178815 (n + 1) : ℚ)

end

end A126204.P1898452400478968234

/-!
# A126205: Number of 3's in decimal expansion of 3^n, with n>=0.

The programs for A126205, the canonical program `A126205.P8861598925400809168` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A126205 has offset 0).

The definition of A126205 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 210 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A126205.P6533776373437657354

`∑{digits}[3^n, A098108(3*#)]`
-/

namespace A126205.P6533776373437657354
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A098108 (3 * x)).sum

end

end A126205.P6533776373437657354

namespace A126205

/-- `∑{digits}[3^n, A098108(3*#)]` -/
def P6533776373437657354.Spec : Prop :=
  ∀ n, P6533776373437657354.a n = A126205 n

end A126205

/-! ## A126205.P7482833756481183845

`∑{digits}[3^n, A025460(17-#)]`
-/

namespace A126205.P7482833756481183845
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A025460 (17 - x)).sum

end

end A126205.P7482833756481183845

namespace A126205

/-- `∑{digits}[3^n, A025460(17-#)]` -/
def P7482833756481183845.Spec : Prop :=
  ∀ n, P7482833756481183845.a n = A126205 n

end A126205

/-! ## A126205.P8861598925400809168

`∑{digits}[3^n, A075897(#+21)]`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A126205

/-- `∑{digits}[3^n, A075897(#+21)]` -/
def P8861598925400809168.Spec : Prop :=
  ∀ n, P8861598925400809168.a n = A126205 n

theorem P8861598925400809168.correct : P8861598925400809168.Spec := by
  intro n
  simp only [A126205]

end A126205

/-! ## A126205.P7824099455975073547

`∑{digits}[3^n, A101659(#+#)]`
-/

namespace A126205.P7824099455975073547
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A101659 (x + x)).sum

end

end A126205.P7824099455975073547

namespace A126205

/-- `∑{digits}[3^n, A101659(#+#)]` -/
def P7824099455975073547.Spec : Prop :=
  ∀ n, P7824099455975073547.a n = A126205 n

end A126205

/-! ## A126205.P14038695842645894321

`∑{digits}[3*a(n-1), A249421(#+1)]` with `a(0)=1`
-/

namespace A126205.P14038695842645894321
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  3 * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A249421 (x + 1)).sum

end

end A126205.P14038695842645894321

namespace A126205

/-- `∑{digits}[3*a(n-1), A249421(#+1)]` -/
def P14038695842645894321.Spec : Prop :=
  ∀ n, P14038695842645894321.a n = A126205 n

end A126205

/-! ## A126205.P14623691045328578416

`∑{digits}[A000244(n), A185013(#)]`
-/

namespace A126205.P14623691045328578416
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000244 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A185013 x).sum

end

end A126205.P14623691045328578416

namespace A126205

/-- `∑{digits}[A000244(n), A185013(#)]` -/
def P14623691045328578416.Spec : Prop :=
  ∀ n, P14623691045328578416.a n = A126205 n

end A126205

/-!
# A126206: Number of 4's in the decimal expansion of 4^n.

The programs for A126206, there is no canonical definition to state claims against.
-/

/-! ## A126206.P6792640601092383367

`A065715(2*n)`
-/

namespace A126206.P6792640601092383367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065715 (2 * n)

end

end A126206.P6792640601092383367

/-! ## A126206.P15504603937079454183

`A065719(2*n+1)+A065744(2*n+1)-A065744(2*n)`
-/

namespace A126206.P15504603937079454183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065719 (2 * n + 1) + (A065744 (2 * n + 1) - A065744 (2 * n))

end

end A126206.P15504603937079454183

/-! ## A126206.P14150577048225040680

`∑{digits}[4^n, A038189(A343228(#))]`
-/

namespace A126206.P14150577048225040680
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A038189 (A343228 x).toNat).sum

end

end A126206.P14150577048225040680

/-! ## A126206.P2675500961248932164

`A086012(2^n)`
-/

namespace A126206.P2675500961248932164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086012 (2 ^ n)

end

end A126206.P2675500961248932164

/-! ## A126206.P12358675357207816548

`A391900(A287955(n+1))`
-/

namespace A126206.P12358675357207816548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391900 (A287955 (n + 1)).toNat

end

end A126206.P12358675357207816548

/-!
# A126207: Number of 5's in decimal expansion of 5^n.

The programs for A126207, the canonical program `A126207.P3966340680454473781` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A126207 has offset 0).

The definition of A126207 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 144 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A126207.P5093025398340649452

`∑{digits}[A000351(n), A025441(#)]`
-/

namespace A126207.P5093025398340649452
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000351 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A025441 x).sum

end

end A126207.P5093025398340649452

namespace A126207

/-- `∑{digits}[A000351(n), A025441(#)]` -/
def P5093025398340649452.Spec : Prop :=
  ∀ n, P5093025398340649452.a n = A126207 n

end A126207

/-! ## A126207.P3966340680454473781

`∑{digits}[A000351(n), A316866(#)]`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A126207

/-- `∑{digits}[A000351(n), A316866(#)]` -/
def P3966340680454473781.Spec : Prop :=
  ∀ n, P3966340680454473781.a n = A126207 n

theorem P3966340680454473781.correct : P3966340680454473781.Spec := by
  intro n
  simp only [A126207]

end A126207

/-! ## A126207.P14167668036178557353

`∑{digits}[A000351(n), A033909(2*#)]`
-/

namespace A126207.P14167668036178557353
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000351 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A033909 (2 * x)).sum

end

end A126207.P14167668036178557353

namespace A126207

/-- `∑{digits}[A000351(n), A033909(2*#)]` -/
def P14167668036178557353.Spec : Prop :=
  ∀ n, P14167668036178557353.a n = A126207 n

end A126207

/-! ## A126207.P10747525114549470028

`∑{digits}[A000351(n), A002262(A103438(#))]`
-/

namespace A126207.P10747525114549470028
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000351 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A002262 (A103438 x).toNat).sum

end

end A126207.P10747525114549470028

namespace A126207

/-- `∑{digits}[A000351(n), A002262(A103438(#))]` -/
def P10747525114549470028.Spec : Prop :=
  ∀ n, P10747525114549470028.a n = A126207 n

end A126207

/-! ## A126207.P15482397958440432545

`∑{digits}[A000351(n), A033909(A004277(#))²]`
-/

namespace A126207.P15482397958440432545
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000351 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A033909 (A004277 x).toNat ^ 2).sum

end

end A126207.P15482397958440432545

namespace A126207

/-- `∑{digits}[A000351(n), A033909(A004277(#))²]` -/
def P15482397958440432545.Spec : Prop :=
  ∀ n, P15482397958440432545.a n = A126207 n

end A126207

/-! ## A126207.P5566462348792970185

`∑{digits}[A000351(n), A033909(A266303(#))²]`
-/

namespace A126207.P5566462348792970185
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000351 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A033909 (A266303 x).toNat ^ 2).sum

end

end A126207.P5566462348792970185

namespace A126207

/-- `∑{digits}[A000351(n), A033909(A266303(#))²]` -/
def P5566462348792970185.Spec : Prop :=
  ∀ n, P5566462348792970185.a n = A126207 n

end A126207

/-!
# A126208: Number of 6's in decimal expansion of 6^n.

The programs for A126208, the canonical program `A126208.P1909337783113813203` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A126208 has offset 0).

The definition of A126208 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 129 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A126208.P3731801312556870374

`∑{digits}[6^n, A004530(#+3)]`
-/

namespace A126208.P3731801312556870374
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A004530 (x + 3)).sum

end

end A126208.P3731801312556870374

namespace A126208

/-- `∑{digits}[6^n, A004530(#+3)]` -/
def P3731801312556870374.Spec : Prop :=
  ∀ n, P3731801312556870374.a n = A126208 n

end A126208

/-! ## A126208.P1909337783113813203

`∑{digits}[A000400(n), A011686(#)]`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A126208

/-- `∑{digits}[A000400(n), A011686(#)]` -/
def P1909337783113813203.Spec : Prop :=
  ∀ n, P1909337783113813203.a n = A126208 n

theorem P1909337783113813203.correct : P1909337783113813203.Spec := by
  intro n
  simp only [A126208]

end A126208

/-! ## A126208.P16934403747733125774

`∑{digits}[A000400(n), A316867(#)]`
-/

namespace A126208.P16934403747733125774
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000400 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A316867 x).sum

end

end A126208.P16934403747733125774

namespace A126208

/-- `∑{digits}[A000400(n), A316867(#)]` -/
def P16934403747733125774.Spec : Prop :=
  ∀ n, P16934403747733125774.a n = A126208 n

end A126208

/-! ## A126208.P10162085812458576313

`∑{digits}[A000400(n), A339169(#)]`
-/

namespace A126208.P10162085812458576313
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000400 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A339169 x).sum

end

end A126208.P10162085812458576313

namespace A126208

/-- `∑{digits}[A000400(n), A339169(#)]` -/
def P10162085812458576313.Spec : Prop :=
  ∀ n, P10162085812458576313.a n = A126208 n

end A126208

/-! ## A126208.P7858634320276397319

`∑{digits}[6^n, A069283(A175126(#))]`
-/

namespace A126208.P7858634320276397319
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A069283 (A175126 x).toNat).sum

end

end A126208.P7858634320276397319

namespace A126208

/-- `∑{digits}[6^n, A069283(A175126(#))]` -/
def P7858634320276397319.Spec : Prop :=
  ∀ n, P7858634320276397319.a n = A126208 n

end A126208

/-!
# A126209: Number of 7's in decimal expansion of 7^n.

The programs for A126209, the canonical program `A126209.P10127809837303638255` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A126209 has offset 0).

The definition of A126209 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 119 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A126209.P10127809837303638255

`∑{digits}[A000420(n), A014082(#)]`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A126209

/-- `∑{digits}[A000420(n), A014082(#)]` -/
def P10127809837303638255.Spec : Prop :=
  ∀ n, P10127809837303638255.a n = A126209 n

theorem P10127809837303638255.correct : P10127809837303638255.Spec := by
  intro n
  simp only [A126209]

end A126209

/-! ## A126209.P18190760253891857107

`∑{digits}[A000420(n), A025460(#)]`
-/

namespace A126209.P18190760253891857107
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000420 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A025460 x).sum

end

end A126209.P18190760253891857107

namespace A126209

/-- `∑{digits}[A000420(n), A025460(#)]` -/
def P18190760253891857107.Spec : Prop :=
  ∀ n, P18190760253891857107.a n = A126209 n

end A126209

/-! ## A126209.P1845864556030648917

`∑{digits}[A000420(n), A064873(#)]`
-/

namespace A126209.P1845864556030648917
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000420 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A064873 x).sum

end

end A126209.P1845864556030648917

namespace A126209

/-- `∑{digits}[A000420(n), A064873(#)]` -/
def P1845864556030648917.Spec : Prop :=
  ∀ n, P1845864556030648917.a n = A126209 n

end A126209

/-! ## A126209.P2284866262299129978

`∑{digits}[A000420(n), A151755(#)]`
-/

namespace A126209.P2284866262299129978
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000420 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A151755 x).sum

end

end A126209.P2284866262299129978

namespace A126209

/-- `∑{digits}[A000420(n), A151755(#)]` -/
def P2284866262299129978.Spec : Prop :=
  ∀ n, P2284866262299129978.a n = A126209 n

end A126209

/-! ## A126209.P11506794416803926517

`∑{digits}[A000420(n), A274635(#)]`
-/

namespace A126209.P11506794416803926517
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000420 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A274635 x).sum

end

end A126209.P11506794416803926517

namespace A126209

/-- `∑{digits}[A000420(n), A274635(#)]` -/
def P11506794416803926517.Spec : Prop :=
  ∀ n, P11506794416803926517.a n = A126209 n

end A126209

/-!
# A126210: Number of 8's in decimal expansion of 8^n.

The programs for A126210, there is no canonical definition to state claims against.
-/

/-! ## A126210.P9438820238534988614

`A065719(3*n)`
-/

namespace A126210.P9438820238534988614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065719 (3 * n)

end

end A126210.P9438820238534988614

/-! ## A126210.P14725775034874471896

`∑{digits}[A000079(3*n), A065941(#)-1]`
-/

namespace A126210.P14725775034874471896
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (3 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A065941 x - 1).sum

end

end A126210.P14725775034874471896

/-!
# A126211: Number of 9's in decimal expansion of 9^n.

The programs for A126211, the canonical program `A126211.P14481726776723616032` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A126211 has offset 0).

The definition of A126211 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 105 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A126211.P14481726776723616032

`∑{digits}[9^n, C(#, 9)]`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A126211

/-- `∑{digits}[9^n, C(#, 9)]` -/
def P14481726776723616032.Spec : Prop :=
  ∀ n, (P14481726776723616032.a n : ℤ) = A126211 n

theorem P14481726776723616032.correct : P14481726776723616032.Spec := by
  intro n
  simp only [A126211]

end A126211

/-! ## A126211.P5649080959176422733

`∑{digits}[A001019(n), A025465(#)]`
-/

namespace A126211.P5649080959176422733
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001019 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A025465 x).sum

end

end A126211.P5649080959176422733

namespace A126211

/-- `∑{digits}[A001019(n), A025465(#)]` -/
def P5649080959176422733.Spec : Prop :=
  ∀ n, P5649080959176422733.a n = A126211 n

end A126211

/-! ## A126211.P15683552767511728116

`∑{digits}[A001019(n), A036640(#)]`
-/

namespace A126211.P15683552767511728116
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001019 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A036640 x).sum

end

end A126211.P15683552767511728116

namespace A126211

/-- `∑{digits}[A001019(n), A036640(#)]` -/
def P15683552767511728116.Spec : Prop :=
  ∀ n, P15683552767511728116.a n = A126211 n

end A126211

/-! ## A126211.P9491028275336281657

`∑{digits}[A001019(n), A326469(#)]`
-/

namespace A126211.P9491028275336281657
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001019 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A326469 x).sum

end

end A126211.P9491028275336281657

namespace A126211

/-- `∑{digits}[A001019(n), A326469(#)]` -/
def P9491028275336281657.Spec : Prop :=
  ∀ n, P9491028275336281657.a n = A126211 n

end A126211

/-! ## A126211.P9700677098595276700

`∑{digits}[A074324(2*n+1)², A326469(#)]`
-/

namespace A126211.P9700677098595276700
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074324 (2 * n + 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A326469 x).sum

end

end A126211.P9700677098595276700

namespace A126211

/-- `∑{digits}[A074324(2*n+1)², A326469(#)]` -/
def P9700677098595276700.Spec : Prop :=
  ∀ n, P9700677098595276700.a n = A126211 n

end A126211

/-! ## A126211.P5299524404000624462

`∑{digits}[A074324(A016813(n)), A326469(#)]`
-/

namespace A126211.P5299524404000624462
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074324 (A016813 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A326469 x).sum

end

end A126211.P5299524404000624462

namespace A126211

/-- `∑{digits}[A074324(A016813(n)), A326469(#)]` -/
def P5299524404000624462.Spec : Prop :=
  ∀ n, P5299524404000624462.a n = A126211 n

end A126211

/-!
# A126212: a(n) = sum of the divisors of n which equal any d(k) for 1<=k<=n, where d(k) is the number of positive divisors of k.

The programs for A126212, there is no canonical definition to state claims against.
-/

/-! ## A126212.P3603973208257571058

`A367628(A328617(n+1))`
-/

namespace A126212.P3603973208257571058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367628 (A328617 (n + 1)).toNat

end

end A126212.P3603973208257571058

/-! ## A126212.P13888149258741305624

`A367628(n+1)%(A295072(2*(n+2))+1)`
-/

namespace A126212.P13888149258741305624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A367628 (n + 1)) (A295072 (2 * (n + 2)) + 1)

end

end A126212.P13888149258741305624

/-! ## A126212.P5181871888805209168

`A367628(n+1)%A229907(A016789(n))`
-/

namespace A126212.P5181871888805209168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A367628 (n + 1)) (A229907 (A016789 n).toNat)

end

end A126212.P5181871888805209168

/-! ## A126212.P3062988790346712938

`A003415(A081091(n+1))*A367628(n+1)`
-/

namespace A126212.P3062988790346712938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 (A081091 (n + 1)).toNat * A367628 (n + 1)

end

end A126212.P3062988790346712938

/-! ## A126212.P17835487765861739681

`A367628(n+1)+A185709(A324580(n+3))`
-/

namespace A126212.P17835487765861739681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367628 (n + 1) + A185709 (A324580 (n + 3)).toNat

end

end A126212.P17835487765861739681

/-!
# A126214: a(1)=1. a(n) = number of earlier terms, a(k) (for 1<=k<=n-1), where every integer coprime to a(k) and <= a(k) is also coprime to n.

The programs for A126214, there is no canonical definition to state claims against.
-/

/-! ## A126214.P2103003903719417085

`or(char[A101025(n)], A000010(n+1))`
-/

namespace A126214.P2103003903719417085
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101025 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) (A000010 (n + 1))

end

end A126214.P2103003903719417085

/-! ## A126214.P8401131155743588057

`A000010(n+1)+char[A065507(n+1)]`
-/

namespace A126214.P8401131155743588057
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065507 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n + 1) + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A126214.P8401131155743588057

/-! ## A126214.P13177786621320595169

`A000010(n+1)+char[A139206(n+1)]`
-/

namespace A126214.P13177786621320595169
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139206 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n + 1) + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A126214.P13177786621320595169

/-! ## A126214.P12790139411765846415

`A000010(n+1)+char[A261324(2*(n+1))]`
-/

namespace A126214.P12790139411765846415
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261324 (2 * (n + 1))

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n + 1) + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A126214.P12790139411765846415

/-! ## A126214.P2373372087226591559

`or(A000010(n+1), A267349(2^n-n%2))`
-/

namespace A126214.P2373372087226591559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000010 (n + 1)) (A267349 (2 ^ n - n % 2))

end

end A126214.P2373372087226591559

/-!
# A126216: Triangle read by rows: T(n,k) is the number of Schroeder paths of semilength n containing exactly k peaks but no peaks at level one (n >= 1; 0 <= k <= n-1).

The programs for A126216, the canonical program `A126216.P16893396862066242580` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A126216 has offset 1).

The definition of A126216 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A126216.P16893396862066242580

`C(row(n)+1, col(n))*C(2*(row(n)+1)-col(n), row(n)+2)/(row(n)+1)`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A126216

/-- `C(row(n)+1, col(n))*C(2*(row(n)+1)-col(n), row(n)+2)/(row(n)+1)` -/
def P16893396862066242580.Spec : Prop :=
  ∀ n, P16893396862066242580.a n = (A126216 (n + 1) : ℚ)

end A126216

/-! ## A126216.P15433082332443644046

`A133336(comp[∑[n-1]])`
-/

namespace A126216.P15433082332443644046
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133336 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A126216.P15433082332443644046

namespace A126216

/-- `A133336(comp[∑[n-1]])` -/
def P15433082332443644046.Spec : Prop :=
  ∀ n, P15433082332443644046.a n = A126216 (n + 1)

end A126216

/-! ## A126216.P8534196219076627582

`A033282(row(n)*(row(n)+3)/2-col(n)+3)`
-/

namespace A126216.P8534196219076627582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033282 (SequenceMachineLib.roundAway ((SequenceMachineLib.triRow n * (SequenceMachineLib.triRow n + 3) : ℚ) / 2 - (SequenceMachineLib.triCol n : ℚ) + 3)).toNat

end

end A126216.P8534196219076627582

namespace A126216

/-- `A033282(row(n)*(row(n)+3)/2-col(n)+3)` -/
def P8534196219076627582.Spec : Prop :=
  ∀ n, P8534196219076627582.a n = A126216 (n + 1)

end A126216

/-! ## A126216.P8451928582358346399

`A086810(A061579(n)+A003057(n+2))`
-/

namespace A126216.P8451928582358346399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086810 (A061579 n + A003057 (n + 2)).toNat

end

end A126216.P8451928582358346399

namespace A126216

/-- `A086810(A061579(n)+A003057(n+2))` -/
def P8451928582358346399.Spec : Prop :=
  ∀ n, P8451928582358346399.a n = A126216 (n + 1)

end A126216

/-! ## A126216.P18386553208143955344

`C(row(n), col(n))*C(2*(row(n)+1)-col(n), row(n)+1)/(row(n)+2)`
-/

namespace A126216.P18386553208143955344
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) * Nat.choose ((2 * (SequenceMachineLib.triRow n + 1) : ℤ) - (SequenceMachineLib.triCol n : ℤ)).toNat (SequenceMachineLib.triRow n + 1) : ℚ) / (SequenceMachineLib.triRow n + 2 : ℚ)

end

end A126216.P18386553208143955344

namespace A126216

/-- `C(row(n), col(n))*C(2*(row(n)+1)-col(n), row(n)+1)/(row(n)+2)` -/
def P18386553208143955344.Spec : Prop :=
  ∀ n, P18386553208143955344.a n = (A126216 (n + 1) : ℚ)

end A126216

/-! ## A126216.P9890534333261988419

`abs(A200171(n+1)-2)`
-/

namespace A126216.P9890534333261988419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A200171 (n + 1) - 2|

end

end A126216.P9890534333261988419

namespace A126216

/-- `abs(A200171(n+1)-2)` -/
def P9890534333261988419.Spec : Prop :=
  ∀ n, P9890534333261988419.a n = A126216 (n + 1)

end A126216

/-!
# A126217: Triangle read by rows: T(n,k) is the number of 321-avoiding permutations of {1,2,...,n} having longest increasing subsequence of length k (0<=k<=n).

The programs for A126217, the canonical program `A126217.P2537515140714382913` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A126217 has offset 0).

The definition of A126217 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A126217.P2537515140714382913

`A120730(n)²`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A126217

/-- `A120730(n)²` -/
def P2537515140714382913.Spec : Prop :=
  ∀ n, P2537515140714382913.a n = A126217 n

theorem P2537515140714382913.correct : P2537515140714382913.Spec := by
  intro n
  simp only [A126217]

end A126217

/-! ## A126217.P7809352304204009797

`A120730(n)*A156644(n)`
-/

namespace A126217.P7809352304204009797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120730 n * A156644 n

end

end A126217.P7809352304204009797

namespace A126217

/-- `A120730(n)*A156644(n)` -/
def P7809352304204009797.Spec : Prop :=
  ∀ n, P7809352304204009797.a n = A126217 n

end A126217

/-! ## A126217.P11209384288091311960

`(A097808(n)*A101688(n))²`
-/

namespace A126217.P11209384288091311960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A097808 n * A101688 n) ^ 2

end

end A126217.P11209384288091311960

namespace A126217

/-- `(A097808(n)*A101688(n))²` -/
def P11209384288091311960.Spec : Prop :=
  ∀ n, P11209384288091311960.a n = A126217 n

end A126217

/-! ## A126217.P15015832937409454350

`(A101688(n)*A156644(n))²`
-/

namespace A126217.P15015832937409454350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A101688 n * A156644 n) ^ 2

end

end A126217.P15015832937409454350

namespace A126217

/-- `(A101688(n)*A156644(n))²` -/
def P15015832937409454350.Spec : Prop :=
  ∀ n, P15015832937409454350.a n = A126217 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P15015832937409454350.correct : P15015832937409454350.Spec := by
  sequence_tactic Tactics.offset_window_closers [A126217] [A126217.P15015832937409454350.a, A126217.P2537515140714382913.a] []

end A126217

/-! ## A126217.P2636275730029524484

`(A097808(n)*A187034(n))²`
-/

namespace A126217.P2636275730029524484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A097808 n * A187034 n) ^ 2

end

end A126217.P2636275730029524484

namespace A126217

/-- `(A097808(n)*A187034(n))²` -/
def P2636275730029524484.Spec : Prop :=
  ∀ n, P2636275730029524484.a n = A126217 n

end A126217

/-! ## A126217.P16611587733999679870

`(A156644(n)*A187034(n))²`
-/

namespace A126217.P16611587733999679870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A156644 n * A187034 n) ^ 2

end

end A126217.P16611587733999679870

namespace A126217

/-- `(A156644(n)*A187034(n))²` -/
def P16611587733999679870.Spec : Prop :=
  ∀ n, P16611587733999679870.a n = A126217 n

end A126217

/-! ## A126217.P643455834465058293

`(A145362(n+1)*A156644(n))²`
-/

namespace A126217.P643455834465058293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A145362 (n + 1) * A156644 n) ^ 2

end

end A126217.P643455834465058293

namespace A126217

/-- `(A145362(n+1)*A156644(n))²` -/
def P643455834465058293.Spec : Prop :=
  ∀ n, P643455834465058293.a n = A126217 n

end A126217

/-! ## A126217.P4598607706308183112

`A053121(A185180(n+1)-1)²`
-/

namespace A126217.P4598607706308183112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053121 (A185180 (n + 1) - 1).toNat ^ 2

end

end A126217.P4598607706308183112

namespace A126217

/-- `A053121(A185180(n+1)-1)²` -/
def P4598607706308183112.Spec : Prop :=
  ∀ n, P4598607706308183112.a n = A126217 n

end A126217

/-! ## A126217.P9411687308362751447

`A002620(2*A120730(n))`
-/

namespace A126217.P9411687308362751447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002620 (2 * A120730 n).toNat

end

end A126217.P9411687308362751447

namespace A126217

/-- `A002620(2*A120730(n))` -/
def P9411687308362751447.Spec : Prop :=
  ∀ n, P9411687308362751447.a n = A126217 n

end A126217

/-! ## A126217.P4171813641386238097

`(A097808(n)*A155091(n+1))²`
-/

namespace A126217.P4171813641386238097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A097808 n * A155091 (n + 1)) ^ 2

end

end A126217.P4171813641386238097

namespace A126217

/-- `(A097808(n)*A155091(n+1))²` -/
def P4171813641386238097.Spec : Prop :=
  ∀ n, P4171813641386238097.a n = A126217 n

end A126217

/-!
# A126219: Triangle read by rows: T(n,k) is the number of binary trees (i.e., a rooted tree where each vertex has either 0, 1, or 2 children; and, when only one child is present, it is either a right child or a left child) with n edges and k pairs of adjacent vertices of outdegree 2.

The programs for A126219, there is no canonical definition to state claims against.
-/

/-! ## A126219.P17352864643669175852

`A329275((A048368(3*(n+1))-58)%(n+1))`
-/

namespace A126219.P17352864643669175852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329275 (Int.tmod (A048368 (3 * (n + 1)) - 58) (n + 1 : ℤ)).toNat

end

end A126219.P17352864643669175852

/-!
# A126220: Number of binary trees (i.e., rooted trees where each vertex has either 0, 1, or 2 children; and, when only one child is present, it is either a right child or a left child) with n edges and no adjacent vertices of outdegree 2.

The programs for A126220, there is no canonical definition to state claims against.
-/

/-! ## A126220.P18228159753131798806

`record[A126219(n)]`
-/

namespace A126220.P18228159753131798806
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126219 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A126220.P18228159753131798806

/-! ## A126220.P14029832320287278697

`A126219(lt[A358910(2*n+3), A126219(n)])`
-/

namespace A126220.P14029832320287278697
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358910 (2 * n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126219 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126219 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A126220.P14029832320287278697

/-! ## A126220.P13683368920194471221

`A136304(n)-A184954(A184954(n))`
-/

namespace A126220.P13683368920194471221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136304 n - A184954 (A184954 n).toNat

end

end A126220.P13683368920194471221

/-! ## A126220.P13271600684814193013

`A116849(n+1)-A006997(A149354(n))`
-/

namespace A126220.P13271600684814193013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116849 (n + 1) - A006997 (A149354 n).toNat

end

end A126220.P13271600684814193013

/-!
# A126221: a(n)=c(n)+c(n-1)+2*c(n-2)+4*c(n-3)+8*c(n-4)+...+2^(n-2)*c(1)+2^(n-1)*c(0), where c(k) are the Catalan numbers (A000108).

The programs for A126221, the canonical program `A126221.P15938254534647312088` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A126221 has offset 0).

The definition of A126221 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 172 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A126221.P15938254534647312088

`Δ[2^n-A158499(n)]`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A126221

/-- `Δ[2^n-A158499(n)]` -/
def P15938254534647312088.Spec : Prop :=
  ∀ n, P15938254534647312088.a n = A126221 n

theorem P15938254534647312088.correct : P15938254534647312088.Spec := by
  intro n
  simp only [A126221]

end A126221

/-! ## A126221.P1580620013966561176

`∑{#}[n, C(n, #)*A082395(#+1)]`
-/

namespace A126221.P1580620013966561176
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A082395 (k + 1)

end

end A126221.P1580620013966561176

namespace A126221

/-- `∑{#}[n, C(n, #)*A082395(#+1)]` -/
def P1580620013966561176.Spec : Prop :=
  ∀ n, P1580620013966561176.a n = A126221 n

end A126221

/-! ## A126221.P13316970090390942125

`2*a(n-1)+Δ[A120588(n)]` with `a(0)=1`
-/

namespace A126221.P13316970090390942125
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120588 n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * a (n - 1) + (f1 (n + 1) - f1 n)

end

end A126221.P13316970090390942125

namespace A126221

/-- `2*a(n-1)+Δ[A120588(n)]` -/
def P13316970090390942125.Spec : Prop :=
  ∀ n, P13316970090390942125.a n = A126221 n

end A126221

/-! ## A126221.P4641250503406003216

`2*a(n-1)-Δ[A115140(n)]` with `a(0)=1`
-/

namespace A126221.P4641250503406003216
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115140 n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * a (n - 1) - (f1 (n + 1) - f1 n)

end

end A126221.P4641250503406003216

namespace A126221

/-- `2*a(n-1)-Δ[A115140(n)]` -/
def P4641250503406003216.Spec : Prop :=
  ∀ n, P4641250503406003216.a n = A126221 n

end A126221

/-! ## A126221.P241197206348823137

`A000079(n)-Δ[A158499(n)]`
-/

namespace A126221.P241197206348823137
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158499 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n - (f1 (n + 1) - f1 n)

end

end A126221.P241197206348823137

namespace A126221

/-- `A000079(n)-Δ[A158499(n)]` -/
def P241197206348823137.Spec : Prop :=
  ∀ n, P241197206348823137.a n = A126221 n

/-- Found by the tactic `unfold_references`. -/
theorem P241197206348823137.correct : P241197206348823137.Spec := by
  intro n
  simp only [A126221, Nat.add_sub_cancel, A126221.P241197206348823137.f1, A126221.P241197206348823137.a, A126221.P15938254534647312088.f1, A126221.P15938254534647312088.a, A000079, A000079.P10855139691139572931.a, A158499, A158499.P10975260698363482242.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A126221

/-! ## A126221.P1492396229641400393

`(A014318(n)+A000108(n))/2`
-/

namespace A126221.P1492396229641400393
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A014318 n + A000108 n : ℚ) / 2

end

end A126221.P1492396229641400393

namespace A126221

/-- `(A014318(n)+A000108(n))/2` -/
def P1492396229641400393.Spec : Prop :=
  ∀ n, P1492396229641400393.a n = (A126221 n : ℚ)

end A126221

/-! ## A126221.P8245593826529697199

`∑[A011782(n)]-Δ[A158499(n)]`
-/

namespace A126221.P8245593826529697199
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158499 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (f2 (n + 1) - f2 n)

end

end A126221.P8245593826529697199

namespace A126221

/-- `∑[A011782(n)]-Δ[A158499(n)]` -/
def P8245593826529697199.Spec : Prop :=
  ∀ n, P8245593826529697199.a n = A126221 n

end A126221

/-! ## A126221.P16922586738026124419

`A011782(n+1)-Δ[A158499(n)]`
-/

namespace A126221.P16922586738026124419
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158499 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 (n + 1) - (f1 (n + 1) - f1 n)

end

end A126221.P16922586738026124419

namespace A126221

/-- `A011782(n+1)-Δ[A158499(n)]` -/
def P16922586738026124419.Spec : Prop :=
  ∀ n, P16922586738026124419.a n = A126221 n

end A126221

/-! ## A126221.P13711276156343743798

`A000108(n)+A158499(n)-A126966(n)`
-/

namespace A126221.P13711276156343743798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000108 n + (A158499 n - A126966 n)

end

end A126221.P13711276156343743798

namespace A126221

/-- `A000108(n)+A158499(n)-A126966(n)` -/
def P13711276156343743798.Spec : Prop :=
  ∀ n, P13711276156343743798.a n = A126221 n

end A126221

/-! ## A126221.P11234901724038280514

`A014318(n)+A126966(n)-A158499(n)`
-/

namespace A126221.P11234901724038280514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014318 n + (A126966 n - A158499 n)

end

end A126221.P11234901724038280514

namespace A126221

/-- `A014318(n)+A126966(n)-A158499(n)` -/
def P11234901724038280514.Spec : Prop :=
  ∀ n, P11234901724038280514.a n = A126221 n

end A126221

/-! ## A126221.P9712674411357831551

`A126966(n)-(A158499(n)+A158495(n+1))`
-/

namespace A126221.P9712674411357831551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126966 n - (A158499 n + A158495 (n + 1))

end

end A126221.P9712674411357831551

namespace A126221

/-- `A126966(n)-(A158499(n)+A158495(n+1))` -/
def P9712674411357831551.Spec : Prop :=
  ∀ n, P9712674411357831551.a n = A126221 n

end A126221

/-! ## A126221.P7293846918417741605

`abs(Δ[A247023(A000124(n))])`
-/

namespace A126221.P7293846918417741605
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247023 (A000124 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A126221.P7293846918417741605

namespace A126221

/-- `abs(Δ[A247023(A000124(n))])` -/
def P7293846918417741605.Spec : Prop :=
  ∀ n, P7293846918417741605.a n = A126221 n

end A126221

/-!
# A126222: Triangle read by rows: T(n,k) is the number of 2-Motzkin paths (i.e., Motzkin paths with blue and red level steps) without red level steps on the x-axis, having length n and k level steps (0 <= k <= n).

The programs for A126222, there is no canonical definition to state claims against.
-/

/-! ## A126222.P2128250400390177751

`A284556(6^A100749(n))`
-/

namespace A126222.P2128250400390177751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284556 (SequenceMachineLib.roundAway ((6 : ℚ) ^ (A100749 n : ℤ))).toNat

end

end A126222.P2128250400390177751

/-! ## A126222.P17124935558072960359

`A001222(A036561(A097610(n))!)`
-/

namespace A126222.P17124935558072960359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (Nat.factorial (A036561 (A097610 n).toNat).toNat)

end

end A126222.P17124935558072960359

/-! ## A126222.P2536357791387896025

`A050493(A099174(n)^A130020(n))`
-/

namespace A126222.P2536357791387896025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050493 (SequenceMachineLib.roundAway ((A099174 n : ℚ) ^ (A130020 n : ℤ))).toNat

end

end A126222.P2536357791387896025

/-! ## A126222.P13527532710378095872

`A353090(A356229(n+5)+A185951(n+1))`
-/

namespace A126222.P13527532710378095872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353090 (A356229 (n + 5) + A185951 (n + 1)).toNat

end

end A126222.P13527532710378095872

/-! ## A126222.P2529174145259259357

`A038925(A034135(n+5))%A018010(A053121(n))`
-/

namespace A126222.P2529174145259259357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A038925 (A034135 (n + 5)).toNat) (A018010 (A053121 n).toNat)

end

end A126222.P2529174145259259357

/-!
# A126223: Number of level steps in all 2-Motzkin paths (i.e., Motzkin paths with blue and red level steps) of length n, without red level steps on the x-axis.

The programs for A126223, the canonical program `A126223.P10199562759010082362` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A126223 has offset 0).

The definition of A126223 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A126223.P10199562759010082362

`2*(2*n-3)*(n²-n+1)*a(n-1)/((n+1)*(n²-3*n+3))` with `a(0)=0, a(1)=1`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A126223

/-- `2*(2*n-3)*(n²-n+1)*a(n-1)/((n+1)*(n²-3*n+3))` -/
def P10199562759010082362.Spec : Prop :=
  ∀ n, P10199562759010082362.a n = (A126223 n : ℚ)

end A126223

/-! ## A126223.P9425816774667682

`∑{#}[n, #*A126222(C(n+1, 2)+#)]`
-/

namespace A126223.P9425816774667682
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (k : ℤ) * A126222 (Nat.choose (n + 1) 2 + k)

end

end A126223.P9425816774667682

namespace A126223

/-- `∑{#}[n, #*A126222(C(n+1, 2)+#)]` -/
def P9425816774667682.Spec : Prop :=
  ∀ n, P9425816774667682.a n = A126223 n

end A126223

/-! ## A126223.P12893294602299240153

`A182027(2*n)-A000108(n)`
-/

namespace A126223.P12893294602299240153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182027 (2 * n) - A000108 n

end

end A126223.P12893294602299240153

namespace A126223

/-- `A182027(2*n)-A000108(n)` -/
def P12893294602299240153.Spec : Prop :=
  ∀ n, P12893294602299240153.a n = A126223 n

end A126223

/-! ## A126223.P2617869145109869067

`record[A138364(n)]-Δ[A120588(n)]`
-/

namespace A126223.P2617869145109869067
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138364 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120588 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - (f2 (n + 1) - f2 n)

end

end A126223.P2617869145109869067

namespace A126223

/-- `record[A138364(n)]-Δ[A120588(n)]` -/
def P2617869145109869067.Spec : Prop :=
  ∀ n, P2617869145109869067.a n = A126223 n

end A126223

/-! ## A126223.P4932789765245271058

`record[(n+1)*A097331(n)]-A000108(n)`
-/

namespace A126223.P4932789765245271058
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A097331 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A000108 n

end

end A126223.P4932789765245271058

namespace A126223

/-- `record[(n+1)*A097331(n)]-A000108(n)` -/
def P4932789765245271058.Spec : Prop :=
  ∀ n, P4932789765245271058.a n = A126223 n

end A126223

/-! ## A126223.P6398911200880699399

`A182027(2*n)+A002420(n+1)/2`
-/

namespace A126223.P6398911200880699399
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A182027 (2 * n) : ℚ) + (A002420 (n + 1) : ℚ) / 2

end

end A126223.P6398911200880699399

namespace A126223

/-- `A182027(2*n)+A002420(n+1)/2` -/
def P6398911200880699399.Spec : Prop :=
  ∀ n, P6398911200880699399.a n = (A126223 n : ℚ)

end A126223

/-! ## A126223.P9114170935588785474

`A063886(A004273(n))-A000108(n)`
-/

namespace A126223.P9114170935588785474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063886 (A004273 n).toNat - A000108 n

end

end A126223.P9114170935588785474

namespace A126223

/-- `A063886(A004273(n))-A000108(n)` -/
def P9114170935588785474.Spec : Prop :=
  ∀ n, P9114170935588785474.a n = A126223 n

end A126223

/-! ## A126223.P3868915754162712815

`A063886(A004273(n))-abs(A168491(n))`
-/

namespace A126223.P3868915754162712815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063886 (A004273 n).toNat - |A168491 n|

end

end A126223.P3868915754162712815

namespace A126223

/-- `A063886(A004273(n))-abs(A168491(n))` -/
def P3868915754162712815.Spec : Prop :=
  ∀ n, P3868915754162712815.a n = A126223 n

end A126223

/-! ## A126223.P5971847817071350716

`A037952(A004273(n))-Δ[A120588(n)]`
-/

namespace A126223.P5971847817071350716
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120588 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037952 (A004273 n).toNat - (f1 (n + 1) - f1 n)

end

end A126223.P5971847817071350716

namespace A126223

/-- `A037952(A004273(n))-Δ[A120588(n)]` -/
def P5971847817071350716.Spec : Prop :=
  ∀ n, P5971847817071350716.a n = A126223 n

end A126223

/-! ## A126223.P12523718290471821723

`A063886(A004273(n))-A208355(2*n)`
-/

namespace A126223.P12523718290471821723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063886 (A004273 n).toNat - A208355 (2 * n)

end

end A126223.P12523718290471821723

namespace A126223

/-- `A063886(A004273(n))-A208355(2*n)` -/
def P12523718290471821723.Spec : Prop :=
  ∀ n, P12523718290471821723.a n = A126223 n

end A126223

/-! ## A126223.P4336104192005296628

`A063886(A004273(n))-A097331(2*n+1)`
-/

namespace A126223.P4336104192005296628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063886 (A004273 n).toNat - A097331 (2 * n + 1)

end

end A126223.P4336104192005296628

namespace A126223

/-- `A063886(A004273(n))-A097331(2*n+1)` -/
def P4336104192005296628.Spec : Prop :=
  ∀ n, P4336104192005296628.a n = A126223 n

end A126223

/-! ## A126223.P8137847536223318732

`A065033(2*n)*A089408(2*n)-A089408(2*n+1)`
-/

namespace A126223.P8137847536223318732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 (2 * n) * A089408 (2 * n) - A089408 (2 * n + 1)

end

end A126223.P8137847536223318732

namespace A126223

/-- `A065033(2*n)*A089408(2*n)-A089408(2*n+1)` -/
def P8137847536223318732.Spec : Prop :=
  ∀ n, P8137847536223318732.a n = A126223 n

end A126223

/-! ## A126223.P17949988780472523220

`A182027(2*n)-gcd(A126930(2*n+1), A126930(2*n))`
-/

namespace A126223.P17949988780472523220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182027 (2 * n) - (Int.gcd (A126930 (2 * n + 1)) (A126930 (2 * n)) : ℤ)

end

end A126223.P17949988780472523220

namespace A126223

/-- `A182027(2*n)-gcd(A126930(2*n+1), A126930(2*n))` -/
def P17949988780472523220.Spec : Prop :=
  ∀ n, P17949988780472523220.a n = A126223 n

end A126223

/-! ## A126223.P2687446417697399686

`∑{#}[n-1, C(n-1+#, n-C(#, n-1))]`
-/

namespace A126223.P2687446417697399686
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose ((n : ℤ) - 1 + (k : ℤ)).toNat ((n : ℤ) - (Nat.choose k ((n : ℤ) - 1).toNat : ℤ)).toNat

end

end A126223.P2687446417697399686

namespace A126223

/-- `∑{#}[n-1, C(n-1+#, n-C(#, n-1))]` -/
def P2687446417697399686.Spec : Prop :=
  ∀ n, (P2687446417697399686.a n : ℤ) = A126223 n

end A126223

/-! ## A126223.P16058573266915231297

`A172068(n²)-A000108(n)`
-/

namespace A126223.P16058573266915231297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172068 (n ^ 2) - A000108 n

end

end A126223.P16058573266915231297

namespace A126223

/-- `A172068(n²)-A000108(n)` -/
def P16058573266915231297.Spec : Prop :=
  ∀ n, P16058573266915231297.a n = A126223 n

end A126223

/-! ## A126223.P5273376902056282010

`A237520(n²)-A000108(n)`
-/

namespace A126223.P5273376902056282010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237520 (n ^ 2) - A000108 n

end

end A126223.P5273376902056282010

namespace A126223

/-- `A237520(n²)-A000108(n)` -/
def P5273376902056282010.Spec : Prop :=
  ∀ n, P5273376902056282010.a n = A126223 n

end A126223

/-!
# A126224: Determinant of the n X n matrix in which the entries are 1 through n^2, spiraling inward starting with 1 in the (1,1)-entry.

The programs for A126224, the canonical program `A126224.P140867145007354023` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A126224 has offset 1).

The definition of A126224 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A126224.P140867145007354023

`4*(1-3*(n+1))*(2*(n+1)-5)*(2*(n+1)-3)*a(n-2)/(3*(n+1)-7)` with `a(0)=1, a(1)=-5`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A126224

/-- `4*(1-3*(n+1))*(2*(n+1)-5)*(2*(n+1)-3)*a(n-2)/(3*(n+1)-7)` -/
def P140867145007354023.Spec : Prop :=
  ∀ n, P140867145007354023.a n = (A126224 (n + 1) : ℚ)

end A126224

/-! ## A126224.P17780229713160054864

`A023999(1+n)*A033999(∑[n])`
-/

namespace A126224.P17780229713160054864
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023999 (1 + n) * A033999 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A126224.P17780229713160054864

namespace A126224

/-- `A023999(1+n)*A033999(∑[n])` -/
def P17780229713160054864.Spec : Prop :=
  ∀ n, P17780229713160054864.a n = A126224 (n + 1)

end A126224

/-! ## A126224.P13818337574560731927

`∏[A033999(n)]*A023999(n+1)`
-/

namespace A126224.P13818337574560731927
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∏ j ∈ Finset.range (n + 1), f1 j) * A023999 (n + 1)

end

end A126224.P13818337574560731927

namespace A126224

/-- `∏[A033999(n)]*A023999(n+1)` -/
def P13818337574560731927.Spec : Prop :=
  ∀ n, P13818337574560731927.a n = A126224 (n + 1)

end A126224

/-! ## A126224.P7504282948767694441

`A023999(n+1)*A165326(∑[n]+1)`
-/

namespace A126224.P7504282948767694441
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023999 (n + 1) * A165326 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A126224.P7504282948767694441

namespace A126224

/-- `A023999(n+1)*A165326(∑[n]+1)` -/
def P7504282948767694441.Spec : Prop :=
  ∀ n, P7504282948767694441.a n = A126224 (n + 1)

end A126224

/-! ## A126224.P7762562396667479110

`A023999(n+1)*A057079(A056000(n))`
-/

namespace A126224.P7762562396667479110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023999 (n + 1) * A057079 (A056000 n).toNat

end

end A126224.P7762562396667479110

namespace A126224

/-- `A023999(n+1)*A057079(A056000(n))` -/
def P7762562396667479110.Spec : Prop :=
  ∀ n, P7762562396667479110.a n = A126224 (n + 1)

end A126224

/-! ## A126224.P11513516928743102960

`A023999(n+1)/A033999(A008852(n+1))`
-/

namespace A126224.P11513516928743102960
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A023999 (n + 1) : ℚ) / (A033999 (A008852 (n + 1)).toNat : ℚ)

end

end A126224.P11513516928743102960

namespace A126224

/-- `A023999(n+1)/A033999(A008852(n+1))` -/
def P11513516928743102960.Spec : Prop :=
  ∀ n, P11513516928743102960.a n = (A126224 (n + 1) : ℚ)

end A126224

/-!
# A126227: Mersenne prime A000668(n+1) mod A000668(n).

The programs for A126227, there is no canonical definition to state claims against.
-/

/-! ## A126227.P7738456762656988142

`A000668(n+2)%A000668(n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A126227.P7738456762656988142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000668 (n + 2)) (A000668 (n + 1))

end

end A126227.P7738456762656988142

/-! ## A126227.P15549664870130265551

`(2^A000043(n+2)-1)%(2^A000043(n+1)-1)`
-/

namespace A126227.P15549664870130265551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A000043 (n + 2) : ℤ) - 1)) (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A000043 (n + 1) : ℤ) - 1))

end

end A126227.P15549664870130265551

/-! ## A126227.P1469407317823943029

`A000225(A134458(n+1)%A000043(n+1))`
-/

namespace A126227.P1469407317823943029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 (Int.tmod (A134458 (n + 1)) (A000043 (n + 1))).toNat

end

end A126227.P1469407317823943029

/-! ## A126227.P18182195252203619677

`floor(ratio[A239546(n+1)])`
-/

namespace A126227.P18182195252203619677
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239546 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(f1 (n + 1) : ℚ) / (f1 n : ℚ)⌋

end

end A126227.P18182195252203619677

/-! ## A126227.P2972248203216087709

`floor(ratio[A256438(n+1)])`
-/

namespace A126227.P2972248203216087709
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256438 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(f1 (n + 1) : ℚ) / (f1 n : ℚ)⌋

end

end A126227.P2972248203216087709

/-!
# A126228: Odd interprimes divisible by 5.

The programs for A126228, the canonical program `A126228.P10548584371251965187` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A126228 has offset 1).

The definition of A126228 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2967 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A126228.P10548584371251965187

`∩[10*n+5, A072569(n+2)]`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A126228

/-- `∩[10*n+5, A072569(n+2)]` -/
def P10548584371251965187.Spec : Prop :=
  ∀ n, (P10548584371251965187.a n : ℤ) = A126228 (n + 1)

theorem P10548584371251965187.correct : P10548584371251965187.Spec := by
  intro n
  simp only [A126228, Nat.add_sub_cancel]

end A126228

/-! ## A126228.P1914049352165075312

`∩[10*n+5, A024675(n+2)]`
-/

namespace A126228.P1914049352165075312
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10 * n + 5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024675 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A126228.P1914049352165075312

namespace A126228

/-- `∩[10*n+5, A024675(n+2)]` -/
def P1914049352165075312.Spec : Prop :=
  ∀ n, (P1914049352165075312.a n : ℤ) = A126228 (n + 1)

end A126228

/-! ## A126228.P12264337829797116459

`∩[A017329(n), A162800(n)]`
-/

namespace A126228.P12264337829797116459
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017329 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162800 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A126228.P12264337829797116459

namespace A126228

/-- `∩[A017329(n), A162800(n)]` -/
def P12264337829797116459.Spec : Prop :=
  ∀ n, (P12264337829797116459.a n : ℤ) = A126228 (n + 1)

end A126228

/-! ## A126228.P3675605240112469683

`∩[A024675(n+1), A017329(n)]`
-/

namespace A126228.P3675605240112469683
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024675 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017329 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A126228.P3675605240112469683

namespace A126228

/-- `∩[A024675(n+1), A017329(n)]` -/
def P3675605240112469683.Spec : Prop :=
  ∀ n, (P3675605240112469683.a n : ℤ) = A126228 (n + 1)

end A126228

/-! ## A126228.P6670807900821463877

`∩[A072569(n+1), A017329(n)]`
-/

namespace A126228.P6670807900821463877
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072569 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017329 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A126228.P6670807900821463877

namespace A126228

/-- `∩[A072569(n+1), A017329(n)]` -/
def P6670807900821463877.Spec : Prop :=
  ∀ n, (P6670807900821463877.a n : ℤ) = A126228 (n + 1)

end A126228

/-! ## A126228.P9527692577800614091

`∩[A162735(n+1), A017329(n)]`
-/

namespace A126228.P9527692577800614091
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162735 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017329 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A126228.P9527692577800614091

namespace A126228

/-- `∩[A162735(n+1), A017329(n)]` -/
def P9527692577800614091.Spec : Prop :=
  ∀ n, (P9527692577800614091.a n : ℤ) = A126228 (n + 1)

end A126228

/-! ## A126228.P14890835106722880981

`∩[A088648(n+1), A162800(n)]`
-/

namespace A126228.P14890835106722880981
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088648 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162800 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A126228.P14890835106722880981

namespace A126228

/-- `∩[A088648(n+1), A162800(n)]` -/
def P14890835106722880981.Spec : Prop :=
  ∀ n, (P14890835106722880981.a n : ℤ) = A126228 (n + 1)

end A126228

/-! ## A126228.P12856972990899225187

`∩[A024675(n+1), A088648(n+1)]`
-/

namespace A126228.P12856972990899225187
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024675 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088648 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A126228.P12856972990899225187

namespace A126228

/-- `∩[A024675(n+1), A088648(n+1)]` -/
def P12856972990899225187.Spec : Prop :=
  ∀ n, (P12856972990899225187.a n : ℤ) = A126228 (n + 1)

end A126228

/-! ## A126228.P10242312030974070000

`∩[A072569(n+1), A088648(n+1)]`
-/

namespace A126228.P10242312030974070000
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072569 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088648 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A126228.P10242312030974070000

namespace A126228

/-- `∩[A072569(n+1), A088648(n+1)]` -/
def P10242312030974070000.Spec : Prop :=
  ∀ n, (P10242312030974070000.a n : ℤ) = A126228 (n + 1)

end A126228

/-! ## A126228.P4073852713390597144

`∩[A072569(n+1), A277592(n+1)]`
-/

namespace A126228.P4073852713390597144
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072569 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277592 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A126228.P4073852713390597144

namespace A126228

/-- `∩[A072569(n+1), A277592(n+1)]` -/
def P4073852713390597144.Spec : Prop :=
  ∀ n, (P4073852713390597144.a n : ℤ) = A126228 (n + 1)

end A126228

/-! ## A126228.P13569825242803202967

`∩[A072569(n+1), A121025(n+1)]`
-/

namespace A126228.P13569825242803202967
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072569 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121025 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A126228.P13569825242803202967

namespace A126228

/-- `∩[A072569(n+1), A121025(n+1)]` -/
def P13569825242803202967.Spec : Prop :=
  ∀ n, (P13569825242803202967.a n : ℤ) = A126228 (n + 1)

end A126228

/-! ## A126228.P4711483522321384842

`∩[A072569(n+1), A008587(n)]`
-/

namespace A126228.P4711483522321384842
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072569 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008587 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A126228.P4711483522321384842

namespace A126228

/-- `∩[A072569(n+1), A008587(n)]` -/
def P4711483522321384842.Spec : Prop :=
  ∀ n, (P4711483522321384842.a n : ℤ) = A126228 (n + 1)

end A126228

/-! ## A126228.P17174841054927147363

`∩[A072569(n+1), A008706(n)]`
-/

namespace A126228.P17174841054927147363
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072569 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008706 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A126228.P17174841054927147363

namespace A126228

/-- `∩[A072569(n+1), A008706(n)]` -/
def P17174841054927147363.Spec : Prop :=
  ∀ n, (P17174841054927147363.a n : ℤ) = A126228 (n + 1)

end A126228

/-! ## A126228.P7270089984603270518

`∩[A072569(n+1), A135042(n)]`
-/

namespace A126228.P7270089984603270518
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072569 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135042 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A126228.P7270089984603270518

namespace A126228

/-- `∩[A072569(n+1), A135042(n)]` -/
def P7270089984603270518.Spec : Prop :=
  ∀ n, (P7270089984603270518.a n : ℤ) = A126228 (n + 1)

end A126228

/-! ## A126228.P12075262019508488391

`∩[A072569(n+1), A168101(n)]`
-/

namespace A126228.P12075262019508488391
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072569 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168101 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A126228.P12075262019508488391

namespace A126228

/-- `∩[A072569(n+1), A168101(n)]` -/
def P12075262019508488391.Spec : Prop :=
  ∀ n, (P12075262019508488391.a n : ℤ) = A126228 (n + 1)

end A126228

/-! ## A126228.P1764504333830161138

`∩[A072569(n+1), A167179(n+1)]`
-/

namespace A126228.P1764504333830161138
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072569 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167179 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A126228.P1764504333830161138

namespace A126228

/-- `∩[A072569(n+1), A167179(n+1)]` -/
def P1764504333830161138.Spec : Prop :=
  ∀ n, (P1764504333830161138.a n : ℤ) = A126228 (n + 1)

end A126228

/-! ## A126228.P10894475249173421431

`∩[A072569(n+1), A335365(n+1)]`
-/

namespace A126228.P10894475249173421431
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072569 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335365 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A126228.P10894475249173421431

namespace A126228

/-- `∩[A072569(n+1), A335365(n+1)]` -/
def P10894475249173421431.Spec : Prop :=
  ∀ n, (P10894475249173421431.a n : ℤ) = A126228 (n + 1)

end A126228

/-! ## A126228.P616346076086512494

`∩[A072569(n+1), A357778(n+1)]`
-/

namespace A126228.P616346076086512494
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072569 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357778 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A126228.P616346076086512494

namespace A126228

/-- `∩[A072569(n+1), A357778(n+1)]` -/
def P616346076086512494.Spec : Prop :=
  ∀ n, (P616346076086512494.a n : ℤ) = A126228 (n + 1)

end A126228

/-! ## A126228.P11206213223130492022

`∩[A008592(2*n+1), A001043(n+2)]/2`
-/

namespace A126228.P11206213223130492022
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008592 (2 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001043 (n + 2)

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℚ) / 2

end

end A126228.P11206213223130492022

namespace A126228

/-- `∩[A008592(2*n+1), A001043(n+2)]/2` -/
def P11206213223130492022.Spec : Prop :=
  ∀ n, P11206213223130492022.a n = (A126228 (n + 1) : ℚ)

end A126228

/-!
# A126229: Odd interprimes divisible by 7.

The programs for A126229, the canonical program `A126229.P16729156060540235766` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A126229 has offset 1).

The definition of A126229 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 722 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A126229.P175158741082342599

`∩[A072569(n+1), A147587(n)]`
-/

namespace A126229.P175158741082342599
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072569 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147587 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A126229.P175158741082342599

namespace A126229

/-- `∩[A072569(n+1), A147587(n)]` -/
def P175158741082342599.Spec : Prop :=
  ∀ n, (P175158741082342599.a n : ℤ) = A126229 (n + 1)

end A126229

/-! ## A126229.P6433985627949967342

`∩[A147587(n), A162800(n)]`
-/

namespace A126229.P6433985627949967342
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147587 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162800 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A126229.P6433985627949967342

namespace A126229

/-- `∩[A147587(n), A162800(n)]` -/
def P6433985627949967342.Spec : Prop :=
  ∀ n, (P6433985627949967342.a n : ℤ) = A126229 (n + 1)

end A126229

/-! ## A126229.P16942419995795085382

`∩[A024675(n+1), A147587(n)]`
-/

namespace A126229.P16942419995795085382
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024675 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147587 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A126229.P16942419995795085382

namespace A126229

/-- `∩[A024675(n+1), A147587(n)]` -/
def P16942419995795085382.Spec : Prop :=
  ∀ n, (P16942419995795085382.a n : ℤ) = A126229 (n + 1)

end A126229

/-! ## A126229.P3389819440531310907

`∩[A162735(n+1), A147587(n)]`
-/

namespace A126229.P3389819440531310907
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162735 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147587 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A126229.P3389819440531310907

namespace A126229

/-- `∩[A162735(n+1), A147587(n)]` -/
def P3389819440531310907.Spec : Prop :=
  ∀ n, (P3389819440531310907.a n : ℤ) = A126229 (n + 1)

end A126229

/-! ## A126229.P16729156060540235766

`record[A000265(7*A165298(n+1))]`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A126229

/-- `record[A000265(7*A165298(n+1))]` -/
def P16729156060540235766.Spec : Prop :=
  ∀ n, P16729156060540235766.a n = A126229 (n + 1)

theorem P16729156060540235766.correct : P16729156060540235766.Spec := by
  intro n
  simp only [A126229, Nat.add_sub_cancel]

end A126229

/-! ## A126229.P14240681899355294157

`∩[A145025(n+1), A147587(n)]`
-/

namespace A126229.P14240681899355294157
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145025 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147587 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A126229.P14240681899355294157

namespace A126229

/-- `∩[A145025(n+1), A147587(n)]` -/
def P14240681899355294157.Spec : Prop :=
  ∀ n, (P14240681899355294157.a n : ℤ) = A126229 (n + 1)

end A126229

/-! ## A126229.P5065125381732360449

`∩[A072569(n+1), A008589(n)]`
-/

namespace A126229.P5065125381732360449
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072569 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008589 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A126229.P5065125381732360449

namespace A126229

/-- `∩[A072569(n+1), A008589(n)]` -/
def P5065125381732360449.Spec : Prop :=
  ∀ n, (P5065125381732360449.a n : ℤ) = A126229 (n + 1)

end A126229

/-! ## A126229.P3000723078591293581

`∩[A008589(2*n+1), A024675(n+2)]`
-/

namespace A126229.P3000723078591293581
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008589 (2 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024675 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A126229.P3000723078591293581

namespace A126229

/-- `∩[A008589(2*n+1), A024675(n+2)]` -/
def P3000723078591293581.Spec : Prop :=
  ∀ n, (P3000723078591293581.a n : ℤ) = A126229 (n + 1)

end A126229

/-! ## A126229.P14305983632440065672

`record[A093178(7*A165298(n+1))]`
-/

namespace A126229.P14305983632440065672
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093178 (7 * A165298 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A126229.P14305983632440065672

namespace A126229

/-- `record[A093178(7*A165298(n+1))]` -/
def P14305983632440065672.Spec : Prop :=
  ∀ n, P14305983632440065672.a n = A126229 (n + 1)

end A126229

/-! ## A126229.P12951812137830011018

`∩[A072569(n+1), A316991(n+1)]`
-/

namespace A126229.P12951812137830011018
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072569 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316991 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A126229.P12951812137830011018

namespace A126229

/-- `∩[A072569(n+1), A316991(n+1)]` -/
def P12951812137830011018.Spec : Prop :=
  ∀ n, (P12951812137830011018.a n : ℤ) = A126229 (n + 1)

end A126229

/-!
# A126230: Odd interprimes divisible by 11.

The programs for A126230, the canonical program `A126230.P13060830671227857084` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A126230 has offset 1).

The definition of A126230 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1078 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A126230.P13060830671227857084

`∩[11*n, A072569(n+2)]`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A126230

/-- `∩[11*n, A072569(n+2)]` -/
def P13060830671227857084.Spec : Prop :=
  ∀ n, (P13060830671227857084.a n : ℤ) = A126230 (n + 1)

theorem P13060830671227857084.correct : P13060830671227857084.Spec := by
  intro n
  simp only [A126230, Nat.add_sub_cancel]

end A126230

/-! ## A126230.P13625279801784099987

`∩[A072569(n+1), A008593(n)]`
-/

namespace A126230.P13625279801784099987
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072569 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008593 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A126230.P13625279801784099987

namespace A126230

/-- `∩[A072569(n+1), A008593(n)]` -/
def P13625279801784099987.Spec : Prop :=
  ∀ n, (P13625279801784099987.a n : ℤ) = A126230 (n + 1)

end A126230

/-! ## A126230.P4648369054322658787

`∩[A072569(n+1), A314159(n)]`
-/

namespace A126230.P4648369054322658787
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072569 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A314159 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A126230.P4648369054322658787

namespace A126230

/-- `∩[A072569(n+1), A314159(n)]` -/
def P4648369054322658787.Spec : Prop :=
  ∀ n, (P4648369054322658787.a n : ℤ) = A126230 (n + 1)

end A126230

/-! ## A126230.P17857895093588826099

`∩[A072569(n+1), A301708(n)]`
-/

namespace A126230.P17857895093588826099
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072569 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A301708 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A126230.P17857895093588826099

namespace A126230

/-- `∩[A072569(n+1), A301708(n)]` -/
def P17857895093588826099.Spec : Prop :=
  ∀ n, (P17857895093588826099.a n : ℤ) = A126230 (n + 1)

end A126230

/-! ## A126230.P14982995908664834695

`∩[A072569(n+1), A315446(n)]`
-/

namespace A126230.P14982995908664834695
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072569 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A315446 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A126230.P14982995908664834695

namespace A126230

/-- `∩[A072569(n+1), A315446(n)]` -/
def P14982995908664834695.Spec : Prop :=
  ∀ n, (P14982995908664834695.a n : ℤ) = A126230 (n + 1)

end A126230

/-!
# A126231: Odd interprimes divisible by 19.

The programs for A126231, the canonical program `A126231.P14606811340677459492` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A126231 has offset 1).

The definition of A126231 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 609 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A126231.P14606811340677459492

`∩[19*n, A072569(n+2)]`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A126231

/-- `∩[19*n, A072569(n+2)]` -/
def P14606811340677459492.Spec : Prop :=
  ∀ n, (P14606811340677459492.a n : ℤ) = A126231 (n + 1)

theorem P14606811340677459492.correct : P14606811340677459492.Spec := by
  intro n
  simp only [A126231, Nat.add_sub_cancel]

end A126231

/-! ## A126231.P3930526774204575393

`∩[A072569(n+1), A008601(n)]`
-/

namespace A126231.P3930526774204575393
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072569 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008601 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A126231.P3930526774204575393

namespace A126231

/-- `∩[A072569(n+1), A008601(n)]` -/
def P3930526774204575393.Spec : Prop :=
  ∀ n, (P3930526774204575393.a n : ℤ) = A126231 (n + 1)

end A126231

/-! ## A126231.P8794540454992182147

`∩[A008601(A020742(n)), A162800(n)]`
-/

namespace A126231.P8794540454992182147
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008601 (A020742 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162800 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A126231.P8794540454992182147

namespace A126231

/-- `∩[A008601(A020742(n)), A162800(n)]` -/
def P8794540454992182147.Spec : Prop :=
  ∀ n, (P8794540454992182147.a n : ℤ) = A126231 (n + 1)

end A126231

/-! ## A126231.P5778931017910044380

`∩[A024675(n+1), A008601(A004273(n))]`
-/

namespace A126231.P5778931017910044380
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024675 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008601 (A004273 n).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A126231.P5778931017910044380

namespace A126231

/-- `∩[A024675(n+1), A008601(A004273(n))]` -/
def P5778931017910044380.Spec : Prop :=
  ∀ n, (P5778931017910044380.a n : ℤ) = A126231 (n + 1)

end A126231

/-! ## A126231.P10058625115914014676

`∩[A024675(n+1), A008601(A020742(n))]`
-/

namespace A126231.P10058625115914014676
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024675 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008601 (A020742 n).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A126231.P10058625115914014676

namespace A126231

/-- `∩[A024675(n+1), A008601(A020742(n))]` -/
def P10058625115914014676.Spec : Prop :=
  ∀ n, (P10058625115914014676.a n : ℤ) = A126231 (n + 1)

end A126231

/-!
# A126232: Number of functions f:{1,2,...,n}->{1,2,...,n} such that Im(f) contains 5 fixed elements.

The programs for A126232, there is no canonical definition to state claims against.
-/

/-! ## A126232.P10018992141747942658

`A174551(eq[5, A002262(n)])`
-/

namespace A126232.P10018992141747942658
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174551 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A126232.P10018992141747942658

/-!
# A126233: Smallest number k such that (prime(k+1)+prime(k))/2 is odd and divisible by n-th odd prime.

The programs for A126233, there is no canonical definition to state claims against.
-/

/-! ## A126233.P13571093300735258258

`A000720(A124622(n+1))`
-/

namespace A126233.P13571093300735258258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A124622 (n + 1)).toNat

end

end A126233.P13571093300735258258

/-! ## A126233.P15437154354698791556

`A230980(A124622(n+1)+1)`
-/

namespace A126233.P15437154354698791556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230980 (A124622 (n + 1) + 1).toNat

end

end A126233.P15437154354698791556

/-! ## A126233.P8698830398900257210

`A062602(A124622(n+1)+2)`
-/

namespace A126233.P8698830398900257210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062602 (A124622 (n + 1) + 2).toNat

end

end A126233.P8698830398900257210

/-! ## A126233.P12157971808846611815

`A224712(A124622(n+1)+2)`
-/

namespace A126233.P12157971808846611815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224712 (A124622 (n + 1) + 2).toNat

end

end A126233.P12157971808846611815

/-!
# A126234: a(0)=0; a(n)=a(n-1)-n, if a(n-1)>2n; otherwise a(n)=a(n-1)+n.

The programs for A126234, the canonical program `A126234.P4995057767083431983` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A126234 has offset 0).

The definition of A126234 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A126234.P4995057767083431983

`1-(1-a(n-1))%(2*n)+n` with `a(0)=0`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A126234

/-- `1-(1-a(n-1))%(2*n)+n` -/
def P4995057767083431983.Spec : Prop :=
  ∀ n, P4995057767083431983.a n = A126234 n

theorem P4995057767083431983.correct : P4995057767083431983.Spec := by
  intro n
  simp only [A126234]

end A126234

/-! ## A126234.P15369869728931374941

`abs(∑[n*A033999(A095008(n+2))])`
-/

namespace A126234.P15369869728931374941
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A033999 (A095008 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j|

end

end A126234.P15369869728931374941

namespace A126234

/-- `abs(∑[n*A033999(A095008(n+2))])` -/
def P15369869728931374941.Spec : Prop :=
  ∀ n, P15369869728931374941.a n = A126234 n

end A126234

/-! ## A126234.P3404197149469453343

`∑[A020985(A000931(3*n+2))*n]`
-/

namespace A126234.P3404197149469453343
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020985 (A000931 (3 * n + 2)).toNat * (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A126234.P3404197149469453343

namespace A126234

/-- `∑[A020985(A000931(3*n+2))*n]` -/
def P3404197149469453343.Spec : Prop :=
  ∀ n, P3404197149469453343.a n = A126234 n

end A126234

/-!
# A126235: Minimum length of a codeword in Huffman encoding of n symbols, where the k-th symbol has frequency k.

The programs for A126235, the canonical program `A126235.P11423296502349282390` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A126235 has offset 2).

The definition of A126235 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 102 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A126235.P18003454761485502713

`floor(log2(2*(n+3)/3))`
-/

namespace A126235.P18003454761485502713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.logb 2 ((2 * (n + 3) : ℚ) / 3 : ℝ)⌋

end

end A126235.P18003454761485502713

namespace A126235

/-- `floor(log2(2*(n+3)/3))` -/
def P18003454761485502713.Spec : Prop :=
  ∀ n, P18003454761485502713.a n = A126235 (n + 2)

end A126235

/-! ## A126235.P10945261873173961221

`A099396(n+3)`
-/

namespace A126235.P10945261873173961221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099396 (n + 3)

end

end A126235.P10945261873173961221

namespace A126235

/-- `A099396(n+3)` -/
def P10945261873173961221.Spec : Prop :=
  ∀ n, P10945261873173961221.a n = A126235 (n + 2)

end A126235

/-! ## A126235.P16744772574356749613

`fp[3*(2^n-1)]`
-/

namespace A126235.P16744772574356749613
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * ((2 ^ n : ℤ) - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A126235.P16744772574356749613

namespace A126235

/-- `fp[3*(2^n-1)]` -/
def P16744772574356749613.Spec : Prop :=
  ∀ n, (P16744772574356749613.a n : ℤ) = A126235 (n + 2)

end A126235

/-! ## A126235.P11423296502349282390

`floor(log2(∑[gcd(3, n)-1]))`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A126235

/-- `floor(log2(∑[gcd(3, n)-1]))` -/
def P11423296502349282390.Spec : Prop :=
  ∀ n, (P11423296502349282390.a n : ℤ) = A126235 (n + 2)

theorem P11423296502349282390.correct : P11423296502349282390.Spec := by
  intro n
  simp only [A126235, Nat.add_sub_cancel]

end A126235

/-! ## A126235.P2347970681641639280

`dr(ceil(γ-log2(n+3)))`
-/

namespace A126235.P2347970681641639280
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot ⌈Real.eulerMascheroniConstant - Real.logb 2 (n + 3 : ℝ)⌉

end

end A126235.P2347970681641639280

namespace A126235

/-- `dr(ceil(γ-log2(n+3)))` -/
def P2347970681641639280.Spec : Prop :=
  ∀ n, (P2347970681641639280.a n : ℤ) = A126235 (n + 2)

end A126235

/-! ## A126235.P12240414283204481714

`∑[char[2*T(n-1,k)+3]]` with `a(0)=0`
-/

namespace A126235.P12240414283204481714
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f2 =>
  2 * SequenceMachineLib.triUp f2 n + 3

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A126235.P12240414283204481714

namespace A126235

/-- `∑[char[2*T(n-1,k)+3]]` -/
def P12240414283204481714.Spec : Prop :=
  ∀ n, (P12240414283204481714.a n : ℤ) = A126235 (n + 2)

end A126235

/-! ## A126235.P17825471590835518994

`∑[char[2*T(n-1,k-1)+3]]` with `a(0)=0`
-/

namespace A126235.P17825471590835518994
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f2 =>
  2 * SequenceMachineLib.triUpLeft f2 n + 3

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A126235.P17825471590835518994

namespace A126235

/-- `∑[char[2*T(n-1,k-1)+3]]` -/
def P17825471590835518994.Spec : Prop :=
  ∀ n, (P17825471590835518994.a n : ℤ) = A126235 (n + 2)

end A126235

/-! ## A126235.P6349494299445691592

`∑[char[3+2*T(n-2,k-1)]]` with `a(0)=0`
-/

namespace A126235.P6349494299445691592
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f2 =>
  3 + 2 * SequenceMachineLib.triUp2Left f2 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A126235.P6349494299445691592

namespace A126235

/-- `∑[char[3+2*T(n-2,k-1)]]` -/
def P6349494299445691592.Spec : Prop :=
  ∀ n, (P6349494299445691592.a n : ℤ) = A126235 (n + 2)

end A126235

/-! ## A126235.P10596549535931850774

`∑[char[∑[2*T(n-1,k)]]]` with `a(0)=0, a(1)=3`
-/

namespace A126235.P10596549535931850774
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.rec [0, 3] fun n f3 =>
  2 * SequenceMachineLib.triUp f3 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A126235.P10596549535931850774

namespace A126235

/-- `∑[char[∑[2*T(n-1,k)]]]` -/
def P10596549535931850774.Spec : Prop :=
  ∀ n, (P10596549535931850774.a n : ℤ) = A126235 (n + 2)

end A126235

/-! ## A126235.P11823483229723028945

`∑[char[lcm(3, 2^n)-3]]`
-/

namespace A126235.P11823483229723028945
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lcm 3 (2 ^ n) : ℤ) - 3

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A126235.P11823483229723028945

namespace A126235

/-- `∑[char[lcm(3, 2^n)-3]]` -/
def P11823483229723028945.Spec : Prop :=
  ∀ n, (P11823483229723028945.a n : ℤ) = A126235 (n + 2)

end A126235

/-! ## A126235.P11266817895346440675

`abs(ceil(log2((n-tan(5))/3)))`
-/

namespace A126235.P11266817895346440675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |⌈Real.logb 2 (((n : ℝ) - Real.tan (5 : ℝ)) / 3)⌉|

end

end A126235.P11266817895346440675

namespace A126235

/-- `abs(ceil(log2((n-tan(5))/3)))` -/
def P11266817895346440675.Spec : Prop :=
  ∀ n, P11266817895346440675.a n = A126235 (n + 2)

end A126235

/-! ## A126235.P13865635125868334686

`∑[char[3*and(n, -(n+2))]]`
-/

namespace A126235.P13865635125868334686
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * Int.land (n : ℤ) (-(n + 2 : ℤ))

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A126235.P13865635125868334686

namespace A126235

/-- `∑[char[3*and(n, -(n+2))]]` -/
def P13865635125868334686.Spec : Prop :=
  ∀ n, (P13865635125868334686.a n : ℤ) = A126235 (n + 2)

end A126235

/-! ## A126235.P16624242662072834385

`(floor(log2(n/3+1))+1)%30`
-/

namespace A126235.P16624242662072834385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (⌊Real.logb 2 ((n : ℚ) / 3 + 1 : ℝ)⌋ + 1) 30

end

end A126235.P16624242662072834385

namespace A126235

/-- `(floor(log2(n/3+1))+1)%30` -/
def P16624242662072834385.Spec : Prop :=
  ∀ n, P16624242662072834385.a n = A126235 (n + 2)

end A126235

/-! ## A126235.P5896826831355995741

`∑[char[2*a(n-1)+3]]` with `a(0)=0`
-/

namespace A126235.P5896826831355995741
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f2 =>
  2 * f2 (n - 1) + 3

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A126235.P5896826831355995741

namespace A126235

/-- `∑[char[2*a(n-1)+3]]` -/
def P5896826831355995741.Spec : Prop :=
  ∀ n, (P5896826831355995741.a n : ℤ) = A126235 (n + 2)

end A126235

/-! ## A126235.P9840915402042074240

`∑[char[∑[2*a(n-1)]]]` with `a(0)=0, a(1)=3`
-/

namespace A126235.P9840915402042074240
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.rec [0, 3] fun n f3 =>
  2 * f3 (n - 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A126235.P9840915402042074240

namespace A126235

/-- `∑[char[∑[2*a(n-1)]]]` -/
def P9840915402042074240.Spec : Prop :=
  ∀ n, (P9840915402042074240.a n : ℤ) = A126235 (n + 2)

end A126235

/-! ## A126235.P9419188812235185883

`∑{digits}[floor(log2(n/3+1))+1, #]`
-/

namespace A126235.P9419188812235185883
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.logb 2 ((n : ℚ) / 3 + 1 : ℝ)⌋ + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum

end

end A126235.P9419188812235185883

namespace A126235

/-- `∑{digits}[floor(log2(n/3+1))+1, #]` -/
def P9419188812235185883.Spec : Prop :=
  ∀ n, (P9419188812235185883.a n : ℤ) = A126235 (n + 2)

end A126235

/-! ## A126235.P16078517864151468733

`∑[char[3*xor(n, n+1)]]+1`
-/

namespace A126235.P16078517864151468733
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * Nat.xor n (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A126235.P16078517864151468733

namespace A126235

/-- `∑[char[3*xor(n, n+1)]]+1` -/
def P16078517864151468733.Spec : Prop :=
  ∀ n, (P16078517864151468733.a n : ℤ) = A126235 (n + 2)

end A126235

/-! ## A126235.P12736458839092228866

`floor(log2(∑[∑[n+1]%3]))+1`
-/

namespace A126235.P12736458839092228866
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) % 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (∑ j ∈ Finset.range (n + 1), f1 j) + 1

end

end A126235.P12736458839092228866

namespace A126235

/-- `floor(log2(∑[∑[n+1]%3]))+1` -/
def P12736458839092228866.Spec : Prop :=
  ∀ n, (P12736458839092228866.a n : ℤ) = A126235 (n + 2)

end A126235

/-! ## A126235.P5487406817485766032

`∑[char[3*(n-and(n, n+1))]]`
-/

namespace A126235.P5487406817485766032
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * ((n : ℤ) - (Nat.land n (n + 1) : ℤ))

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A126235.P5487406817485766032

namespace A126235

/-- `∑[char[3*(n-and(n, n+1))]]` -/
def P5487406817485766032.Spec : Prop :=
  ∀ n, (P5487406817485766032.a n : ℤ) = A126235 (n + 2)

end A126235

/-! ## A126235.P5777380950786554547

`∑[char[3*(or(n, n-1)-n)]]`
-/

namespace A126235.P5777380950786554547
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (Int.lor (n : ℤ) ((n : ℤ) - 1) - (n : ℤ))

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A126235.P5777380950786554547

namespace A126235

/-- `∑[char[3*(or(n, n-1)-n)]]` -/
def P5777380950786554547.Spec : Prop :=
  ∀ n, (P5777380950786554547.a n : ℤ) = A126235 (n + 2)

end A126235

/-!
# A126236: Maximum length of a codeword in Huffman encoding of n symbols, where the k-th symbol has frequency k.

The programs for A126236, there is no canonical definition to state claims against.
-/

/-! ## A126236.P14141515767923171931

`floor(log2(n+2))+floor(log2(2*(n+2)/3))`
-/

namespace A126236.P14141515767923171931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.log 2 (n + 2) : ℤ) + ⌊Real.logb 2 ((2 * (n + 2) : ℚ) / 3 : ℝ)⌋

end

end A126236.P14141515767923171931

/-! ## A126236.P3261120461755350363

`∑[char[2*(1+T(n-1,k))]]` with `a(0)=0, a(1)=1`
-/

namespace A126236.P3261120461755350363
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f2 =>
  2 * (1 + SequenceMachineLib.triUp f2 n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A126236.P3261120461755350363

/-! ## A126236.P15664598538923968448

`∑[char[2*(T(n-1,k-1)+1)]]` with `a(0)=0, a(1)=1`
-/

namespace A126236.P15664598538923968448
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f2 =>
  2 * (SequenceMachineLib.triUpLeft f2 n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A126236.P15664598538923968448

/-! ## A126236.P3308853316345752726

`∑[char[2*(T(n-2,k)+1)]]` with `a(0)=1, a(1)=0`
-/

namespace A126236.P3308853316345752726
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 0] fun n f2 =>
  2 * (SequenceMachineLib.triUp2 f2 n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A126236.P3308853316345752726

/-! ## A126236.P7296619232846590840

`∑[char[2+2*T(n-2,k-1)]]` with `a(0)=0, a(1)=1`
-/

namespace A126236.P7296619232846590840
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f2 =>
  2 + 2 * SequenceMachineLib.triUp2Left f2 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A126236.P7296619232846590840

/-! ## A126236.P5811073366939353973

`∑[char[∑[2*T(n-1,k)]]]` with `a(0)=0, a(1)=1, a(2)=1`
-/

namespace A126236.P5811073366939353973
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 1] fun n f3 =>
  2 * SequenceMachineLib.triUp f3 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A126236.P5811073366939353973

/-! ## A126236.P3413485419675816000

`∑[char[∑[2*T(n-1,k-1)]]]` with `a(0)=0, a(1)=1, a(2)=1`
-/

namespace A126236.P3413485419675816000
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 1] fun n f3 =>
  2 * SequenceMachineLib.triUpLeft f3 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A126236.P3413485419675816000

/-! ## A126236.P5370258019462203513

`∑[char[2+T(n-2,k-1)+T(n-2,k-1)]]` with `a(0)=0, a(1)=1`
-/

namespace A126236.P5370258019462203513
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f2 =>
  2 + SequenceMachineLib.triUp2Left f2 n + SequenceMachineLib.triUp2Left f2 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A126236.P5370258019462203513

/-! ## A126236.P6565795777123898398

`2+a(floor(n/2)-1)` with `a(0)=1, a(1)=2`
-/

namespace A126236.P6565795777123898398
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  2 + a (⌊(n : ℚ) / 2⌋ - 1).toNat

end

end A126236.P6565795777123898398

/-!
# A126237: Length of row n in table A126014.

The programs for A126237, the canonical program `A126237.P15877421361932700042` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A126237 has offset 3).

The definition of A126237 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 102 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A126237.P4334284416077053269

`A126236(n+3)-A126235(n+3)`
-/

namespace A126237.P4334284416077053269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126236 (n + 3) - A126235 (n + 3)

end

end A126237.P4334284416077053269

namespace A126237

/-- `A126236(n+3)-A126235(n+3)` -/
def P4334284416077053269.Spec : Prop :=
  ∀ n, P4334284416077053269.a n = A126237 (n + 3)

end A126237

/-! ## A126237.P15945847028676936236

`floor(log2(A132340(n+2)))`
-/

namespace A126237.P15945847028676936236
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (A132340 (n + 2)).toNat

end

end A126237.P15945847028676936236

namespace A126237

/-- `floor(log2(A132340(n+2)))` -/
def P15945847028676936236.Spec : Prop :=
  ∀ n, (P15945847028676936236.a n : ℤ) = A126237 (n + 3)

end A126237

/-! ## A126237.P246242954675210469

`ceil(log2(A162751(n+3)))`
-/

namespace A126237.P246242954675210469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (A162751 (n + 3) : ℝ)⌉

end

end A126237.P246242954675210469

namespace A126237

/-- `ceil(log2(A162751(n+3)))` -/
def P246242954675210469.Spec : Prop :=
  ∀ n, P246242954675210469.a n = A126237 (n + 3)

end A126237

/-! ## A126237.P10597971687565975533

`floor(log2(A081241(n+3)-1))`
-/

namespace A126237.P10597971687565975533
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (A081241 (n + 3) - 1).toNat

end

end A126237.P10597971687565975533

namespace A126237

/-- `floor(log2(A081241(n+3)-1))` -/
def P10597971687565975533.Spec : Prop :=
  ∀ n, (P10597971687565975533.a n : ℤ) = A126237 (n + 3)

end A126237

/-! ## A126237.P6938998145888438049

`ceil(log2(A180200(n+3)/2))`
-/

namespace A126237.P6938998145888438049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 ((A180200 (n + 3) : ℚ) / 2 : ℝ)⌉

end

end A126237.P6938998145888438049

namespace A126237

/-- `ceil(log2(A180200(n+3)/2))` -/
def P6938998145888438049.Spec : Prop :=
  ∀ n, P6938998145888438049.a n = A126237 (n + 3)

end A126237

/-! ## A126237.P15877421361932700042

`a(A004525(n)-2)+1` with `a(0)=1, a(1)=2, a(2)=1, a(3)=2`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A126237

/-- `a(A004525(n)-2)+1` -/
def P15877421361932700042.Spec : Prop :=
  ∀ n, (P15877421361932700042.a n : ℤ) = A126237 (n + 3)

theorem P15877421361932700042.correct : P15877421361932700042.Spec := by
  intro n
  simp only [A126237, Nat.add_sub_cancel]

end A126237

/-! ## A126237.P17908170607719553295

`A000523(A132340(n+2))`
-/

namespace A126237.P17908170607719553295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000523 (A132340 (n + 2)).toNat

end

end A126237.P17908170607719553295

namespace A126237

/-- `A000523(A132340(n+2))` -/
def P17908170607719553295.Spec : Prop :=
  ∀ n, P17908170607719553295.a n = A126237 (n + 3)

end A126237

/-! ## A126237.P15172016143103219258

`A029837(A162751(n+3))`
-/

namespace A126237.P15172016143103219258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029837 (A162751 (n + 3)).toNat

end

end A126237.P15172016143103219258

namespace A126237

/-- `A029837(A162751(n+3))` -/
def P15172016143103219258.Spec : Prop :=
  ∀ n, P15172016143103219258.a n = A126237 (n + 3)

end A126237

/-! ## A126237.P2784353212875562217

`A070939(A162751(n+3)-1)`
-/

namespace A126237.P2784353212875562217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070939 (A162751 (n + 3) - 1).toNat

end

end A126237.P2784353212875562217

namespace A126237

/-- `A070939(A162751(n+3)-1)` -/
def P2784353212875562217.Spec : Prop :=
  ∀ n, P2784353212875562217.a n = A126237 (n + 3)

end A126237

/-! ## A126237.P4226102887948953519

`A059939(A346301(A081241(n+3)))`
-/

namespace A126237.P4226102887948953519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059939 (A346301 (A081241 (n + 3)).toNat).toNat

end

end A126237.P4226102887948953519

namespace A126237

/-- `A059939(A346301(A081241(n+3)))` -/
def P4226102887948953519.Spec : Prop :=
  ∀ n, P4226102887948953519.a n = A126237 (n + 3)

end A126237

/-!
# A126238: Primes of the form p = prime(k) = (prime(k+3)+prime(k-1))/2.

The programs for A126238, there is no canonical definition to state claims against.
-/

/-! ## A126238.P15353726967743116401

`A151799(A126239(1+n))`
-/

namespace A126238.P15353726967743116401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151799 (A126239 (1 + n)).toNat

end

end A126238.P15353726967743116401

/-! ## A126238.P17905224499975596230

`A000040(A000720(A126239(n+1)-1))`
-/

namespace A126238.P17905224499975596230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A000720 (A126239 (n + 1) - 1).toNat).toNat

end

end A126238.P17905224499975596230

/-! ## A126238.P3567537055309102382

`A300840(or(1, A126239(1+n)))`
-/

namespace A126238.P3567537055309102382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300840 (Int.lor 1 (A126239 (1 + n))).toNat

end

end A126238.P3567537055309102382

/-! ## A126238.P17533282535558017547

`A268674(A126239(n+1))`
-/

namespace A126238.P17533282535558017547
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268674 (A126239 (n + 1)).toNat

end

end A126238.P17533282535558017547

/-! ## A126238.P18225218366406145616

`A079068(A126239(n+1))`
-/

namespace A126238.P18225218366406145616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079068 (A126239 (n + 1)).toNat

end

end A126238.P18225218366406145616

/-!
# A126239: Primes of the form p = prime(k+1) such that prime(k) = (prime(k+3)+prime(k-1))/2.

The programs for A126239, there is no canonical definition to state claims against.
-/

/-! ## A126239.P2731566647120070378

`A151800(A126238(1+n))`
-/

namespace A126239.P2731566647120070378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151800 (A126238 (1 + n)).toNat

end

end A126239.P2731566647120070378

/-! ## A126239.P12908802237828870960

`A045344(∑{d}[A126238(1+n), A000720(#)])`
-/

namespace A126239.P12908802237828870960
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126238 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (∑ d ∈ Nat.divisors (f1 n).natAbs, A000720 d).toNat

end

end A126239.P12908802237828870960

/-! ## A126239.P7616833472933067231

`A000040(∑{d}[A126238(n+1), A000720(#)]+1)`
-/

namespace A126239.P7616833472933067231
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126238 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (∑ d ∈ Nat.divisors (f1 n).natAbs, A000720 d + 1).toNat

end

end A126239.P7616833472933067231

/-! ## A126239.P5016801638249581021

`A158611(3+∑{d}[A126238(n+1), A000720(#)])`
-/

namespace A126239.P5016801638249581021
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126238 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (3 + ∑ d ∈ Nat.divisors (f1 n).natAbs, A000720 d).toNat

end

end A126239.P5016801638249581021

/-! ## A126239.P4771002010220547755

`∑{d}[A126238(n+1), A344587(#)]`
-/

namespace A126239.P4771002010220547755
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126238 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A344587 d

end

end A126239.P4771002010220547755

/-!
# A126240: Primes p such that p = prime(n+3)=(prime(n+6)+prime(n))/2.

The programs for A126240, there is no canonical definition to state claims against.
-/

/-! ## A126240.P8089017187166519741

`A038872(A014224(n+1)^A001676(n+1))`
-/

namespace A126240.P8089017187166519741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038872 (SequenceMachineLib.roundAway ((A014224 (n + 1) : ℚ) ^ (A001676 (n + 1) : ℤ))).toNat

end

end A126240.P8089017187166519741

/-! ## A126240.P6440368257124814652

`A322829(A000225(2*(n+1)))+A038872(A014224(n+1))`
-/

namespace A126240.P6440368257124814652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322829 (A000225 (2 * (n + 1))).toNat + A038872 (A014224 (n + 1)).toNat

end

end A126240.P6440368257124814652

/-!
# A126241: Dropping time of n in the 3n+1 problem (or the Collatz problem). Let T(n):=n/2 if n is even, (3n+1)/2 otherwise (A014682). Let a(n) be the smallest integer k such that T^(k)(n)<n, where T^(k) is the k-th iterate, or infinity otherwise; a(n) is called the dropping time of n.

The programs for A126241, there is no canonical definition to state claims against.
-/

/-! ## A126241.P9747199727553844590

`ceil(A102419(n+1)/(1+log(2)/log(3)))`
-/

namespace A126241.P9747199727553844590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A102419 (n + 1) : ℝ) / (1 + Real.log (2 : ℝ) / Real.log (3 : ℝ))⌉

end

end A126241.P9747199727553844590

/-! ## A126241.P13814145887411634273

`A057363(A074473(1+n))`
-/

namespace A126241.P13814145887411634273
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057363 (A074473 (1 + n)).toNat

end

end A126241.P13814145887411634273

/-! ## A126241.P11464237960292594273

`A171975(A074473(n+1))`
-/

namespace A126241.P11464237960292594273
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171975 (A074473 (n + 1)).toNat

end

end A126241.P11464237960292594273

/-! ## A126241.P13525235737903879607

`A085238(A102419(n+1)+1)`
-/

namespace A126241.P13525235737903879607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085238 (A102419 (n + 1) + 1).toNat

end

end A126241.P13525235737903879607

/-! ## A126241.P5494272688897484359

`A005378(A102419(n+1)+1)-1`
-/

namespace A126241.P5494272688897484359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005378 (A102419 (n + 1) + 1).toNat - 1

end

end A126241.P5494272688897484359

/-!
# A126242: Prime numbers p such that p = prime(n+4)=(prime(n+8)+prime(n))/2.

The programs for A126242, there is no canonical definition to state claims against.
-/

/-! ## A126242.P18374637708717404717

`p?[C(A311514(n), A311532(n))]`
-/

namespace A126242.P18374637708717404717
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A311514 n).toNat (A311532 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A126242.P18374637708717404717

/-!
# A126244: p! if p prime and p+2 prime.

The programs for A126244, there is no canonical definition to state claims against.
-/

/-! ## A126244.P12588464997182745305

`A001359(n+1)!`
-/

namespace A126244.P12588464997182745305
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A001359 (n + 1)).toNat

end

end A126244.P12588464997182745305

/-! ## A126244.P5143545720725074256

`(A014574(n+1)-1)!`
-/

namespace A126244.P5143545720725074256
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A014574 (n + 1) - 1).toNat

end

end A126244.P5143545720725074256

/-! ## A126244.P10176125509254130526

`p?[A000040(n+1)-2]!`
-/

namespace A126244.P10176125509254130526
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) - 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A126244.P10176125509254130526

/-!
# A126245: (p+2)! if p prime and p+2 prime.

The programs for A126245, there is no canonical definition to state claims against.
-/

/-! ## A126245.P11238321113589691039

`(A014574(n+1)+1)!`
-/

namespace A126245.P11238321113589691039
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A014574 (n + 1) + 1).toNat

end

end A126245.P11238321113589691039

/-! ## A126245.P2979398036477905636

`A000142(A006512(n+1))`
-/

namespace A126245.P2979398036477905636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 (A006512 (n + 1)).toNat

end

end A126245.P2979398036477905636

/-!
# A126246: a(n) is the number of Fibonacci numbers among (F(1),F(2),F(3),...,F(n)) which are coprime to F(n), where F(n) is the n-th Fibonacci number.

The programs for A126246, the canonical program `A126246.P16910619274962634977` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A126246 has offset 1).

The definition of A126246 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A126246.P9176969530345055646

`∑{d}[n+1, #*A359591((n+1)/#)]`
-/

namespace A126246.P9176969530345055646
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d : ℤ) * A359591 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A126246.P9176969530345055646

namespace A126246

/-- `∑{d}[n+1, #*A359591((n+1)/#)]` -/
def P9176969530345055646.Spec : Prop :=
  ∀ n, P9176969530345055646.a n = A126246 (n + 1)

end A126246

/-! ## A126246.P13388522797363323889

`A326305(1+n)+A319998(n+1)`
-/

namespace A126246.P13388522797363323889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326305 (1 + n) + A319998 (n + 1)

end

end A126246.P13388522797363323889

namespace A126246

/-- `A326305(1+n)+A319998(n+1)` -/
def P13388522797363323889.Spec : Prop :=
  ∀ n, P13388522797363323889.a n = A126246 (n + 1)

end A126246

/-! ## A126246.P15819513737461367783

`Δ[A002088(n)]+A319998(n+1)/2`
-/

namespace A126246.P15819513737461367783
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002088 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) + (A319998 (n + 1) : ℚ) / 2

end

end A126246.P15819513737461367783

namespace A126246

/-- `Δ[A002088(n)]+A319998(n+1)/2` -/
def P15819513737461367783.Spec : Prop :=
  ∀ n, P15819513737461367783.a n = (A126246 (n + 1) : ℚ)

end A126246

/-! ## A126246.P17675919408217576604

`Δ[A005728(n)]+A319998(n+1)/2`
-/

namespace A126246.P17675919408217576604
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005728 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) + (A319998 (n + 1) : ℚ) / 2

end

end A126246.P17675919408217576604

namespace A126246

/-- `Δ[A005728(n)]+A319998(n+1)/2` -/
def P17675919408217576604.Spec : Prop :=
  ∀ n, P17675919408217576604.a n = (A126246 (n + 1) : ℚ)

end A126246

/-! ## A126246.P12984137959701216461

`(A345082(n+1)+Δ[A005728(n)])/2`
-/

namespace A126246.P12984137959701216461
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005728 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A345082 (n + 1) + (f1 (n + 1) - f1 n) : ℚ) / 2

end

end A126246.P12984137959701216461

namespace A126246

/-- `(A345082(n+1)+Δ[A005728(n)])/2` -/
def P12984137959701216461.Spec : Prop :=
  ∀ n, P12984137959701216461.a n = (A126246 (n + 1) : ℚ)

end A126246

/-! ## A126246.P15862681668295037341

`A000010(1+n)+A319998(n+1)/2`
-/

namespace A126246.P15862681668295037341
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000010 (1 + n) : ℚ) + (A319998 (n + 1) : ℚ) / 2

end

end A126246.P15862681668295037341

namespace A126246

/-- `A000010(1+n)+A319998(n+1)/2` -/
def P15862681668295037341.Spec : Prop :=
  ∀ n, P15862681668295037341.a n = (A126246 (n + 1) : ℚ)

end A126246

/-! ## A126246.P402638442968721314

`2*A000010(n+1)-A326305(n+1)`
-/

namespace A126246.P402638442968721314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000010 (n + 1) - A326305 (n + 1)

end

end A126246.P402638442968721314

namespace A126246

/-- `2*A000010(n+1)-A326305(n+1)` -/
def P402638442968721314.Spec : Prop :=
  ∀ n, P402638442968721314.a n = A126246 (n + 1)

end A126246

/-! ## A126246.P18432619329836143515

`(A345082(n+1)+A000010(n+1))/2`
-/

namespace A126246.P18432619329836143515
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A345082 (n + 1) + A000010 (n + 1) : ℚ) / 2

end

end A126246.P18432619329836143515

namespace A126246

/-- `(A345082(n+1)+A000010(n+1))/2` -/
def P18432619329836143515.Spec : Prop :=
  ∀ n, P18432619329836143515.a n = (A126246 (n + 1) : ℚ)

end A126246

/-! ## A126246.P13606650204796061114

`A345082(n+1)-A319998(n+1)/2`
-/

namespace A126246.P13606650204796061114
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A345082 (n + 1) : ℚ) - (A319998 (n + 1) : ℚ) / 2

end

end A126246.P13606650204796061114

namespace A126246

/-- `A345082(n+1)-A319998(n+1)/2` -/
def P13606650204796061114.Spec : Prop :=
  ∀ n, P13606650204796061114.a n = (A126246 (n + 1) : ℚ)

end A126246

/-! ## A126246.P13783823157073502061

`∑{d}[n+1, A000010(#)*A019590((n+1)/#)]`
-/

namespace A126246.P13783823157073502061
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000010 d * A019590 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A126246.P13783823157073502061

namespace A126246

/-- `∑{d}[n+1, A000010(#)*A019590((n+1)/#)]` -/
def P13783823157073502061.Spec : Prop :=
  ∀ n, P13783823157073502061.a n = A126246 (n + 1)

end A126246

/-! ## A126246.P5643314690502122628

`∑{d}[n+1, A007432(#)*A069735((n+1)/#)]`
-/

namespace A126246.P5643314690502122628
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A007432 d * A069735 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A126246.P5643314690502122628

namespace A126246

/-- `∑{d}[n+1, A007432(#)*A069735((n+1)/#)]` -/
def P5643314690502122628.Spec : Prop :=
  ∀ n, P5643314690502122628.a n = A126246 (n + 1)

end A126246

/-! ## A126246.P12671742992725753735

`∑{d}[n+1, A008683(#)*A080512((n+1)/#)]`
-/

namespace A126246.P12671742992725753735
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008683 d * A080512 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A126246.P12671742992725753735

namespace A126246

/-- `∑{d}[n+1, A008683(#)*A080512((n+1)/#)]` -/
def P12671742992725753735.Spec : Prop :=
  ∀ n, P12671742992725753735.a n = A126246 (n + 1)

end A126246

/-! ## A126246.P9888131386244664996

`∑{d}[n+1, A053866(#)*A130107((n+1)/#)]`
-/

namespace A126246.P9888131386244664996
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A053866 d * A130107 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A126246.P9888131386244664996

namespace A126246

/-- `∑{d}[n+1, A053866(#)*A130107((n+1)/#)]` -/
def P9888131386244664996.Spec : Prop :=
  ∀ n, P9888131386244664996.a n = A126246 (n + 1)

end A126246

/-! ## A126246.P3568065663257947281

`∑{d}[n+1, A093709(#)*A130107((n+1)/#)]`
-/

namespace A126246.P3568065663257947281
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A093709 d * A130107 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A126246.P3568065663257947281

namespace A126246

/-- `∑{d}[n+1, A093709(#)*A130107((n+1)/#)]` -/
def P3568065663257947281.Spec : Prop :=
  ∀ n, P3568065663257947281.a n = A126246 (n + 1)

end A126246

/-! ## A126246.P9197124259504735261

`∑{d}[n+1, A063659(#)*A166698((n+1)/#)]`
-/

namespace A126246.P9197124259504735261
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A063659 d * A166698 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A126246.P9197124259504735261

namespace A126246

/-- `∑{d}[n+1, A063659(#)*A166698((n+1)/#)]` -/
def P9197124259504735261.Spec : Prop :=
  ∀ n, P9197124259504735261.a n = A126246 (n + 1)

end A126246

/-! ## A126246.P16910619274962634977

`∑{d}[n+1, A086831(#)*A214682((n+1)/#)]`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A126246

/-- `∑{d}[n+1, A086831(#)*A214682((n+1)/#)]` -/
def P16910619274962634977.Spec : Prop :=
  ∀ n, P16910619274962634977.a n = A126246 (n + 1)

theorem P16910619274962634977.correct : P16910619274962634977.Spec := by
  intro n
  simp only [A126246, Nat.add_sub_cancel]

end A126246

/-! ## A126246.P7493514750336707190

`∑{d}[n+1, A069517(#)*A326305((n+1)/#)]`
-/

namespace A126246.P7493514750336707190
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A069517 d * A326305 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A126246.P7493514750336707190

namespace A126246

/-- `∑{d}[n+1, A069517(#)*A326305((n+1)/#)]` -/
def P7493514750336707190.Spec : Prop :=
  ∀ n, P7493514750336707190.a n = A126246 (n + 1)

end A126246

/-! ## A126246.P7723305285906045126

`∑{d}[n+1, A285895(#)*A327276((n+1)/#)]`
-/

namespace A126246.P7723305285906045126
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A285895 d * A327276 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A126246.P7723305285906045126

namespace A126246

/-- `∑{d}[n+1, A285895(#)*A327276((n+1)/#)]` -/
def P7723305285906045126.Spec : Prop :=
  ∀ n, P7723305285906045126.a n = A126246 (n + 1)

end A126246

/-! ## A126246.P3836158886328034228

`∑{d}[n+1, A259445(#)*A361984((n+1)/#)]`
-/

namespace A126246.P3836158886328034228
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A259445 d * A361984 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A126246.P3836158886328034228

namespace A126246

/-- `∑{d}[n+1, A259445(#)*A361984((n+1)/#)]` -/
def P3836158886328034228.Spec : Prop :=
  ∀ n, P3836158886328034228.a n = A126246 (n + 1)

end A126246

/-! ## A126246.P6878491438676703144

`∑{d}[n+1, A008683(#)*A257143((n+1)/#)]`
-/

namespace A126246.P6878491438676703144
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008683 d * A257143 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A126246.P6878491438676703144

namespace A126246

/-- `∑{d}[n+1, A008683(#)*A257143((n+1)/#)]` -/
def P6878491438676703144.Spec : Prop :=
  ∀ n, P6878491438676703144.a n = A126246 (n + 1)

end A126246

/-!
# A126247: a(n) is the number of triangular numbers, from among (T(1), T(2), T(3), ..., T(n)), which are coprime to T(n), where T(n) = n(n+1)/2 is the n-th triangular number.

The programs for A126247, there is no canonical definition to state claims against.
-/

/-! ## A126247.P4336261007243640231

`A337271(2*n)%A089090(A085478(2*n))`
-/

namespace A126247.P4336261007243640231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A337271 (2 * n)) (A089090 (A085478 (2 * n)).toNat)

end

end A126247.P4336261007243640231

/-! ## A126247.P7461788552130386622

`gcd(A267167(A303022(n+1)), A372789(2*n+1))`
-/

namespace A126247.P7461788552130386622
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A267167 (A303022 (n + 1)).toNat) (A372789 (2 * n + 1))

end

end A126247.P7461788552130386622

/-!
# A126248: p*(p+1)*(p+2) where (p,p+2) are twin primes.

The programs for A126248, the canonical program `A126248.P13007890844090776528` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A126248 has offset 1).

The definition of A126248 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A014574, A037074, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A126248.P15088965486566053954

`6*A126249(n+1)`
-/

namespace A126248.P15088965486566053954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A126249 (n + 1)

end

end A126248.P15088965486566053954

namespace A126248

/-- `6*A126249(n+1)` -/
def P15088965486566053954.Spec : Prop :=
  ∀ n, P15088965486566053954.a n = A126248 (n + 1)

end A126248

/-! ## A126248.P13007890844090776528

`A037074(n+1)*A014574(n+1)`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A126248

/-- `A037074(n+1)*A014574(n+1)` -/
def P13007890844090776528.Spec : Prop :=
  ∀ n, P13007890844090776528.a n = A126248 (n + 1)

theorem P13007890844090776528.correct : P13007890844090776528.Spec := by
  intro n
  simp only [A126248, Nat.add_sub_cancel]

end A126248

/-! ## A126248.P12802411907600010044

`A001359(n+1)*A014574(n+1)*A006512(n+1)`
-/

namespace A126248.P12802411907600010044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001359 (n + 1) * A014574 (n + 1) * A006512 (n + 1)

end

end A126248.P12802411907600010044

namespace A126248

/-- `A001359(n+1)*A014574(n+1)*A006512(n+1)` -/
def P12802411907600010044.Spec : Prop :=
  ∀ n, P12802411907600010044.a n = A126248 (n + 1)

end A126248

/-! ## A126248.P4125719677889568462

`A007531(A006512(n+1))`
-/

namespace A126248.P4125719677889568462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007531 (A006512 (n + 1)).toNat

end

end A126248.P4125719677889568462

namespace A126248

/-- `A007531(A006512(n+1))` -/
def P4125719677889568462.Spec : Prop :=
  ∀ n, P4125719677889568462.a n = A126248 (n + 1)

end A126248

/-! ## A126248.P6870161355504369473

`6*C(A006512(n+1), 3)`
-/

namespace A126248.P6870161355504369473
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6 * Nat.choose (A006512 (n + 1)).toNat 3

end

end A126248.P6870161355504369473

namespace A126248

/-- `6*C(A006512(n+1), 3)` -/
def P6870161355504369473.Spec : Prop :=
  ∀ n, (P6870161355504369473.a n : ℤ) = A126248 (n + 1)

end A126248

/-! ## A126248.P764578338530480724

`A097973(n+1)-A001359(n+1)`
-/

namespace A126248.P764578338530480724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097973 (n + 1) - A001359 (n + 1)

end

end A126248.P764578338530480724

namespace A126248

/-- `A097973(n+1)-A001359(n+1)` -/
def P764578338530480724.Spec : Prop :=
  ∀ n, P764578338530480724.a n = A126248 (n + 1)

end A126248

/-! ## A126248.P14552642605404048269

`A040040(n+1)*A071142(n+1)`
-/

namespace A126248.P14552642605404048269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040040 (n + 1) * A071142 (n + 1)

end

end A126248.P14552642605404048269

namespace A126248

/-- `A040040(n+1)*A071142(n+1)` -/
def P14552642605404048269.Spec : Prop :=
  ∀ n, P14552642605404048269.a n = A126248 (n + 1)

end A126248

/-! ## A126248.P1846555348419422695

`A001359(n+1)*A126251(n+1)`
-/

namespace A126248.P1846555348419422695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001359 (n + 1) * A126251 (n + 1)

end

end A126248.P1846555348419422695

namespace A126248

/-- `A001359(n+1)*A126251(n+1)` -/
def P1846555348419422695.Spec : Prop :=
  ∀ n, P1846555348419422695.a n = A126248 (n + 1)

end A126248

/-! ## A126248.P10963618632004975249

`A082669(n+1)*A108605(n+1)`
-/

namespace A126248.P10963618632004975249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082669 (n + 1) * A108605 (n + 1)

end

end A126248.P10963618632004975249

namespace A126248

/-- `A082669(n+1)*A108605(n+1)` -/
def P10963618632004975249.Spec : Prop :=
  ∀ n, P10963618632004975249.a n = A126248 (n + 1)

end A126248

/-! ## A126248.P8017046597952306728

`(A001359(n+1)+1)*A037074(n+1)`
-/

namespace A126248.P8017046597952306728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A001359 (n + 1) + 1) * A037074 (n + 1)

end

end A126248.P8017046597952306728

namespace A126248

/-- `(A001359(n+1)+1)*A037074(n+1)` -/
def P8017046597952306728.Spec : Prop :=
  ∀ n, P8017046597952306728.a n = A126248 (n + 1)

end A126248

/-! ## A126248.P8892416252497804346

`A097973(n+1)+2-A006512(n+1)`
-/

namespace A126248.P8892416252497804346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097973 (n + 1) + (2 - A006512 (n + 1))

end

end A126248.P8892416252497804346

namespace A126248

/-- `A097973(n+1)+2-A006512(n+1)` -/
def P8892416252497804346.Spec : Prop :=
  ∀ n, P8892416252497804346.a n = A126248 (n + 1)

end A126248

/-! ## A126248.P15466018961711042584

`(A120875(n+1)+1)*A014574(n+1)`
-/

namespace A126248.P15466018961711042584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A120875 (n + 1) + 1) * A014574 (n + 1)

end

end A126248.P15466018961711042584

namespace A126248

/-- `(A120875(n+1)+1)*A014574(n+1)` -/
def P15466018961711042584.Spec : Prop :=
  ∀ n, P15466018961711042584.a n = A126248 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15466018961711042584.correct : P15466018961711042584.Spec := by
  intro n
  simp only [A126248, Nat.add_sub_cancel, A126248.P15466018961711042584.a, A126248.P13007890844090776528.a, A014574, A014574.P4587706211531852143.a, A037074, A037074.P14204517585574046059.a, A120875, A120875.P6924631559376339399.a, A129297, A129297.P6596998359982084627.f1, A129297.P6596998359982084627.f2, A129297.P6596998359982084627.a, A000010, A000010.P4673923239450215316.a, A063919, A063919.P11181265949704613022.a, A166597, A166597.P946268539703227290.a, A000007, A000007.P6599383543502402472.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A001223, A001223.P5034056745985311719.a, A003557, A003557.P6364735403900941810.a, A034460, A034460.P1958235575820581513.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A126248

/-! ## A126248.P18032901812184747657

`(A006512(n+1)-1)*A037074(n+1)`
-/

namespace A126248.P18032901812184747657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A006512 (n + 1) - 1) * A037074 (n + 1)

end

end A126248.P18032901812184747657

namespace A126248

/-- `(A006512(n+1)-1)*A037074(n+1)` -/
def P18032901812184747657.Spec : Prop :=
  ∀ n, P18032901812184747657.a n = A126248 (n + 1)

end A126248

/-! ## A126248.P13212058911400382519

`(A075369(n+1)-1)*A014574(n+1)`
-/

namespace A126248.P13212058911400382519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A075369 (n + 1) - 1) * A014574 (n + 1)

end

end A126248.P13212058911400382519

namespace A126248

/-- `(A075369(n+1)-1)*A014574(n+1)` -/
def P13212058911400382519.Spec : Prop :=
  ∀ n, P13212058911400382519.a n = A126248 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P13212058911400382519.correct : P13212058911400382519.Spec := by
  sequence_tactic Tactics.offset_window_closers [A126248] [A126248.P13212058911400382519.a, A126248.P13007890844090776528.a] []

end A126248

/-! ## A126248.P16301418353568406630

`2*A037074(n+1)*A040040(n+1)`
-/

namespace A126248.P16301418353568406630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A037074 (n + 1) * A040040 (n + 1))

end

end A126248.P16301418353568406630

namespace A126248

/-- `2*A037074(n+1)*A040040(n+1)` -/
def P16301418353568406630.Spec : Prop :=
  ∀ n, P16301418353568406630.a n = A126248 (n + 1)

end A126248

/-! ## A126248.P8906847175668964235

`A014574(n+1)/2*A071142(n+1)`
-/

namespace A126248.P8906847175668964235
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A014574 (n + 1) : ℚ) / 2 * (A071142 (n + 1) : ℚ)

end

end A126248.P8906847175668964235

namespace A126248

/-- `A014574(n+1)/2*A071142(n+1)` -/
def P8906847175668964235.Spec : Prop :=
  ∀ n, P8906847175668964235.a n = (A126248 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P8906847175668964235.correct : P8906847175668964235.Spec := by
  intro n
  simp only [A126248, Nat.add_sub_cancel, A126248.P8906847175668964235.a, A126248.P13007890844090776528.a, A014574, A014574.P4587706211531852143.a, A037074, A037074.P14204517585574046059.a, A071142, A071142.P14877615513992984752.a, A129297, A129297.P6596998359982084627.f1, A129297.P6596998359982084627.f2, A129297.P6596998359982084627.a, A000010, A000010.P4673923239450215316.a, A063919, A063919.P11181265949704613022.a, A166597, A166597.P946268539703227290.a, A000007, A000007.P6599383543502402472.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A001223, A001223.P5034056745985311719.a, A003557, A003557.P6364735403900941810.a, A034460, A034460.P1958235575820581513.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A126248

/-! ## A126248.P17400609609814213329

`A037074(n+1)/2*A054735(n+1)`
-/

namespace A126248.P17400609609814213329
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A037074 (n + 1) : ℚ) / 2 * (A054735 (n + 1) : ℚ)

end

end A126248.P17400609609814213329

namespace A126248

/-- `A037074(n+1)/2*A054735(n+1)` -/
def P17400609609814213329.Spec : Prop :=
  ∀ n, P17400609609814213329.a n = (A126248 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P17400609609814213329.correct : P17400609609814213329.Spec := by
  intro n
  simp only [A126248, Nat.add_sub_cancel, A126248.P17400609609814213329.a, A126248.P13007890844090776528.a, A014574, A014574.P4587706211531852143.a, A037074, A037074.P14204517585574046059.a, A054735, A054735.P17392456198016609014.a, A129297, A129297.P6596998359982084627.f1, A129297.P6596998359982084627.f2, A129297.P6596998359982084627.a, A000010, A000010.P4673923239450215316.a, A063919, A063919.P11181265949704613022.a, A166597, A166597.P946268539703227290.a, A000007, A000007.P6599383543502402472.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A001223, A001223.P5034056745985311719.a, A003557, A003557.P6364735403900941810.a, A034460, A034460.P1958235575820581513.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A126248

/-! ## A126248.P3781489639942668414

`(A001359(n+1)+A001359(n+1))*A082669(n+1)`
-/

namespace A126248.P3781489639942668414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A001359 (n + 1) + A001359 (n + 1)) * A082669 (n + 1)

end

end A126248.P3781489639942668414

namespace A126248

/-- `(A001359(n+1)+A001359(n+1))*A082669(n+1)` -/
def P3781489639942668414.Spec : Prop :=
  ∀ n, P3781489639942668414.a n = A126248 (n + 1)

end A126248

/-! ## A126248.P14166836736263558936

`A001359(n+1)+A001359(n+1)*A328493(n+1)`
-/

namespace A126248.P14166836736263558936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001359 (n + 1) + A001359 (n + 1) * A328493 (n + 1)

end

end A126248.P14166836736263558936

namespace A126248

/-- `A001359(n+1)+A001359(n+1)*A328493(n+1)` -/
def P14166836736263558936.Spec : Prop :=
  ∀ n, P14166836736263558936.a n = A126248 (n + 1)

end A126248

/-! ## A126248.P14191563024859337443

`A001359(n+1)*A006512(n+1)*A014574(n+1)`
-/

namespace A126248.P14191563024859337443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001359 (n + 1) * A006512 (n + 1) * A014574 (n + 1)

end

end A126248.P14191563024859337443

namespace A126248

/-- `A001359(n+1)*A006512(n+1)*A014574(n+1)` -/
def P14191563024859337443.Spec : Prop :=
  ∀ n, P14191563024859337443.a n = A126248 (n + 1)

end A126248

/-!
# A126249: p*(p+1)*(p+2)/6 where (p,p+2) are twin primes.

The programs for A126249, the canonical program `A126249.P15517831164697917332` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A126249 has offset 1).

The definition of A126249 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A126248, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A126249.P15517831164697917332

`A126248(n+1)/6`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A126249

/-- `A126248(n+1)/6` -/
def P15517831164697917332.Spec : Prop :=
  ∀ n, P15517831164697917332.a n = (A126249 (n + 1) : ℚ)

end A126249

/-! ## A126249.P5781906481476362670

`A037074(n+1)*A014574(n+1)/6`
-/

namespace A126249.P5781906481476362670
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A037074 (n + 1) * A014574 (n + 1) : ℚ) / 6

end

end A126249.P5781906481476362670

namespace A126249

/-- `A037074(n+1)*A014574(n+1)/6` -/
def P5781906481476362670.Spec : Prop :=
  ∀ n, P5781906481476362670.a n = (A126249 (n + 1) : ℚ)

end A126249

/-! ## A126249.P16596026205990996459

`A001359(n+1)*A014574(n+1)*A006512(n+1)/6`
-/

namespace A126249.P16596026205990996459
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001359 (n + 1) * A014574 (n + 1) * A006512 (n + 1) : ℚ) / 6

end

end A126249.P16596026205990996459

namespace A126249

/-- `A001359(n+1)*A014574(n+1)*A006512(n+1)/6` -/
def P16596026205990996459.Spec : Prop :=
  ∀ n, P16596026205990996459.a n = (A126249 (n + 1) : ℚ)

end A126249

/-! ## A126249.P18078226856819873471

`A007531(A006512(n+1))/6`
-/

namespace A126249.P18078226856819873471
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007531 (A006512 (n + 1)).toNat : ℚ) / 6

end

end A126249.P18078226856819873471

namespace A126249

/-- `A007531(A006512(n+1))/6` -/
def P18078226856819873471.Spec : Prop :=
  ∀ n, P18078226856819873471.a n = (A126249 (n + 1) : ℚ)

end A126249

/-! ## A126249.P16324585516070149768

`C(A006512(1+n), 3)`
-/

namespace A126249.P16324585516070149768
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A006512 (1 + n)).toNat 3

end

end A126249.P16324585516070149768

namespace A126249

/-- `C(A006512(1+n), 3)` -/
def P16324585516070149768.Spec : Prop :=
  ∀ n, (P16324585516070149768.a n : ℤ) = A126249 (n + 1)

end A126249

/-! ## A126249.P4322063404748230955

`C(A014574(n+1)+1, 3)`
-/

namespace A126249.P4322063404748230955
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A014574 (n + 1) + 1).toNat 3

end

end A126249.P4322063404748230955

namespace A126249

/-- `C(A014574(n+1)+1, 3)` -/
def P4322063404748230955.Spec : Prop :=
  ∀ n, (P4322063404748230955.a n : ℤ) = A126249 (n + 1)

end A126249

/-! ## A126249.P13550620924372024586

`C(A001359(n+1)+2, 3)`
-/

namespace A126249.P13550620924372024586
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A001359 (n + 1) + 2).toNat 3

end

end A126249.P13550620924372024586

namespace A126249

/-- `C(A001359(n+1)+2, 3)` -/
def P13550620924372024586.Spec : Prop :=
  ∀ n, (P13550620924372024586.a n : ℤ) = A126249 (n + 1)

end A126249

/-! ## A126249.P13203233144741066119

`C(A067829(n+2), 3)`
-/

namespace A126249.P13203233144741066119
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A067829 (n + 2)).toNat 3

end

end A126249.P13203233144741066119

namespace A126249

/-- `C(A067829(n+2), 3)` -/
def P13203233144741066119.Spec : Prop :=
  ∀ n, (P13203233144741066119.a n : ℤ) = A126249 (n + 1)

end A126249

/-! ## A126249.P2882977371207303265

`C(p?[A320391(n+1)], 3)`
-/

namespace A126249.P2882977371207303265
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320391 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat 3

end

end A126249.P2882977371207303265

namespace A126249

/-- `C(p?[A320391(n+1)], 3)` -/
def P2882977371207303265.Spec : Prop :=
  ∀ n, (P2882977371207303265.a n : ℤ) = A126249 (n + 1)

end A126249

/-! ## A126249.P1027831744725011134

`C(A077800(2*(n+1)), 3)`
-/

namespace A126249.P1027831744725011134
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A077800 (2 * (n + 1))).toNat 3

end

end A126249.P1027831744725011134

namespace A126249

/-- `C(A077800(2*(n+1)), 3)` -/
def P1027831744725011134.Spec : Prop :=
  ∀ n, (P1027831744725011134.a n : ℤ) = A126249 (n + 1)

end A126249

/-! ## A126249.P8899769915560055676

`C(p?[A139690(n+1)], 3)`
-/

namespace A126249.P8899769915560055676
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139690 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat 3

end

end A126249.P8899769915560055676

namespace A126249

/-- `C(p?[A139690(n+1)], 3)` -/
def P8899769915560055676.Spec : Prop :=
  ∀ n, (P8899769915560055676.a n : ℤ) = A126249 (n + 1)

end A126249

/-! ## A126249.P6309997409708091210

`C(p?[A000040(n+1)+2], 3)`
-/

namespace A126249.P6309997409708091210
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat 3

end

end A126249.P6309997409708091210

namespace A126249

/-- `C(p?[A000040(n+1)+2], 3)` -/
def P6309997409708091210.Spec : Prop :=
  ∀ n, (P6309997409708091210.a n : ℤ) = A126249 (n + 1)

end A126249

/-! ## A126249.P11843788449554351040

`C(p?[A040976(n+1)]+2, 3)`
-/

namespace A126249.P11843788449554351040
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040976 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + 2).toNat 3

end

end A126249.P11843788449554351040

namespace A126249

/-- `C(p?[A040976(n+1)]+2, 3)` -/
def P11843788449554351040.Spec : Prop :=
  ∀ n, (P11843788449554351040.a n : ℤ) = A126249 (n + 1)

end A126249

/-! ## A126249.P11685693193461195489

`A126995(A155752(n+1))`
-/

namespace A126249.P11685693193461195489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126995 (A155752 (n + 1)).toNat

end

end A126249.P11685693193461195489

namespace A126249

/-- `A126995(A155752(n+1))` -/
def P11685693193461195489.Spec : Prop :=
  ∀ n, P11685693193461195489.a n = A126249 (n + 1)

end A126249

/-! ## A126249.P7961880450415102517

`C(A094743(n+2), 3)`
-/

namespace A126249.P7961880450415102517
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A094743 (n + 2)).toNat 3

end

end A126249.P7961880450415102517

namespace A126249

/-- `C(A094743(n+2), 3)` -/
def P7961880450415102517.Spec : Prop :=
  ∀ n, (P7961880450415102517.a n : ℤ) = A126249 (n + 1)

end A126249

/-! ## A126249.P1050416068682751769

`A000447(A040040(n+1))`
-/

namespace A126249.P1050416068682751769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000447 (A040040 (n + 1)).toNat

end

end A126249.P1050416068682751769

namespace A126249

/-- `A000447(A040040(n+1))` -/
def P1050416068682751769.Spec : Prop :=
  ∀ n, P1050416068682751769.a n = A126249 (n + 1)

end A126249

/-! ## A126249.P4225573037232189681

`C(p?[A014091(n+1)], 3)`
-/

namespace A126249.P4225573037232189681
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014091 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat 3

end

end A126249.P4225573037232189681

namespace A126249

/-- `C(p?[A014091(n+1)], 3)` -/
def P4225573037232189681.Spec : Prop :=
  ∀ n, (P4225573037232189681.a n : ℤ) = A126249 (n + 1)

end A126249

/-! ## A126249.P14505058999883529341

`A000292(A001359(n+1))`
-/

namespace A126249.P14505058999883529341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000292 (A001359 (n + 1)).toNat

end

end A126249.P14505058999883529341

namespace A126249

/-- `A000292(A001359(n+1))` -/
def P14505058999883529341.Spec : Prop :=
  ∀ n, P14505058999883529341.a n = A126249 (n + 1)

end A126249

/-! ## A126249.P16077935655435461102

`A050188(A006512(n+1))`
-/

namespace A126249.P16077935655435461102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050188 (A006512 (n + 1)).toNat

end

end A126249.P16077935655435461102

namespace A126249

/-- `A050188(A006512(n+1))` -/
def P16077935655435461102.Spec : Prop :=
  ∀ n, P16077935655435461102.a n = A126249 (n + 1)

end A126249

/-! ## A126249.P17412166741801547078

`A212767(A124588(n+2))`
-/

namespace A126249.P17412166741801547078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212767 (A124588 (n + 2)).toNat

end

end A126249.P17412166741801547078

namespace A126249

/-- `A212767(A124588(n+2))` -/
def P17412166741801547078.Spec : Prop :=
  ∀ n, P17412166741801547078.a n = A126249 (n + 1)

end A126249

/-!
# A126251: a(n) = (p+2)!/p! where p is the n-th lesser twin prime, A001359(n).

The programs for A126251, the canonical program `A126251.P11782927030317961986` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A126251 has offset 1).

The definition of A126251 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A082669, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A126251.P11782927030317961986

`2*A082669(n+1)`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A126251

/-- `2*A082669(n+1)` -/
def P11782927030317961986.Spec : Prop :=
  ∀ n, P11782927030317961986.a n = A126251 (n + 1)

theorem P11782927030317961986.correct : P11782927030317961986.Spec := by
  intro n
  simp only [A126251, Nat.add_sub_cancel]

end A126251

/-! ## A126251.P5987460889800004699

`A328493(1+n)+1`
-/

namespace A126251.P5987460889800004699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328493 (1 + n) + 1

end

end A126251.P5987460889800004699

namespace A126251

/-- `A328493(1+n)+1` -/
def P5987460889800004699.Spec : Prop :=
  ∀ n, P5987460889800004699.a n = A126251 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5987460889800004699.correct : P5987460889800004699.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A126251] [A126251.P5987460889800004699.a, A126251.P11782927030317961986.a] [A082669, A082669.P14570956005503308455.a, A328493, A328493.P13594218802109558231.a, A006512, A006512.P8157243218962949380.a, A001359, A001359.P8865495035699438537.a, A077800, A077800.P16009445446139691322.a]

end A126251

/-! ## A126251.P12783871446970104643

`2*C(A006512(1+n), 2)`
-/

namespace A126251.P12783871446970104643
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * Nat.choose (A006512 (1 + n)).toNat 2

end

end A126251.P12783871446970104643

namespace A126251

/-- `2*C(A006512(1+n), 2)` -/
def P12783871446970104643.Spec : Prop :=
  ∀ n, (P12783871446970104643.a n : ℤ) = A126251 (n + 1)

end A126251

/-! ## A126251.P7878972779088118998

`2*C(sqrt(A108604(1+n)), 2)`
-/

namespace A126251.P7878972779088118998
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * Nat.choose (SequenceMachineLib.roundAway (Real.sqrt (A108604 (1 + n) : ℝ))).toNat 2

end

end A126251.P7878972779088118998

namespace A126251

/-- `2*C(sqrt(A108604(1+n)), 2)` -/
def P7878972779088118998.Spec : Prop :=
  ∀ n, (P7878972779088118998.a n : ℤ) = A126251 (n + 1)

end A126251

/-! ## A126251.P9230931622141615097

`2*C(A014574(n+1)+1, 2)`
-/

namespace A126251.P9230931622141615097
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * Nat.choose (A014574 (n + 1) + 1).toNat 2

end

end A126251.P9230931622141615097

namespace A126251

/-- `2*C(A014574(n+1)+1, 2)` -/
def P9230931622141615097.Spec : Prop :=
  ∀ n, (P9230931622141615097.a n : ℤ) = A126251 (n + 1)

end A126251

/-! ## A126251.P3467300403844310798

`2*C(A001359(n+1)+2, 2)`
-/

namespace A126251.P3467300403844310798
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * Nat.choose (A001359 (n + 1) + 2).toNat 2

end

end A126251.P3467300403844310798

namespace A126251

/-- `2*C(A001359(n+1)+2, 2)` -/
def P3467300403844310798.Spec : Prop :=
  ∀ n, (P3467300403844310798.a n : ℤ) = A126251 (n + 1)

end A126251

/-! ## A126251.P17375230717398465771

`A037074(n+1)+A006512(n+1)`
-/

namespace A126251.P17375230717398465771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037074 (n + 1) + A006512 (n + 1)

end

end A126251.P17375230717398465771

namespace A126251

/-- `A037074(n+1)+A006512(n+1)` -/
def P17375230717398465771.Spec : Prop :=
  ∀ n, P17375230717398465771.a n = A126251 (n + 1)

end A126251

/-! ## A126251.P7394936162611883709

`A075369(n+1)+A014574(n+1)`
-/

namespace A126251.P7394936162611883709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075369 (n + 1) + A014574 (n + 1)

end

end A126251.P7394936162611883709

namespace A126251

/-- `A075369(n+1)+A014574(n+1)` -/
def P7394936162611883709.Spec : Prop :=
  ∀ n, P7394936162611883709.a n = A126251 (n + 1)

end A126251

/-! ## A126251.P12255673971583473341

`A108604(n+1)-A006512(n+1)`
-/

namespace A126251.P12255673971583473341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108604 (n + 1) - A006512 (n + 1)

end

end A126251.P12255673971583473341

namespace A126251

/-- `A108604(n+1)-A006512(n+1)` -/
def P12255673971583473341.Spec : Prop :=
  ∀ n, P12255673971583473341.a n = A126251 (n + 1)

end A126251

/-! ## A126251.P8788686960940917356

`A135286(n+1)-A167132(n+1)`
-/

namespace A126251.P8788686960940917356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135286 (n + 1) - A167132 (n + 1)

end

end A126251.P8788686960940917356

namespace A126251

/-- `A135286(n+1)-A167132(n+1)` -/
def P8788686960940917356.Spec : Prop :=
  ∀ n, P8788686960940917356.a n = A126251 (n + 1)

end A126251

/-! ## A126251.P17806716317763505276

`A362941(n+1)-A014574(n+1)`
-/

namespace A126251.P17806716317763505276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362941 (n + 1) - A014574 (n + 1)

end

end A126251.P17806716317763505276

namespace A126251

/-- `A362941(n+1)-A014574(n+1)` -/
def P17806716317763505276.Spec : Prop :=
  ∀ n, P17806716317763505276.a n = A126251 (n + 1)

end A126251

/-! ## A126251.P15102051154405062641

`A006512(n+1)*A014574(n+1)`
-/

namespace A126251.P15102051154405062641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006512 (n + 1) * A014574 (n + 1)

end

end A126251.P15102051154405062641

namespace A126251

/-- `A006512(n+1)*A014574(n+1)` -/
def P15102051154405062641.Spec : Prop :=
  ∀ n, P15102051154405062641.a n = A126251 (n + 1)

end A126251

/-! ## A126251.P15671629360473948200

`A040040(n+1)*A176810(n+1)`
-/

namespace A126251.P15671629360473948200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040040 (n + 1) * A176810 (n + 1)

end

end A126251.P15671629360473948200

namespace A126251

/-- `A040040(n+1)*A176810(n+1)` -/
def P15671629360473948200.Spec : Prop :=
  ∀ n, P15671629360473948200.a n = A126251 (n + 1)

end A126251

/-! ## A126251.P8927263297442100933

`A126248(n+1)/A001359(n+1)`
-/

namespace A126251.P8927263297442100933
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A126248 (n + 1) : ℚ) / (A001359 (n + 1) : ℚ)

end

end A126251.P8927263297442100933

namespace A126251

/-- `A126248(n+1)/A001359(n+1)` -/
def P8927263297442100933.Spec : Prop :=
  ∀ n, P8927263297442100933.a n = (A126251 (n + 1) : ℚ)

end A126251

/-! ## A126251.P7587621344309215247

`A037074(n+1)+A054735(n+1)-A001359(n+1)`
-/

namespace A126251.P7587621344309215247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037074 (n + 1) + (A054735 (n + 1) - A001359 (n + 1))

end

end A126251.P7587621344309215247

namespace A126251

/-- `A037074(n+1)+A054735(n+1)-A001359(n+1)` -/
def P7587621344309215247.Spec : Prop :=
  ∀ n, P7587621344309215247.a n = A126251 (n + 1)

end A126251

/-! ## A126251.P8446321339797155980

`A135285(n+1)+A006512(n+1)+A001359(n+2)`
-/

namespace A126251.P8446321339797155980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135285 (n + 1) + A006512 (n + 1) + A001359 (n + 2)

end

end A126251.P8446321339797155980

namespace A126251

/-- `A135285(n+1)+A006512(n+1)+A001359(n+2)` -/
def P8446321339797155980.Spec : Prop :=
  ∀ n, P8446321339797155980.a n = A126251 (n + 1)

end A126251

/-! ## A126251.P712504085685807965

`A135285(n+1)+A135283(n+1)-A001359(n+1)`
-/

namespace A126251.P712504085685807965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135285 (n + 1) + A135283 (n + 1) - A001359 (n + 1)

end

end A126251.P712504085685807965

namespace A126251

/-- `A135285(n+1)+A135283(n+1)-A001359(n+1)` -/
def P712504085685807965.Spec : Prop :=
  ∀ n, P712504085685807965.a n = A126251 (n + 1)

end A126251

/-! ## A126251.P3234975822383528671

`A135286(n+1)+A135284(n+1)-A001359(n+1)`
-/

namespace A126251.P3234975822383528671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135286 (n + 1) + A135284 (n + 1) - A001359 (n + 1)

end

end A126251.P3234975822383528671

namespace A126251

/-- `A135286(n+1)+A135284(n+1)-A001359(n+1)` -/
def P3234975822383528671.Spec : Prop :=
  ∀ n, P3234975822383528671.a n = A126251 (n + 1)

end A126251

/-! ## A126251.P16740540378241248891

`(A006512(n+1)+A006512(n+1))*A040040(n+1)`
-/

namespace A126251.P16740540378241248891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A006512 (n + 1) + A006512 (n + 1)) * A040040 (n + 1)

end

end A126251.P16740540378241248891

namespace A126251

/-- `(A006512(n+1)+A006512(n+1))*A040040(n+1)` -/
def P16740540378241248891.Spec : Prop :=
  ∀ n, P16740540378241248891.a n = A126251 (n + 1)

end A126251

/-! ## A126251.P10888979620857593987

`2*C(A067829(n+2), 2)`
-/

namespace A126251.P10888979620857593987
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * Nat.choose (A067829 (n + 2)).toNat 2

end

end A126251.P10888979620857593987

namespace A126251

/-- `2*C(A067829(n+2), 2)` -/
def P10888979620857593987.Spec : Prop :=
  ∀ n, (P10888979620857593987.a n : ℤ) = A126251 (n + 1)

end A126251

/-!
# A126253: a(n) = n-th integer from among those positive integers which are each coprime to exactly one prime dividing n.

The programs for A126253, there is no canonical definition to state claims against.
-/

/-! ## A126253.P17584110973882735287

`A000203(n+2)-A035185(A306076(2*(n+1)))`
-/

namespace A126253.P17584110973882735287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 2) - A035185 (A306076 (2 * (n + 1))).toNat

end

end A126253.P17584110973882735287

/-!
# A126254: Number of distinct terms i^j for 1 <= i,j <= n.

The programs for A126254, there is no canonical definition to state claims against.
-/

/-! ## A126254.P6662553556347554436

`A023443(A303748(n+1))`
-/

namespace A126254.P6662553556347554436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A303748 (n + 1)).toNat

end

end A126254.P6662553556347554436

/-!
# A126255: Number of distinct terms i^j for 2 <= i,j <= n.

The programs for A126255, there is no canonical definition to state claims against.
-/

/-! ## A126255.P8742615049999782960

`∑[A213183(∑[A236345(n+2)])]`
-/

namespace A126255.P8742615049999782960
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236345 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213183 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A126255.P8742615049999782960

/-!
# A126256: Number of distinct terms in rows 0 through n of Pascal's triangle.

The programs for A126256, there is no canonical definition to state claims against.
-/

/-! ## A126256.P11107471296283642119

`∑[A126257(n)]`
-/

namespace A126256.P11107471296283642119
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126257 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A126256.P11107471296283642119

/-! ## A126256.P12401793406087234620

`a(n-1)+A126257(n)+A000038(n)` with `a(0)=1`
-/

namespace A126256.P12401793406087234620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A126257 n + A000038 n)

end

end A126256.P12401793406087234620

/-! ## A126256.P8434214796513166370

`a(n-1)+A057427(n)*A126257(n)` with `a(0)=1`
-/

namespace A126256.P8434214796513166370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + A057427 n * A126257 n

end

end A126256.P8434214796513166370

/-! ## A126256.P12511294372804383666

`a(n-1)+A126257(n)%A005843(n)` with `a(0)=1`
-/

namespace A126256.P12511294372804383666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + Int.tmod (A126257 n) (A005843 n)

end

end A126256.P12511294372804383666

/-! ## A126256.P3719184009029343824

`fp[A265912(n+1)]`
-/

namespace A126256.P3719184009029343824
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265912 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A126256.P3719184009029343824

/-!
# A126258: Triangle generated by Pascal's rule with left diagonal = [1,0,2,0,3,0,4,...] (A000027 with interpolated zeros) and right diagonal = [1,1,1,1,1,...].

The programs for A126258, the canonical program `A126258.P18323635491163477947` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A126258 has offset 0).

The definition of A126258 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A126258.P18323635491163477947

`A059260(n)+T(n-2,k)` with `a(0)=1`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A126258

/-- `A059260(n)+T(n-2,k)` -/
def P18323635491163477947.Spec : Prop :=
  ∀ n, P18323635491163477947.a n = A126258 n

theorem P18323635491163477947.correct : P18323635491163477947.Spec := by
  intro n
  simp only [A126258]

end A126258

/-! ## A126258.P7928430125901206976

`A128176(n+1)-T(n-1,k)` with `a(0)=1`
-/

namespace A126258.P7928430125901206976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A128176 (n + 1) - SequenceMachineLib.triUp a n

end

end A126258.P7928430125901206976

namespace A126258

/-- `A128176(n+1)-T(n-1,k)` -/
def P7928430125901206976.Spec : Prop :=
  ∀ n, P7928430125901206976.a n = A126258 n

end A126258

/-! ## A126258.P2932752647363463152

`A128256(A014132(1+n))`
-/

namespace A126258.P2932752647363463152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128256 (A014132 (1 + n)).toNat

end

end A126258.P2932752647363463152

namespace A126258

/-- `A128256(A014132(1+n))` -/
def P2932752647363463152.Spec : Prop :=
  ∀ n, P2932752647363463152.a n = A126258 n

end A126258

/-! ## A126258.P7024420394810023923

`A062534(lt[0, col(n)-1])`
-/

namespace A126258.P7024420394810023923
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triCol n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062534 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A126258.P7024420394810023923

namespace A126258

/-- `A062534(lt[0, col(n)-1])` -/
def P7024420394810023923.Spec : Prop :=
  ∀ n, P7024420394810023923.a n = A126258 n

end A126258

/-!
# A126260: Irregular triangle read by rows where row n contains the positive integers k, k<=n, where every positive integer <=k and coprime to k is also coprime to n.

The programs for A126260, there is no canonical definition to state claims against.
-/

/-! ## A126260.P7535322461016830386

`A002260(∑[A126307(A211437(n))])`
-/

namespace A126260.P7535322461016830386
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126307 (A211437 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A126260.P7535322461016830386

/-!
# A126261: a(n) is the numerator of the sum of the reciprocals of the positive integers k, k<=n, where every positive integer <= k and coprime to k is also coprime to n.

The programs for A126261, there is no canonical definition to state claims against.
-/

/-! ## A126261.P63303669793585069

`A001008(n+1)%A331415(A253350(2*n+3))`
-/

namespace A126261.P63303669793585069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001008 (n + 1)) (A331415 (A253350 (2 * n + 3)).toNat)

end

end A126261.P63303669793585069

/-!
# A126262: a(n) is the denominator of the sum of the reciprocals of the positive integers k, k<=n, where every positive integer <= k and coprime to k is also coprime to n.

The programs for A126262, there is no canonical definition to state claims against.
-/

/-! ## A126262.P10752964994544298382

`A002805(n+1)-A324180(A077559(n+1))`
-/

namespace A126262.P10752964994544298382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002805 (n + 1) - A324180 (A077559 (n + 1)).toNat

end

end A126262.P10752964994544298382

/-! ## A126262.P12224941188093752777

`A022404(n+1)/A333175(A197396(n+1))`
-/

namespace A126262.P12224941188093752777
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A022404 (n + 1) : ℚ) / (A333175 (A197396 (n + 1)).toNat : ℚ)

end

end A126262.P12224941188093752777

/-!
# A126263: List of primes generated by factoring successive integers in Sylvester's sequence (A000058).

The programs for A126263, there is no canonical definition to state claims against.
-/

/-! ## A126263.P4205425610335004579

`A082910(A002110(n))`
-/

namespace A126263.P4205425610335004579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082910 (A002110 n).toNat

end

end A126263.P4205425610335004579

/-! ## A126263.P259635375666961089

`A375543(A100793(n))`
-/

namespace A126263.P259635375666961089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375543 (A100793 n).toNat

end

end A126263.P259635375666961089

/-!
# A126264: a(n) = 5*n^2 + 3*n.

The programs for A126264, the canonical program `A126264.P6649181285063801082` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A126264 has offset 1).

The definition of A126264 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `5*(n+1)²+3*(n+1)` (program `A126264.P6649181285063801082`, by `A126264.P6649181285063801082.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A126264.P5704209047569857653

`ogf((8+2x)/(1-3x+3x^2-x^3))`
-/

namespace A126264.P5704209047569857653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [8, 2] [1, -3, 3, -1] n

end

end A126264.P5704209047569857653

namespace A126264

/-- `ogf((8+2x)/(1-3x+3x^2-x^3))` -/
def P5704209047569857653.Spec : Prop :=
  ∀ n, P5704209047569857653.a n = A126264 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P5704209047569857653.correct : P5704209047569857653.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A126264, Nat.add_sub_cancel, A126264.P5704209047569857653.a, A126264.P6649181285063801082.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A126264

/-! ## A126264.P3351656890722603458

`(n+1)*(5*(n+1)+3)`
-/

namespace A126264.P3351656890722603458
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * (5 * (n + 1) + 3)

end

end A126264.P3351656890722603458

namespace A126264

/-- `(n+1)*(5*(n+1)+3)` -/
def P3351656890722603458.Spec : Prop :=
  ∀ n, (P3351656890722603458.a n : ℤ) = A126264 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P3351656890722603458.correct : P3351656890722603458.Spec := by
  intro n
  simp only [A126264, Nat.add_sub_cancel, A126264.P3351656890722603458.a, A126264.P6649181285063801082.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A126264

/-! ## A126264.P6649181285063801082

`5*(n+1)²+3*(n+1)`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A126264

/-- `5*(n+1)²+3*(n+1)` -/
def P6649181285063801082.Spec : Prop :=
  ∀ n, (P6649181285063801082.a n : ℤ) = A126264 (n + 1)

theorem P6649181285063801082.correct : P6649181285063801082.Spec := by
  intro n
  simp only [A126264, Nat.add_sub_cancel]

end A126264

/-! ## A126264.P15054809945926987233

`∑[lcm(2, 8+10*n)]`
-/

namespace A126264.P15054809945926987233
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 (8 + 10 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A126264.P15054809945926987233

namespace A126264

/-- `∑[lcm(2, 8+10*n)]` -/
def P15054809945926987233.Spec : Prop :=
  ∀ n, (P15054809945926987233.a n : ℤ) = A126264 (n + 1)

end A126264

/-! ## A126264.P12387685097112924991

`∑[xor(1, 10*n)+7]`
-/

namespace A126264.P12387685097112924991
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (10 * n) + 7

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A126264.P12387685097112924991

namespace A126264

/-- `∑[xor(1, 10*n)+7]` -/
def P12387685097112924991.Spec : Prop :=
  ∀ n, (P12387685097112924991.a n : ℤ) = A126264 (n + 1)

end A126264

/-! ## A126264.P5810837534691254223

`∑[10+a(n-1)]` with `a(0)=8`
-/

namespace A126264.P5810837534691254223
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [8] fun n f1 =>
  10 + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A126264.P5810837534691254223

namespace A126264

/-- `∑[10+a(n-1)]` -/
def P5810837534691254223.Spec : Prop :=
  ∀ n, (P5810837534691254223.a n : ℤ) = A126264 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P5810837534691254223.correct : P5810837534691254223.Spec := by
  sequence_tactic Tactics.keepers_merged [A126264] [A126264.P5810837534691254223.f1, A126264.P5810837534691254223.a, A126264.P6649181285063801082.a] []

end A126264

/-! ## A126264.P12436606165058341509

`∑[ogf((8+2x)/(1-2x+x^2))]`
-/

namespace A126264.P12436606165058341509
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [8, 2] [1, -2, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A126264.P12436606165058341509

namespace A126264

/-- `∑[ogf((8+2x)/(1-2x+x^2))]` -/
def P12436606165058341509.Spec : Prop :=
  ∀ n, P12436606165058341509.a n = A126264 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P12436606165058341509.correct : P12436606165058341509.Spec := by
  sequence_tactic Tactics.keepers_merged [A126264] [A126264.P12436606165058341509.f1, A126264.P12436606165058341509.a, A126264.P6649181285063801082.a] []

end A126264

/-! ## A126264.P14206583614663454622

`∑[A017365(n)]`
-/

namespace A126264.P14206583614663454622
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017365 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A126264.P14206583614663454622

namespace A126264

/-- `∑[A017365(n)]` -/
def P14206583614663454622.Spec : Prop :=
  ∀ n, P14206583614663454622.a n = A126264 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14206583614663454622.correct : P14206583614663454622.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A126264] [A126264.P14206583614663454622.f1, A126264.P14206583614663454622.a, A126264.P6649181285063801082.a] [A017365, A017365.P3452265278948084008.a]

end A126264

/-! ## A126264.P2539784823675664422

`∑[sqrt(A017366(n))]`
-/

namespace A126264.P2539784823675664422
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A017366 n : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A126264.P2539784823675664422

namespace A126264

/-- `∑[sqrt(A017366(n))]` -/
def P2539784823675664422.Spec : Prop :=
  ∀ n, P2539784823675664422.a n = (A126264 (n + 1) : ℝ)

end A126264

/-! ## A126264.P8839669869450253062

`Δ[2*A162148(n)]`
-/

namespace A126264.P8839669869450253062
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A162148 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A126264.P8839669869450253062

namespace A126264

/-- `Δ[2*A162148(n)]` -/
def P8839669869450253062.Spec : Prop :=
  ∀ n, P8839669869450253062.a n = A126264 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8839669869450253062.correct : P8839669869450253062.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A126264] [A126264.P8839669869450253062.f1, A126264.P8839669869450253062.a, A126264.P6649181285063801082.a] [A162148, A162148.P5430377255311413739.a]

end A126264

/-! ## A126264.P6704343948068524492

`(A134153(n+1)-1)/3`
-/

namespace A126264.P6704343948068524492
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A134153 (n + 1) - 1 : ℚ) / 3

end

end A126264.P6704343948068524492

namespace A126264

/-- `(A134153(n+1)-1)/3` -/
def P6704343948068524492.Spec : Prop :=
  ∀ n, P6704343948068524492.a n = (A126264 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P6704343948068524492.correct : P6704343948068524492.Spec := by
  intro n
  simp only [A126264, Nat.add_sub_cancel, A126264.P6704343948068524492.a, A126264.P6649181285063801082.a, A134153, A134153.P5690147584663230572.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A126264

/-! ## A126264.P17060725141130188202

`∑[A016885(2*n+1)]`
-/

namespace A126264.P17060725141130188202
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016885 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A126264.P17060725141130188202

namespace A126264

/-- `∑[A016885(2*n+1)]` -/
def P17060725141130188202.Spec : Prop :=
  ∀ n, P17060725141130188202.a n = A126264 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17060725141130188202.correct : P17060725141130188202.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A126264] [A126264.P17060725141130188202.f1, A126264.P17060725141130188202.a, A126264.P6649181285063801082.a] [A016885, A016885.P12442016633976001399.a]

end A126264

/-! ## A126264.P8954306277276595725

`∑[A168456(2*n+1)]`
-/

namespace A126264.P8954306277276595725
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168456 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A126264.P8954306277276595725

namespace A126264

/-- `∑[A168456(2*n+1)]` -/
def P8954306277276595725.Spec : Prop :=
  ∀ n, P8954306277276595725.a n = A126264 (n + 1)

end A126264

/-! ## A126264.P1656296140938557341

`∑[sqrt(A016886(2*n+1))]`
-/

namespace A126264.P1656296140938557341
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A016886 (2 * n + 1) : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A126264.P1656296140938557341

namespace A126264

/-- `∑[sqrt(A016886(2*n+1))]` -/
def P1656296140938557341.Spec : Prop :=
  ∀ n, P1656296140938557341.a n = (A126264 (n + 1) : ℝ)

end A126264

/-! ## A126264.P18039301569669740471

`A115006(2*(n+1))`
-/

namespace A126264.P18039301569669740471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115006 (2 * (n + 1))

end

end A126264.P18039301569669740471

namespace A126264

/-- `A115006(2*(n+1))` -/
def P18039301569669740471.Spec : Prop :=
  ∀ n, P18039301569669740471.a n = A126264 (n + 1)

end A126264

/-! ## A126264.P8320206453454817846

`A210982(2*(n+1))`
-/

namespace A126264.P8320206453454817846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210982 (2 * (n + 1))

end

end A126264.P8320206453454817846

namespace A126264

/-- `A210982(2*(n+1))` -/
def P8320206453454817846.Spec : Prop :=
  ∀ n, P8320206453454817846.a n = A126264 (n + 1)

end A126264

/-! ## A126264.P7972357880707957985

`A183871(A016897(n))`
-/

namespace A126264.P7972357880707957985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183871 (A016897 n).toNat

end

end A126264.P7972357880707957985

namespace A126264

/-- `A183871(A016897(n))` -/
def P7972357880707957985.Spec : Prop :=
  ∀ n, P7972357880707957985.a n = A126264 (n + 1)

end A126264

/-! ## A126264.P16769030754196051699

`∩[A183871(n+1), A210982(n)]`
-/

namespace A126264.P16769030754196051699
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183871 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210982 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A126264.P16769030754196051699

namespace A126264

/-- `∩[A183871(n+1), A210982(n)]` -/
def P16769030754196051699.Spec : Prop :=
  ∀ n, (P16769030754196051699.a n : ℤ) = A126264 (n + 1)

end A126264

/-! ## A126264.P9201234048571607345

`A011858(A016873(n+1))`
-/

namespace A126264.P9201234048571607345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011858 (A016873 (n + 1)).toNat

end

end A126264.P9201234048571607345

namespace A126264

/-- `A011858(A016873(n+1))` -/
def P9201234048571607345.Spec : Prop :=
  ∀ n, P9201234048571607345.a n = A126264 (n + 1)

end A126264

/-! ## A126264.P15770983027789573016

`A000115(A017377(n))`
-/

namespace A126264.P15770983027789573016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000115 (A017377 n).toNat

end

end A126264.P15770983027789573016

namespace A126264

/-- `A000115(A017377(n))` -/
def P15770983027789573016.Spec : Prop :=
  ∀ n, P15770983027789573016.a n = A126264 (n + 1)

end A126264

/-!
# A126266: A diagonal of triangle A126265: a(n) = A126265(n+1,n).

The programs for A126266, there is no canonical definition to state claims against.
-/

/-! ## A126266.P17946994612130146743

`A126265(n+1+∑[C(n, 2)]+n)`
-/

namespace A126266.P17946994612130146743
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126265 (n + 1 + (∑ j ∈ Finset.range (n + 1), f1 j + n))

end

end A126266.P17946994612130146743

/-!
# A126267: A diagonal of triangle A126265: a(n) = A126265(n+2,n).

The programs for A126267, there is no canonical definition to state claims against.
-/

/-! ## A126267.P12647243373642629834

`A126265(∑[∑[n]+2])`
-/

namespace A126267.P12647243373642629834
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126265 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A126267.P12647243373642629834

/-! ## A126267.P9097353089810129955

`lcm(A006528(n+1), A073043(A279026(n+1)))`
-/

namespace A126267.P9097353089810129955
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A006528 (n + 1)) (A073043 (A279026 (n + 1)).toNat)

end

end A126267.P9097353089810129955

/-!
# A126268: Triangle read by rows: row n gives lengths of Huffman codes with n (>= 3) symbols, where symbol[k] has frequency k (k=1,..,n), in increasing k.

The programs for A126268, there is no canonical definition to state claims against.
-/

/-! ## A126268.P3829754777693043354

`A001221(or(A000081(n), A092269(n+10)))`
-/

namespace A126268.P3829754777693043354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (Int.lor (A000081 n) (A092269 (n + 10))).toNat

end

end A126268.P3829754777693043354

/-!
# A126269: Numbers k such that hcl(k,k) < hcl(k,k-1) where hcl(k,i) is the Huffman code length; see comments.

The programs for A126269, there is no canonical definition to state claims against.
-/

/-! ## A126269.P6075523514535369225

`ogf((3+4x-2x^3)/(1-3x^2+2x^4))`
-/

namespace A126269.P6075523514535369225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 4, 0, -2] [1, 0, -3, 0, 2] n

end

end A126269.P6075523514535369225

/-! ## A126269.P14043753771579645714

`3*a(n-2)-2*a(n-4)` with `a(0)=3, a(1)=4, a(2)=9, a(3)=10`
-/

namespace A126269.P14043753771579645714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 4, 9, 10] fun n a =>
  3 * a (n - 2) - 2 * a (n - 4)

end

end A126269.P14043753771579645714

/-! ## A126269.P13125369050589963903

`record[n-xor(n, -(n+3))]`
-/

namespace A126269.P13125369050589963903
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - Int.xor (n : ℤ) (-(n + 3 : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A126269.P13125369050589963903

/-! ## A126269.P10177992349779164999

`record[xor(n, n+2)+1+n]`
-/

namespace A126269.P10177992349779164999
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (n + 2) + 1 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A126269.P10177992349779164999

/-! ## A126269.P2862690519983403255

`1+gcd(2, n)*a(n-1)` with `a(0)=3`
-/

namespace A126269.P2862690519983403255
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3] fun n a =>
  1 + Nat.gcd 2 n * a (n - 1)

end

end A126269.P2862690519983403255

/-!
# A126271: a(n) = order of Galois group of the polynomial P(x) + n if P(x) + n (after dividing by the gcd of its coefficients) is irreducible, otherwise a(n) = 0, where P(x) = 128*x^8 - 256*x^6 + 160*x^4 - 32*x^2 + 1.

The programs for A126271, there is no canonical definition to state claims against.
-/

/-! ## A126271.P18323729235214918039

`32/A014709(A186114(n+1))`
-/

namespace A126271.P18323729235214918039
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  32 / (A014709 (A186114 (n + 1)).toNat : ℚ)

end

end A126271.P18323729235214918039

/-! ## A126271.P1601971744112943771

`A040240(and(A007259(n), A190129(n+1)))`
-/

namespace A126271.P1601971744112943771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040240 (Int.land (A007259 n) (A190129 (n + 1))).toNat

end

end A126271.P1601971744112943771

/-! ## A126271.P17882890644344032115

`32/A333254(A329758(n+1))`
-/

namespace A126271.P17882890644344032115
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  32 / (A333254 (A329758 (n + 1)).toNat : ℚ)

end

end A126271.P17882890644344032115

/-! ## A126271.P10568029212879555790

`A040241(A276937(ceil((n+1)/π+n))²)`
-/

namespace A126271.P10568029212879555790
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040241 (A276937 ⌈(n + 1 : ℝ) / Real.pi + (n : ℝ)⌉.toNat ^ 2).toNat

end

end A126271.P10568029212879555790

/-! ## A126271.P4112162446873031244

`A069256(A241046(n+2))`
-/

namespace A126271.P4112162446873031244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069256 (A241046 (n + 2)).toNat

end

end A126271.P4112162446873031244

/-!
# A126272: a(1)=27; if n = Product p_i^e_i, n>1, then a(n) = Product p_{i+2}^{e_i+2}.

The programs for A126272, the canonical program `A126272.P6684349572185641805` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A126272 has offset 1).

The definition of A126272 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A126272.P6684349572185641805

`A045972(n+1)²/A045966(n+1)`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A126272

/-- `A045972(n+1)²/A045966(n+1)` -/
def P6684349572185641805.Spec : Prop :=
  ∀ n, P6684349572185641805.a n = (A126272 (n + 1) : ℚ)

end A126272

/-! ## A126272.P14242297757353077495

`A045971(A045965(1+n))`
-/

namespace A126272.P14242297757353077495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045971 (A045965 (1 + n)).toNat

end

end A126272.P14242297757353077495

namespace A126272

/-- `A045971(A045965(1+n))` -/
def P14242297757353077495.Spec : Prop :=
  ∀ n, P14242297757353077495.a n = A126272 (n + 1)

end A126272

/-! ## A126272.P11160834349431929061

`A361264(A045966(n+1))`
-/

namespace A126272.P11160834349431929061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361264 (A045966 (n + 1)).toNat

end

end A126272.P11160834349431929061

namespace A126272

/-- `A361264(A045966(n+1))` -/
def P11160834349431929061.Spec : Prop :=
  ∀ n, P11160834349431929061.a n = A126272 (n + 1)

end A126272

/-! ## A126272.P17729028705391557653

`A045967(A045967(n+1))`
-/

namespace A126272.P17729028705391557653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045967 (A045967 (n + 1)).toNat

end

end A126272.P17729028705391557653

namespace A126272

/-- `A045967(A045967(n+1))` -/
def P17729028705391557653.Spec : Prop :=
  ∀ n, P17729028705391557653.a n = A126272 (n + 1)

end A126272

/-! ## A126272.P8945653639963516271

`A064549(A045972(n+1))`
-/

namespace A126272.P8945653639963516271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064549 (A045972 (n + 1)).toNat

end

end A126272.P8945653639963516271

namespace A126272

/-- `A064549(A045972(n+1))` -/
def P8945653639963516271.Spec : Prop :=
  ∀ n, P8945653639963516271.a n = A126272 (n + 1)

end A126272

/-!
# A126273: a(0) = a(1) = a(2) = 1, a(n) = largest prime <= a(n-1) + a(n-2) + a(n-3).

The programs for A126273, the canonical program `A126273.P15937808875599412172` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A126273 has offset 0).

The definition of A126273 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A126273.P15937808875599412172

`A151799(1+a(n-1)+a(n-2)+a(n-3))` with `a(0)=1, a(1)=1, a(2)=1`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A126273

/-- `A151799(1+a(n-1)+a(n-2)+a(n-3))` -/
def P15937808875599412172.Spec : Prop :=
  ∀ n, P15937808875599412172.a n = A126273 n

theorem P15937808875599412172.correct : P15937808875599412172.Spec := by
  intro n
  simp only [A126273]

end A126273

/-! ## A126273.P10009303444356938989

`A103934(A381357(n+1))`
-/

namespace A126273.P10009303444356938989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103934 (A381357 (n + 1)).toNat

end

end A126273.P10009303444356938989

namespace A126273

/-- `A103934(A381357(n+1))` -/
def P10009303444356938989.Spec : Prop :=
  ∀ n, P10009303444356938989.a n = A126273 n

end A126273

/-! ## A126273.P14951477726274259246

`or(A001650(A120588(n)), A130722(n))`
-/

namespace A126273.P14951477726274259246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A001650 (A120588 n).toNat) (A130722 n)

end

end A126273.P14951477726274259246

namespace A126273

/-- `or(A001650(A120588(n)), A130722(n))` -/
def P14951477726274259246.Spec : Prop :=
  ∀ n, P14951477726274259246.a n = A126273 n

end A126273

/-! ## A126273.P13231866942750779016

`or(A001650(A120588(n)), A152770(n+1))`
-/

namespace A126273.P13231866942750779016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A001650 (A120588 n).toNat) (A152770 (n + 1))

end

end A126273.P13231866942750779016

namespace A126273

/-- `or(A001650(A120588(n)), A152770(n+1))` -/
def P13231866942750779016.Spec : Prop :=
  ∀ n, P13231866942750779016.a n = A126273 n

end A126273

/-! ## A126273.P13842316969468963016

`A056813(A133494(n))`
-/

namespace A126273.P13842316969468963016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056813 (A133494 n).toNat

end

end A126273.P13842316969468963016

namespace A126273

/-- `A056813(A133494(n))` -/
def P13842316969468963016.Spec : Prop :=
  ∀ n, P13842316969468963016.a n = A126273 n

end A126273

/-!
# A126274: Partial sum of A005915.

The programs for A126274, the canonical program `A126274.P10511103189977053010` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A126274 has offset 0).

The definition of A126274 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A126274.P10511103189977053010

`ogf((1+10x+7x^2)/(1-5x+10x^2-10x^3+5x^4-x^5))`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A126274

/-- `ogf((1+10x+7x^2)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P10511103189977053010.Spec : Prop :=
  ∀ n, P10511103189977053010.a n = A126274 n

theorem P10511103189977053010.correct : P10511103189977053010.Spec := by
  intro n
  simp only [A126274]

end A126274

/-! ## A126274.P4388960211416980071

`1/4*(n+1)²*(n+2)*(3*n+2)`
-/

namespace A126274.P4388960211416980071
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 4 * ((n + 1) ^ 2 : ℚ) * (n + 2 : ℚ) * (3 * n + 2 : ℚ)

end

end A126274.P4388960211416980071

namespace A126274

/-- `1/4*(n+1)²*(n+2)*(3*n+2)` -/
def P4388960211416980071.Spec : Prop :=
  ∀ n, P4388960211416980071.a n = (A126274 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P4388960211416980071.correct : P4388960211416980071.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A126274, Nat.add_sub_cancel, A126274.P4388960211416980071.a, A126274.P10511103189977053010.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A126274

/-! ## A126274.P6533120418997804512

`∑[lcm(n+1, Δ[n^3])]`
-/

namespace A126274.P6533120418997804512
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (n + 1 : ℤ) ((f2 (n + 1) : ℤ) - (f2 n : ℤ))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A126274.P6533120418997804512

namespace A126274

/-- `∑[lcm(n+1, Δ[n^3])]` -/
def P6533120418997804512.Spec : Prop :=
  ∀ n, (P6533120418997804512.a n : ℤ) = A126274 n

end A126274

/-! ## A126274.P15718510665198446049

`∑[∑[∑{#}[2, (3*n)^#]]]`
-/

namespace A126274.P15718510665198446049
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f3 n + 1), (3 * n) ^ k

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A126274.P15718510665198446049

namespace A126274

/-- `∑[∑[∑{#}[2, (3*n)^#]]]` -/
def P15718510665198446049.Spec : Prop :=
  ∀ n, (P15718510665198446049.a n : ℤ) = A126274 n

end A126274

/-! ## A126274.P184443242737040848

`record[(1-n)²²]-∑[n]²`
-/

namespace A126274.P184443242737040848
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((1 - (n : ℤ)) ^ 2) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - (((∑ j ∈ Finset.range (n + 1), f2 j) ^ 2 : ℕ) : ℤ)

end

end A126274.P184443242737040848

namespace A126274

/-- `record[(1-n)²²]-∑[n]²` -/
def P184443242737040848.Spec : Prop :=
  ∀ n, P184443242737040848.a n = A126274 n

end A126274

/-! ## A126274.P12059353365917749111

`∑[∑[∑[a(n-1)+18]]]` with `a(0)=1, a(1)=12`
-/

namespace A126274.P12059353365917749111
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.rec [1, 12] fun n f3 =>
  f3 (n - 1) + 18

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A126274.P12059353365917749111

namespace A126274

/-- `∑[∑[∑[a(n-1)+18]]]` -/
def P12059353365917749111.Spec : Prop :=
  ∀ n, (P12059353365917749111.a n : ℤ) = A126274 n

end A126274

/-! ## A126274.P4162085950710916487

`C(n+2, 2)*Δ[n*∑[n]]`
-/

namespace A126274.P4162085950710916487
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (n + 2) 2 : ℤ) * ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A126274.P4162085950710916487

namespace A126274

/-- `C(n+2, 2)*Δ[n*∑[n]]` -/
def P4162085950710916487.Spec : Prop :=
  ∀ n, P4162085950710916487.a n = A126274 n

/-- Found by the tactic `generating_function`. -/
theorem P4162085950710916487.correct : P4162085950710916487.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A126274, Nat.add_sub_cancel, A126274.P4162085950710916487.f2, A126274.P4162085950710916487.f1, A126274.P4162085950710916487.a, A126274.P10511103189977053010.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A126274

/-! ## A126274.P5012509839175151127

`and(∑[(n+1)*Δ[n^3]], -1)`
-/

namespace A126274.P5012509839175151127
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * ((f2 (n + 1) : ℤ) - (f2 n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (∑ j ∈ Finset.range (n + 1), f1 j) (-1)

end

end A126274.P5012509839175151127

namespace A126274

/-- `and(∑[(n+1)*Δ[n^3]], -1)` -/
def P5012509839175151127.Spec : Prop :=
  ∀ n, P5012509839175151127.a n = A126274 n

end A126274

/-! ## A126274.P16396145374325419410

`∑[∑[∑[ogf((1+10x+7x^2)/(1-2x+x^2))]]]`
-/

namespace A126274.P16396145374325419410
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 10, 7] [1, -2, 1] n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A126274.P16396145374325419410

namespace A126274

/-- `∑[∑[∑[ogf((1+10x+7x^2)/(1-2x+x^2))]]]` -/
def P16396145374325419410.Spec : Prop :=
  ∀ n, P16396145374325419410.a n = A126274 n

end A126274

/-! ## A126274.P9994829061561912797

`(n+1)²²-C(n+1, 2)²`
-/

namespace A126274.P9994829061561912797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((n + 1) ^ 2) ^ 2 : ℤ) - (Nat.choose (n + 1) 2 ^ 2 : ℤ)

end

end A126274.P9994829061561912797

namespace A126274

/-- `(n+1)²²-C(n+1, 2)²` -/
def P9994829061561912797.Spec : Prop :=
  ∀ n, P9994829061561912797.a n = A126274 n

/-- Found by the tactic `generating_function`. -/
theorem P9994829061561912797.correct : P9994829061561912797.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A126274, Nat.add_sub_cancel, A126274.P9994829061561912797.a, A126274.P10511103189977053010.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A126274

/-! ## A126274.P11223892280139323945

`C((n+1)², 2)+∑[n+1]²`
-/

namespace A126274.P11223892280139323945
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ((n + 1) ^ 2) 2 + (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A126274.P11223892280139323945

namespace A126274

/-- `C((n+1)², 2)+∑[n+1]²` -/
def P11223892280139323945.Spec : Prop :=
  ∀ n, (P11223892280139323945.a n : ℤ) = A126274 n

/-- Found by the tactic `generating_function`. -/
theorem P11223892280139323945.correct : P11223892280139323945.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A126274, Nat.add_sub_cancel, A126274.P11223892280139323945.f1, A126274.P11223892280139323945.a, A126274.P10511103189977053010.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A126274

/-! ## A126274.P9847336978118405797

`∑[n+1]*∑[lcm(2, 2*n)+n+1]`
-/

namespace A126274.P9847336978118405797
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 (2 * n) + (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * (∑ j ∈ Finset.range (n + 1), f2 j)

end

end A126274.P9847336978118405797

namespace A126274

/-- `∑[n+1]*∑[lcm(2, 2*n)+n+1]` -/
def P9847336978118405797.Spec : Prop :=
  ∀ n, (P9847336978118405797.a n : ℤ) = A126274 n

end A126274

/-! ## A126274.P12693003457764366305

`(∑[2*n]+C(n+2, 2))*∑[n+1]`
-/

namespace A126274.P12693003457764366305
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j + Nat.choose (n + 2) 2) * (∑ j ∈ Finset.range (n + 1), f2 j)

end

end A126274.P12693003457764366305

namespace A126274

/-- `(∑[2*n]+C(n+2, 2))*∑[n+1]` -/
def P12693003457764366305.Spec : Prop :=
  ∀ n, (P12693003457764366305.a n : ℤ) = A126274 n

/-- Found by the tactic `generating_function`. -/
theorem P12693003457764366305.correct : P12693003457764366305.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A126274, Nat.add_sub_cancel, A126274.P12693003457764366305.f1, A126274.P12693003457764366305.f2, A126274.P12693003457764366305.a, A126274.P10511103189977053010.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A126274

/-! ## A126274.P15662694971049811463

`∑[n+1]*∑[gcd(n, 2*n)+2*n+1]`
-/

namespace A126274.P15662694971049811463
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd n (2 * n) + (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * (∑ j ∈ Finset.range (n + 1), f2 j)

end

end A126274.P15662694971049811463

namespace A126274

/-- `∑[n+1]*∑[gcd(n, 2*n)+2*n+1]` -/
def P15662694971049811463.Spec : Prop :=
  ∀ n, (P15662694971049811463.a n : ℤ) = A126274 n

end A126274

/-! ## A126274.P10999553050349845474

`∑[A005915(n)]`
-/

namespace A126274.P10999553050349845474
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005915 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A126274.P10999553050349845474

namespace A126274

/-- `∑[A005915(n)]` -/
def P10999553050349845474.Spec : Prop :=
  ∀ n, P10999553050349845474.a n = A126274 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10999553050349845474.correct : P10999553050349845474.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A126274] [A126274.P10999553050349845474.f1, A126274.P10999553050349845474.a, A126274.P10511103189977053010.a] [A005915, A005915.P10778017196570457320.a]

end A126274

/-! ## A126274.P7899128877858272752

`∑[∑[A082040(n)]]`
-/

namespace A126274.P7899128877858272752
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082040 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A126274.P7899128877858272752

namespace A126274

/-- `∑[∑[A082040(n)]]` -/
def P7899128877858272752.Spec : Prop :=
  ∀ n, P7899128877858272752.a n = A126274 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P7899128877858272752.correct : P7899128877858272752.Spec := by
  sequence_tactic Tactics.window7_closers_references [A126274] [A126274.P7899128877858272752.f2, A126274.P7899128877858272752.f1, A126274.P7899128877858272752.a, A126274.P10511103189977053010.a] [A082040, A082040.P13987900187150890134.a]

end A126274

/-! ## A126274.P4877312598244345924

`∑[∑[∑[A019557(n)]]]`
-/

namespace A126274.P4877312598244345924
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019557 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A126274.P4877312598244345924

namespace A126274

/-- `∑[∑[∑[A019557(n)]]]` -/
def P4877312598244345924.Spec : Prop :=
  ∀ n, P4877312598244345924.a n = A126274 n

end A126274

/-! ## A126274.P1373420405143559734

`∑[∑[A045945(n)+1]]`
-/

namespace A126274.P1373420405143559734
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045945 n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A126274.P1373420405143559734

namespace A126274

/-- `∑[∑[A045945(n)+1]]` -/
def P1373420405143559734.Spec : Prop :=
  ∀ n, P1373420405143559734.a n = A126274 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P1373420405143559734.correct : P1373420405143559734.Spec := by
  sequence_tactic Tactics.window7_closers_references [A126274] [A126274.P1373420405143559734.f2, A126274.P1373420405143559734.f1, A126274.P1373420405143559734.a, A126274.P10511103189977053010.a] [A045945, A045945.P14001929662270589613.a]

end A126274

/-! ## A126274.P14992031621962063796

`∑[A213829(n+1)/2]`
-/

namespace A126274.P14992031621962063796
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A213829 (n + 1) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A126274.P14992031621962063796

namespace A126274

/-- `∑[A213829(n+1)/2]` -/
def P14992031621962063796.Spec : Prop :=
  ∀ n, P14992031621962063796.a n = (A126274 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P14992031621962063796.correct : P14992031621962063796.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A126274, Nat.add_sub_cancel, A126274.P14992031621962063796.f1, A126274.P14992031621962063796.a, A126274.P10511103189977053010.a, A213829, A213829.P6978316186331925681.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 10, 7] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A126274

/-! ## A126274.P1102696283131923904

`∑[A059986(n)+1+n]`
-/

namespace A126274.P1102696283131923904
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059986 n + 1 + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A126274.P1102696283131923904

namespace A126274

/-- `∑[A059986(n)+1+n]` -/
def P1102696283131923904.Spec : Prop :=
  ∀ n, P1102696283131923904.a n = A126274 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P1102696283131923904.correct : P1102696283131923904.Spec := by
  sequence_tactic Tactics.window7_closers_references [A126274] [A126274.P1102696283131923904.f1, A126274.P1102696283131923904.a, A126274.P10511103189977053010.a] [A059986, A059986.P854937850389378493.a]

end A126274

/-!
# A126275: Moment of inertia of all magic squares of order n.

The programs for A126275, the canonical program `A126275.P13777900673949013201` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A126275 has offset 2).

The definition of A126275 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A126275.P14366214332695404956

`(n+2)²*((n+2)^4-1)/12`
-/

namespace A126275.P14366214332695404956
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((n + 2) ^ 2 : ℤ) * (((n + 2) ^ 4 : ℤ) - 1) : ℚ) / 12

end

end A126275.P14366214332695404956

namespace A126275

/-- `(n+2)²*((n+2)^4-1)/12` -/
def P14366214332695404956.Spec : Prop :=
  ∀ n, P14366214332695404956.a n = (A126275 (n + 2) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P14366214332695404956.correct : P14366214332695404956.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A126275, Nat.add_sub_cancel, A126275.P14366214332695404956.a, A126275.P13777900673949013201.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 7) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A126275

/-! ## A126275.P13777900673949013201

`ogf((5+25x+25x^2+5x^3)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A126275

/-- `ogf((5+25x+25x^2+5x^3)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P13777900673949013201.Spec : Prop :=
  ∀ n, P13777900673949013201.a n = A126275 (n + 2)

theorem P13777900673949013201.correct : P13777900673949013201.Spec := by
  intro n
  simp only [A126275, Nat.add_sub_cancel]

end A126275

/-! ## A126275.P2129304893144499413

`C(1+(n+2)², 3)/2`
-/

namespace A126275.P2129304893144499413
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (1 + (n + 2) ^ 2) 3 : ℚ) / 2

end

end A126275.P2129304893144499413

namespace A126275

/-- `C(1+(n+2)², 3)/2` -/
def P2129304893144499413.Spec : Prop :=
  ∀ n, P2129304893144499413.a n = (A126275 (n + 2) : ℚ)

end A126275

/-! ## A126275.P734893046890331130

`∑[∑[5*C((n+1)²+1, 2)]]`
-/

namespace A126275.P734893046890331130
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 * Nat.choose ((n + 1) ^ 2 + 1) 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A126275.P734893046890331130

namespace A126275

/-- `∑[∑[5*C((n+1)²+1, 2)]]` -/
def P734893046890331130.Spec : Prop :=
  ∀ n, (P734893046890331130.a n : ℤ) = A126275 (n + 2)

end A126275

/-! ## A126275.P6998108098255379489

`5*A213547(n+1)`
-/

namespace A126275.P6998108098255379489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A213547 (n + 1)

end

end A126275.P6998108098255379489

namespace A126275

/-- `5*A213547(n+1)` -/
def P6998108098255379489.Spec : Prop :=
  ∀ n, P6998108098255379489.a n = A126275 (n + 2)

/-- Found by the tactic `common_recurrence`. -/
theorem P6998108098255379489.correct : P6998108098255379489.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A126275, Nat.add_sub_cancel, A126275.P6998108098255379489.a, A126275.P13777900673949013201.a, A213547, A213547.P4636980467794093974.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [5, 25, 25, 5] [1, -7, 21, -35, 35, -21, 7, -1] [1] [1, -7, 21, -35, 35, -21, 7, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, 5, 5, 1] [1, -7, 21, -35, 35, -21, 7, -1] [1] [1, -7, 21, -35, 35, -21, 7, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A126275

/-! ## A126275.P8308490384788006193

`∑[A249845(n+1)/2]`
-/

namespace A126275.P8308490384788006193
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A249845 (n + 1) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A126275.P8308490384788006193

namespace A126275

/-- `∑[A249845(n+1)/2]` -/
def P8308490384788006193.Spec : Prop :=
  ∀ n, P8308490384788006193.a n = (A126275 (n + 2) : ℚ)

end A126275

/-! ## A126275.P672428542296928269

`∑[∑[∑[5*A005898(n)]]]`
-/

namespace A126275.P672428542296928269
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A005898 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A126275.P672428542296928269

namespace A126275

/-- `∑[∑[∑[5*A005898(n)]]]` -/
def P672428542296928269.Spec : Prop :=
  ∀ n, P672428542296928269.a n = A126275 (n + 2)

end A126275

/-! ## A126275.P1358592323248953720

`∑[5*A079547(n+2)]`
-/

namespace A126275.P1358592323248953720
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A079547 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A126275.P1358592323248953720

namespace A126275

/-- `∑[5*A079547(n+2)]` -/
def P1358592323248953720.Spec : Prop :=
  ∀ n, P1358592323248953720.a n = A126275 (n + 2)

end A126275

/-! ## A126275.P17123497081182175054

`A109764(n+2)-A288959(n+2)/2`
-/

namespace A126275.P17123497081182175054
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A109764 (n + 2) : ℚ) - (A288959 (n + 2) : ℚ) / 2

end

end A126275.P17123497081182175054

namespace A126275

/-- `A109764(n+2)-A288959(n+2)/2` -/
def P17123497081182175054.Spec : Prop :=
  ∀ n, P17123497081182175054.a n = (A126275 (n + 2) : ℚ)

end A126275

/-! ## A126275.P14500512597315356301

`A288959(n+2)/2-A178208(n+2)`
-/

namespace A126275.P14500512597315356301
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A288959 (n + 2) : ℚ) / 2 - (A178208 (n + 2) : ℚ)

end

end A126275.P14500512597315356301

namespace A126275

/-- `A288959(n+2)/2-A178208(n+2)` -/
def P14500512597315356301.Spec : Prop :=
  ∀ n, P14500512597315356301.a n = (A126275 (n + 2) : ℚ)

end A126275

/-! ## A126275.P16047156745826416163

`(A167875(n+1)+A000292(n+1))*A000292(n+1)`
-/

namespace A126275.P16047156745826416163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A167875 (n + 1) + A000292 (n + 1)) * A000292 (n + 1)

end

end A126275.P16047156745826416163

namespace A126275

/-- `(A167875(n+1)+A000292(n+1))*A000292(n+1)` -/
def P16047156745826416163.Spec : Prop :=
  ∀ n, P16047156745826416163.a n = A126275 (n + 2)

end A126275

/-! ## A126275.P1683058557856694161

`A000292(n+1)*A006003(n+2)`
-/

namespace A126275.P1683058557856694161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000292 (n + 1) * A006003 (n + 2)

end

end A126275.P1683058557856694161

namespace A126275

/-- `A000292(n+1)*A006003(n+2)` -/
def P1683058557856694161.Spec : Prop :=
  ∀ n, P1683058557856694161.a n = A126275 (n + 2)

end A126275

/-! ## A126275.P12906058241620772949

`A002415(n+2)*A002522(n+2)`
-/

namespace A126275.P12906058241620772949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002415 (n + 2) * A002522 (n + 2)

end

end A126275.P12906058241620772949

namespace A126275

/-- `A002415(n+2)*A002522(n+2)` -/
def P12906058241620772949.Spec : Prop :=
  ∀ n, P12906058241620772949.a n = A126275 (n + 2)

end A126275

/-! ## A126275.P16662875338816458688

`∑[∑[5*A000217((n+1)²)]]`
-/

namespace A126275.P16662875338816458688
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A000217 ((n + 1) ^ 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A126275.P16662875338816458688

namespace A126275

/-- `∑[∑[5*A000217((n+1)²)]]` -/
def P16662875338816458688.Spec : Prop :=
  ∀ n, P16662875338816458688.a n = A126275 (n + 2)

end A126275

/-!
# A126276: Moment of inertia of all magic cubes of order n.

The programs for A126276, the canonical program `A126276.P17237282499699653124` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A126276 has offset 2).

The definition of A126276 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A126276.P17237282499699653124

`(n+2)^3*((n+2)^3+1)*((n+2)²-1)/12`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A126276

/-- `(n+2)^3*((n+2)^3+1)*((n+2)²-1)/12` -/
def P17237282499699653124.Spec : Prop :=
  ∀ n, P17237282499699653124.a n = (A126276 (n + 2) : ℚ)

end A126276

/-! ## A126276.P2995708737197852384

`A008911(n+2)*A027441(n+2)`
-/

namespace A126276.P2995708737197852384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008911 (n + 2) * A027441 (n + 2)

end

end A126276.P2995708737197852384

namespace A126276

/-- `A008911(n+2)*A027441(n+2)` -/
def P2995708737197852384.Spec : Prop :=
  ∀ n, P2995708737197852384.a n = A126276 (n + 2)

end A126276

/-! ## A126276.P15634435162829093717

`A331528(n+1)/A006002(n+1)*A099903(n+2)`
-/

namespace A126276.P15634435162829093717
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A331528 (n + 1) : ℚ) / (A006002 (n + 1) : ℚ) * (A099903 (n + 2) : ℚ)

end

end A126276.P15634435162829093717

namespace A126276

/-- `A331528(n+1)/A006002(n+1)*A099903(n+2)` -/
def P15634435162829093717.Spec : Prop :=
  ∀ n, P15634435162829093717.a n = (A126276 (n + 2) : ℚ)

end A126276

/-! ## A126276.P17814632911454525823

`A000292(n+1)*A101378(n+2)`
-/

namespace A126276.P17814632911454525823
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000292 (n + 1) * A101378 (n + 2)

end

end A126276.P17814632911454525823

namespace A126276

/-- `A000292(n+1)*A101378(n+2)` -/
def P17814632911454525823.Spec : Prop :=
  ∀ n, P17814632911454525823.a n = A126276 (n + 2)

end A126276

/-! ## A126276.P18068211717314415769

`A006325(n+2)*A163102(n+2)`
-/

namespace A126276.P18068211717314415769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006325 (n + 2) * A163102 (n + 2)

end

end A126276.P18068211717314415769

namespace A126276

/-- `A006325(n+2)*A163102(n+2)` -/
def P18068211717314415769.Spec : Prop :=
  ∀ n, P18068211717314415769.a n = A126276 (n + 2)

end A126276

/-! ## A126276.P14560020444783864306

`∑[A005900(n+1)]*A163102(n+2)`
-/

namespace A126276.P14560020444783864306
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005900 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A163102 (n + 2)

end

end A126276.P14560020444783864306

namespace A126276

/-- `∑[A005900(n+1)]*A163102(n+2)` -/
def P14560020444783864306.Spec : Prop :=
  ∀ n, P14560020444783864306.a n = A126276 (n + 2)

end A126276

/-! ## A126276.P8358275936024614288

`∑[A000330(n+1)]*A091940(n+3)`
-/

namespace A126276.P8358275936024614288
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000330 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A091940 (n + 3)

end

end A126276.P8358275936024614288

namespace A126276

/-- `∑[A000330(n+1)]*A091940(n+3)` -/
def P8358275936024614288.Spec : Prop :=
  ∀ n, P8358275936024614288.a n = A126276 (n + 2)

end A126276

/-!
# A126277: Triangle generated from Eulerian numbers.

The programs for A126277, there is no canonical definition to state claims against.
-/

/-! ## A126277.P3277472051709908193

`or(A074909(n), A318052(A293669(n)))`
-/

namespace A126277.P3277472051709908193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A074909 n) (A318052 (A293669 n).toNat)

end

end A126277.P3277472051709908193

/-! ## A126277.P7601212349813435141

`A055129(n+1)-A356735(A356710(2*n+3))`
-/

namespace A126277.P7601212349813435141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055129 (n + 1) - A356735 (A356710 (2 * n + 3)).toNat

end

end A126277.P7601212349813435141

/-! ## A126277.P8589568167453827458

`A317296(A057145(n+2)%A123105(n))`
-/

namespace A126277.P8589568167453827458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317296 (Int.tmod (A057145 (n + 2)) (A123105 (n + 31))).toNat

end

end A126277.P8589568167453827458

/-! ## A126277.P15839349101145110865

`A055129(n+1)-A335453(A335500(2*n+1))`
-/

namespace A126277.P15839349101145110865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055129 (n + 1) - A335453 (A335500 (2 * n + 1)).toNat

end

end A126277.P15839349101145110865

/-! ## A126277.P6760613938399994900

`A373503(A157011(n+1))`
-/

namespace A126277.P6760613938399994900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373503 (A157011 (n + 1)).toNat

end

end A126277.P6760613938399994900

/-!
# A126278: a(n) = number of decimal digits of Pi, starting after the decimal point, that give an average value exactly equal to a whole number.

The programs for A126278, there is no canonical definition to state claims against.
-/

/-! ## A126278.P17468553014443690920

`record[gcd(n+1, A039918(n+1))]`
-/

namespace A126278.P17468553014443690920
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (A039918 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A126278.P17468553014443690920

/-! ## A126278.P9273600244646320346

`A258085(A280578(n+2))+n`
-/

namespace A126278.P9273600244646320346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258085 (A280578 (n + 2)).toNat + (n : ℤ)

end

end A126278.P9273600244646320346

/-! ## A126278.P6167220078504120820

`A001190(A316313(n+2))+2*n`
-/

namespace A126278.P6167220078504120820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001190 (A316313 (n + 2)).toNat + (2 * n : ℤ)

end

end A126278.P6167220078504120820

/-! ## A126278.P9002826931048802556

`∑[A209631(∑[A234022(n+1)])]+n`
-/

namespace A126278.P9002826931048802556
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234022 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209631 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A126278.P9002826931048802556

/-! ## A126278.P18166443288545256650

`A000009(A359900(2*n+1))+2*n`
-/

namespace A126278.P18166443288545256650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000009 (A359900 (2 * n + 1)).toNat + (2 * n : ℤ)

end

end A126278.P18166443288545256650

/-!
# A126279: Triangle read by rows: T(k,n) is number of numbers <= 2^n that are products of k primes.

The programs for A126279, there is no canonical definition to state claims against.
-/

/-! ## A126279.P2697587665121321466

`A092479(comp[∑[n]])`
-/

namespace A126279.P2697587665121321466
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092479 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A126279.P2697587665121321466

/-! ## A126279.P1809195825237361699

`A114791(A038722(n+1))`
-/

namespace A126279.P1809195825237361699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114791 (A038722 (n + 1)).toNat

end

end A126279.P1809195825237361699

/-! ## A126279.P6752629890868895757

`A114791(A278818(n))`
-/

namespace A126279.P6752629890868895757
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114791 (A278818 n).toNat

end

end A126279.P6752629890868895757

/-!
# A126281: a(n) is the least m to satisfy the requirements of A052130.

The programs for A126281, there is no canonical definition to state claims against.
-/

/-! ## A126281.P17831053938437086536

`floor(∑[exp(tanh(n)²)])`
-/

namespace A126281.P17831053938437086536
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.exp (Real.tanh (n : ℝ) ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ j ∈ Finset.range (n + 1), f1 j⌋

end

end A126281.P17831053938437086536

/-! ## A126281.P10472733083956065329

`abs(floor((19*n-1)/7))`
-/

namespace A126281.P10472733083956065329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |⌊((19 * n : ℤ) - 1 : ℚ) / 7⌋|

end

end A126281.P10472733083956065329

/-! ## A126281.P4551771421301175364

`comp[floor(n*log2(3))-C(n, n²)]`
-/

namespace A126281.P4551771421301175364
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) * Real.logb 2 (3 : ℝ)⌋ - (Nat.choose n (n ^ 2) : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A126281.P4551771421301175364

/-! ## A126281.P15988636169261143399

`comp[ceil(n*log2(3))]-ceil(sin(n)²)`
-/

namespace A126281.P15988636169261143399
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℝ) * Real.logb 2 (3 : ℝ)⌉

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℤ) - ⌈Real.sin (n : ℝ) ^ 2⌉

end

end A126281.P15988636169261143399

/-! ## A126281.P6762075320423691950

`floor(n/log(atan(8)))+C(2, n+2)`
-/

namespace A126281.P6762075320423691950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) / Real.log (Real.arctan (8 : ℝ))⌋ + (Nat.choose 2 (n + 2) : ℤ)

end

end A126281.P6762075320423691950

/-!
# A126282: Median of the largest prime dividing the first 10^n numbers greater than 1.

The programs for A126282, there is no canonical definition to state claims against.
-/

/-! ## A126282.P7999714063872075358

`A005180(A328843(n)+A056236(n))`
-/

namespace A126282.P7999714063872075358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005180 (A328843 n + A056236 n).toNat

end

end A126282.P7999714063872075358

/-!
# A126283: Largest number k for which the n-th prime is the median of the largest prime dividing the first k integers.

The programs for A126283, there is no canonical definition to state claims against.
-/

/-! ## A126283.P5041170174490849147

`A124741(A290154(n+1))-1`
-/

namespace A126283.P5041170174490849147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124741 (A290154 (n + 1)).toNat - 1

end

end A126283.P5041170174490849147

/-! ## A126283.P7632112861645958106

`A233583(A290154(n+1)-1)`
-/

namespace A126283.P7632112861645958106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233583 (A290154 (n + 1) - 1).toNat

end

end A126283.P7632112861645958106

/-! ## A126283.P3692813305266628172

`A290154(n+1)-A000005(A290175(n))`
-/

namespace A126283.P3692813305266628172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290154 (n + 1) - A000005 (A290175 n).toNat

end

end A126283.P3692813305266628172

/-! ## A126283.P10771973461740373301

`A290154(n+1)-A000034(A091365(n+1))`
-/

namespace A126283.P10771973461740373301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290154 (n + 1) - A000034 (A091365 (n + 1)).toNat

end

end A126283.P10771973461740373301

/-! ## A126283.P3718155588035322395

`A290154(n+1)-A326641(A095283(n+1))`
-/

namespace A126283.P3718155588035322395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290154 (n + 1) - A326641 (A095283 (n + 1)).toNat

end

end A126283.P3718155588035322395

/-!
# A126284: a(n) = 5*2^n - 4*n - 5.

The programs for A126284, the canonical program `A126284.P7116744339461656326` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A126284 has offset 1).

The definition of A126284 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `5*2^(n+1)-4*(n+1)-5` (program `A126284.P7116744339461656326`, by `A126284.P7116744339461656326.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A126284.P12870469854586785181

`ogf((1+3x)/(1-4x+5x^2-2x^3))`
-/

namespace A126284.P12870469854586785181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3] [1, -4, 5, -2] n

end

end A126284.P12870469854586785181

namespace A126284

/-- `ogf((1+3x)/(1-4x+5x^2-2x^3))` -/
def P12870469854586785181.Spec : Prop :=
  ∀ n, P12870469854586785181.a n = A126284 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P12870469854586785181.correct : P12870469854586785181.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A126284, Nat.add_sub_cancel, A126284.P12870469854586785181.a, A126284.P7116744339461656326.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A126284

/-! ## A126284.P7116744339461656326

`5*2^(n+1)-4*(n+1)-5`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A126284

/-- `5*2^(n+1)-4*(n+1)-5` -/
def P7116744339461656326.Spec : Prop :=
  ∀ n, P7116744339461656326.a n = A126284 (n + 1)

theorem P7116744339461656326.correct : P7116744339461656326.Spec := by
  intro n
  simp only [A126284, Nat.add_sub_cancel]

end A126284

/-! ## A126284.P14504340895001338762

`4*a(n-1)-5*a(n-2)+2*a(n-3)` with `a(0)=1, a(1)=7, a(2)=23`
-/

namespace A126284.P14504340895001338762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 7, 23] fun n a =>
  4 * a (n - 1) - 5 * a (n - 2) + 2 * a (n - 3)

end

end A126284.P14504340895001338762

namespace A126284

/-- `4*a(n-1)-5*a(n-2)+2*a(n-3)` -/
def P14504340895001338762.Spec : Prop :=
  ∀ n, P14504340895001338762.a n = A126284 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P14504340895001338762.correct : P14504340895001338762.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A126284, Nat.add_sub_cancel, A126284.P14504340895001338762.a, A126284.P7116744339461656326.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A126284, Nat.add_sub_cancel, A126284.P14504340895001338762.a, A126284.P7116744339461656326.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A126284

/-! ## A126284.P9182484557050755230

`∑[lcm(5, 2^n)-4]`
-/

namespace A126284.P9182484557050755230
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lcm 5 (2 ^ n) : ℤ) - 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A126284.P9182484557050755230

namespace A126284

/-- `∑[lcm(5, 2^n)-4]` -/
def P9182484557050755230.Spec : Prop :=
  ∀ n, P9182484557050755230.a n = A126284 (n + 1)

end A126284

/-! ## A126284.P640446982944246789

`∑[ogf((1+3x)/(1-3x+2x^2))]`
-/

namespace A126284.P640446982944246789
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3] [1, -3, 2] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A126284.P640446982944246789

namespace A126284

/-- `∑[ogf((1+3x)/(1-3x+2x^2))]` -/
def P640446982944246789.Spec : Prop :=
  ∀ n, P640446982944246789.a n = A126284 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P640446982944246789.correct : P640446982944246789.Spec := by
  sequence_tactic Tactics.keepers_merged [A126284] [A126284.P640446982944246789.f1, A126284.P640446982944246789.a, A126284.P7116744339461656326.a] []

end A126284

/-! ## A126284.P9536253844590283118

`∑[2*(2+a(n-1))]` with `a(0)=1`
-/

namespace A126284.P9536253844590283118
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  2 * (2 + f1 (n - 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A126284.P9536253844590283118

namespace A126284

/-- `∑[2*(2+a(n-1))]` -/
def P9536253844590283118.Spec : Prop :=
  ∀ n, (P9536253844590283118.a n : ℤ) = A126284 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P9536253844590283118.correct : P9536253844590283118.Spec := by
  sequence_tactic Tactics.keepers_merged [A126284] [A126284.P9536253844590283118.f1, A126284.P9536253844590283118.a, A126284.P7116744339461656326.a] []

end A126284

/-! ## A126284.P13259079894511820965

`∑[∑[2*a(n-1)]]` with `a(0)=1, a(1)=5`
-/

namespace A126284.P13259079894511820965
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 5] fun n f2 =>
  2 * f2 (n - 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A126284.P13259079894511820965

namespace A126284

/-- `∑[∑[2*a(n-1)]]` -/
def P13259079894511820965.Spec : Prop :=
  ∀ n, (P13259079894511820965.a n : ℤ) = A126284 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P13259079894511820965.correct : P13259079894511820965.Spec := by
  sequence_tactic Tactics.keepers_merged [A126284] [A126284.P13259079894511820965.f2, A126284.P13259079894511820965.f1, A126284.P13259079894511820965.a, A126284.P7116744339461656326.a] []

end A126284

/-! ## A126284.P1873023819378263008

`2*(a(n-1)+2*n)+1` with `a(0)=1`
-/

namespace A126284.P1873023819378263008
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  2 * (a (n - 1) + 2 * n) + 1

end

end A126284.P1873023819378263008

namespace A126284

/-- `2*(a(n-1)+2*n)+1` -/
def P1873023819378263008.Spec : Prop :=
  ∀ n, (P1873023819378263008.a n : ℤ) = A126284 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P1873023819378263008.correct : P1873023819378263008.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A126284, Nat.add_sub_cancel, A126284.P1873023819378263008.a, A126284.P7116744339461656326.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A126284, Nat.add_sub_cancel, A126284.P1873023819378263008.a, A126284.P7116744339461656326.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A126284

/-! ## A126284.P3462710700114660364

`∑[a(n-1)+a(n-1)+4]` with `a(0)=1`
-/

namespace A126284.P3462710700114660364
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  f1 (n - 1) + (f1 (n - 1) + 4)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A126284.P3462710700114660364

namespace A126284

/-- `∑[a(n-1)+a(n-1)+4]` -/
def P3462710700114660364.Spec : Prop :=
  ∀ n, (P3462710700114660364.a n : ℤ) = A126284 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P3462710700114660364.correct : P3462710700114660364.Spec := by
  sequence_tactic Tactics.offset_window_closers [A126284] [A126284.P3462710700114660364.f1, A126284.P3462710700114660364.a, A126284.P7116744339461656326.a] []

end A126284

/-! ## A126284.P6911670640902507864

`∑[A048487(n)]`
-/

namespace A126284.P6911670640902507864
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048487 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A126284.P6911670640902507864

namespace A126284

/-- `∑[A048487(n)]` -/
def P6911670640902507864.Spec : Prop :=
  ∀ n, P6911670640902507864.a n = A126284 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6911670640902507864.correct : P6911670640902507864.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A126284] [A126284.P6911670640902507864.f1, A126284.P6911670640902507864.a, A126284.P7116744339461656326.a] [A048487, A048487.P12792762817219359153.a]

end A126284

/-! ## A126284.P15153500661095555396

`A053599(Δ[n²])`
-/

namespace A126284.P15153500661095555396
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053599 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A126284.P15153500661095555396

namespace A126284

/-- `A053599(Δ[n²])` -/
def P15153500661095555396.Spec : Prop :=
  ∀ n, P15153500661095555396.a n = A126284 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15153500661095555396.correct : P15153500661095555396.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A126284] [A126284.P15153500661095555396.f1, A126284.P15153500661095555396.a, A126284.P7116744339461656326.a] [A053599, A053599.P15114984561556275128.a]

end A126284

/-! ## A126284.P12022503658820955715

`∑[∑[A146523(n)]]`
-/

namespace A126284.P12022503658820955715
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146523 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A126284.P12022503658820955715

namespace A126284

/-- `∑[∑[A146523(n)]]` -/
def P12022503658820955715.Spec : Prop :=
  ∀ n, P12022503658820955715.a n = A126284 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12022503658820955715.correct : P12022503658820955715.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A126284] [A126284.P12022503658820955715.f2, A126284.P12022503658820955715.f1, A126284.P12022503658820955715.a, A126284.P7116744339461656326.a] [A146523, A146523.P4113601937970053729.a]

end A126284

/-! ## A126284.P13006727147498120079

`∑[A051633(n)-2]`
-/

namespace A126284.P13006727147498120079
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051633 n - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A126284.P13006727147498120079

namespace A126284

/-- `∑[A051633(n)-2]` -/
def P13006727147498120079.Spec : Prop :=
  ∀ n, P13006727147498120079.a n = A126284 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13006727147498120079.correct : P13006727147498120079.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A126284] [A126284.P13006727147498120079.f1, A126284.P13006727147498120079.a, A126284.P7116744339461656326.a] [A051633, A051633.P11921586248056556725.a]

end A126284

/-! ## A126284.P14046520444619108890

`∑[A123208(2*n)]`
-/

namespace A126284.P14046520444619108890
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123208 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A126284.P14046520444619108890

namespace A126284

/-- `∑[A123208(2*n)]` -/
def P14046520444619108890.Spec : Prop :=
  ∀ n, P14046520444619108890.a n = A126284 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14046520444619108890.correct : P14046520444619108890.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A126284] [A126284.P14046520444619108890.f1, A126284.P14046520444619108890.a, A126284.P7116744339461656326.a] [A123208, A123208.P7410047828164580163.a]

end A126284

/-! ## A126284.P17126656468619647942

`∑[A153894(n)-3]`
-/

namespace A126284.P17126656468619647942
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153894 n - 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A126284.P17126656468619647942

namespace A126284

/-- `∑[A153894(n)-3]` -/
def P17126656468619647942.Spec : Prop :=
  ∀ n, P17126656468619647942.a n = A126284 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17126656468619647942.correct : P17126656468619647942.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A126284] [A126284.P17126656468619647942.f1, A126284.P17126656468619647942.a, A126284.P7116744339461656326.a] [A153894, A153894.P17894482557759526959.a]

end A126284

/-! ## A126284.P14919398379229931120

`∑[A020714(n)-4]`
-/

namespace A126284.P14919398379229931120
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020714 n - 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A126284.P14919398379229931120

namespace A126284

/-- `∑[A020714(n)-4]` -/
def P14919398379229931120.Spec : Prop :=
  ∀ n, P14919398379229931120.a n = A126284 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14919398379229931120.correct : P14919398379229931120.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A126284] [A126284.P14919398379229931120.f1, A126284.P14919398379229931120.a, A126284.P7116744339461656326.a] [A020714, A020714.P4672987561035728998.a]

end A126284

/-! ## A126284.P7210975674220966088

`∑[A268896(3*n)]`
-/

namespace A126284.P7210975674220966088
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268896 (3 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A126284.P7210975674220966088

namespace A126284

/-- `∑[A268896(3*n)]` -/
def P7210975674220966088.Spec : Prop :=
  ∀ n, P7210975674220966088.a n = A126284 (n + 1)

end A126284

/-! ## A126284.P10868436499513591020

`∑[A083575(n)-5]`
-/

namespace A126284.P10868436499513591020
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083575 n - 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A126284.P10868436499513591020

namespace A126284

/-- `∑[A083575(n)-5]` -/
def P10868436499513591020.Spec : Prop :=
  ∀ n, P10868436499513591020.a n = A126284 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10868436499513591020.correct : P10868436499513591020.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A126284] [A126284.P10868436499513591020.f1, A126284.P10868436499513591020.a, A126284.P7116744339461656326.a] [A083575, A083575.P14884547013397812456.a]

end A126284

/-! ## A126284.P2179570608519267611

`∑[A094002(n)+n]`
-/

namespace A126284.P2179570608519267611
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094002 n + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A126284.P2179570608519267611

namespace A126284

/-- `∑[A094002(n)+n]` -/
def P2179570608519267611.Spec : Prop :=
  ∀ n, P2179570608519267611.a n = A126284 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2179570608519267611.correct : P2179570608519267611.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A126284] [A126284.P2179570608519267611.f1, A126284.P2179570608519267611.a, A126284.P7116744339461656326.a] [A094002, A094002.P6722636410506022236.a]

end A126284

/-! ## A126284.P6443143768119184035

`∑[A154117(n+1)-1]`
-/

namespace A126284.P6443143768119184035
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154117 (n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A126284.P6443143768119184035

namespace A126284

/-- `∑[A154117(n+1)-1]` -/
def P6443143768119184035.Spec : Prop :=
  ∀ n, P6443143768119184035.a n = A126284 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6443143768119184035.correct : P6443143768119184035.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A126284] [A126284.P6443143768119184035.f1, A126284.P6443143768119184035.a, A126284.P7116744339461656326.a] [A154117, A154117.P13320697860926190376.a]

end A126284

/-!
# A126285: Number of partial mappings (or mapping patterns) from n points to themselves; number of partial endofunctions.

The programs for A126285, there is no canonical definition to state claims against.
-/

/-! ## A126285.P16274822503979786855

`A127911(n)+A001372(n)`
-/

namespace A126285.P16274822503979786855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127911 n + A001372 n

end

end A126285.P16274822503979786855

/-! ## A126285.P1788510583339369437

`A127911(n)+∑[A381123(n)]`
-/

namespace A126285.P1788510583339369437
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381123 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127911 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A126285.P1788510583339369437

/-! ## A126285.P2149952121420697613

`A001372(n)-A057428(n)*A127911(n)`
-/

namespace A126285.P2149952121420697613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001372 n - A057428 n * A127911 n

end

end A126285.P2149952121420697613

/-! ## A126285.P10524011959837130601

`A399663(∑[n]+n)+A127911(n)`
-/

namespace A126285.P10524011959837130601
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399663 (∑ j ∈ Finset.range (n + 1), f1 j + n) + A127911 n

end

end A126285.P10524011959837130601

/-! ## A126285.P6452126564456962631

`A399664(n+∑[n])+A127911(n)`
-/

namespace A126285.P6452126564456962631
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399664 (n + ∑ j ∈ Finset.range (n + 1), f1 j) + A127911 n

end

end A126285.P6452126564456962631

/-! ## A126285.P18160864195042287216

`A127911(n)+A254529(n)/n!`
-/

namespace A126285.P18160864195042287216
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A127911 n : ℚ) + (A254529 n : ℚ) / (Nat.factorial n : ℚ)

end

end A126285.P18160864195042287216

/-! ## A126285.P17497395921770763926

`A127911(n)+A254529(n)/A000142(n)`
-/

namespace A126285.P17497395921770763926
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A127911 n : ℚ) + (A254529 n : ℚ) / (A000142 n : ℚ)

end

end A126285.P17497395921770763926

/-! ## A126285.P11976950835135268976

`A127911(n)+A254529(n)/A130850(A000217(n))`
-/

namespace A126285.P11976950835135268976
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A127911 n : ℚ) + (A254529 n : ℚ) / (A130850 (A000217 n).toNat : ℚ)

end

end A126285.P11976950835135268976

/-!
# A126286: a(1) = 2, a(n) = n * LeastPrimeFactor(n+1) / LeastPrimeFactor(n).

The programs for A126286, the canonical program `A126286.P3188314316785282999` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A126286 has offset 1).

The definition of A126286 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A126286.P3188314316785282999

`A032742(n+1)*A020639(n+2)`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A126286

/-- `A032742(n+1)*A020639(n+2)` -/
def P3188314316785282999.Spec : Prop :=
  ∀ n, P3188314316785282999.a n = A126286 (n + 1)

theorem P3188314316785282999.correct : P3188314316785282999.Spec := by
  intro n
  simp only [A126286, Nat.add_sub_cancel]

end A126286

/-! ## A126286.P4408080867622279020

`(n+1)*ratio[A020639(n+1)]`
-/

namespace A126286.P4408080867622279020
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) * ((f1 (n + 1) : ℚ) / (f1 n : ℚ))

end

end A126286.P4408080867622279020

namespace A126286

/-- `(n+1)*ratio[A020639(n+1)]` -/
def P4408080867622279020.Spec : Prop :=
  ∀ n, P4408080867622279020.a n = (A126286 (n + 1) : ℚ)

end A126286

/-! ## A126286.P3253566879294942649

`A032742(n+1)*A092067(n+1)`
-/

namespace A126286.P3253566879294942649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032742 (n + 1) * A092067 (n + 1)

end

end A126286.P3253566879294942649

namespace A126286

/-- `A032742(n+1)*A092067(n+1)` -/
def P3253566879294942649.Spec : Prop :=
  ∀ n, P3253566879294942649.a n = A126286 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3253566879294942649.correct : P3253566879294942649.Spec := by
  intro n
  simp only [A126286, Nat.add_sub_cancel, A126286.P3253566879294942649.a, A126286.P3188314316785282999.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A032742, A032742.P14489579072839730134.a, A092067, A092067.P15301257153028573810.a, A087349, A087349.P15107742474444681163.a, A061228, A061228.P15642375842617063633.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A126286

/-! ## A126286.P16933191152380407281

`(n+1)/A020639(n+1)*A020639(n+2)`
-/

namespace A126286.P16933191152380407281
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A020639 (n + 1) : ℚ) * (A020639 (n + 2) : ℚ)

end

end A126286.P16933191152380407281

namespace A126286

/-- `(n+1)/A020639(n+1)*A020639(n+2)` -/
def P16933191152380407281.Spec : Prop :=
  ∀ n, P16933191152380407281.a n = (A126286 (n + 1) : ℚ)

end A126286

/-! ## A126286.P6090938828954981719

`lcm(A020639(A000027(n+2)), A032742(n+1))`
-/

namespace A126286.P6090938828954981719
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A020639 (A000027 (n + 2)).toNat) (A032742 (n + 1))

end

end A126286.P6090938828954981719

namespace A126286

/-- `lcm(A020639(A000027(n+2)), A032742(n+1))` -/
def P6090938828954981719.Spec : Prop :=
  ∀ n, (P6090938828954981719.a n : ℤ) = A126286 (n + 1)

end A126286

/-! ## A126286.P16955745933287914307

`A032742(n+1)+A032742(n+1)*A057237(n+2)`
-/

namespace A126286.P16955745933287914307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032742 (n + 1) + A032742 (n + 1) * A057237 (n + 2)

end

end A126286.P16955745933287914307

namespace A126286

/-- `A032742(n+1)+A032742(n+1)*A057237(n+2)` -/
def P16955745933287914307.Spec : Prop :=
  ∀ n, P16955745933287914307.a n = A126286 (n + 1)

end A126286

/-! ## A126286.P1292640683629141937

`(A111234(n+1)-A020639(n+1))*A020639(n+2)`
-/

namespace A126286.P1292640683629141937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A111234 (n + 1) - A020639 (n + 1)) * A020639 (n + 2)

end

end A126286.P1292640683629141937

namespace A126286

/-- `(A111234(n+1)-A020639(n+1))*A020639(n+2)` -/
def P1292640683629141937.Spec : Prop :=
  ∀ n, P1292640683629141937.a n = A126286 (n + 1)

end A126286

/-! ## A126286.P14337931620203348078

`A032742(n+1)/A326065(n+2)*A326136(n+2)`
-/

namespace A126286.P14337931620203348078
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A032742 (n + 1) : ℚ) / (A326065 (n + 2) : ℚ) * (A326136 (n + 2) : ℚ)

end

end A126286.P14337931620203348078

namespace A126286

/-- `A032742(n+1)/A326065(n+2)*A326136(n+2)` -/
def P14337931620203348078.Spec : Prop :=
  ∀ n, P14337931620203348078.a n = (A126286 (n + 1) : ℚ)

end A126286

/-! ## A126286.P3042710778722296432

`(n+1)*ratio[sqrt(A088377(n+1))]`
-/

namespace A126286.P3042710778722296432
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A088377 (n + 1) : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℝ) * (f1 (n + 1) / f1 n)

end

end A126286.P3042710778722296432

namespace A126286

/-- `(n+1)*ratio[sqrt(A088377(n+1))]` -/
def P3042710778722296432.Spec : Prop :=
  ∀ n, P3042710778722296432.a n = (A126286 (n + 1) : ℝ)

end A126286

/-! ## A126286.P13696750364465066490

`(n+1)*(n+2)/A126287(n+2)`
-/

namespace A126286.P13696750364465066490
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) * ((n + 2 : ℚ) / (A126287 (n + 2) : ℚ))

end

end A126286.P13696750364465066490

namespace A126286

/-- `(n+1)*(n+2)/A126287(n+2)` -/
def P13696750364465066490.Spec : Prop :=
  ∀ n, P13696750364465066490.a n = (A126286 (n + 1) : ℚ)

end A126286

/-! ## A126286.P4349367330535518737

`p?[A028233(∏{p}[n+1, #])]*A032742(n+1)`
-/

namespace A126286.P4349367330535518737
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028233 (∏ p ∈ Nat.primeFactors (f2 n), p)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) * A032742 (n + 1)

end

end A126286.P4349367330535518737

namespace A126286

/-- `p?[A028233(∏{p}[n+1, #])]*A032742(n+1)` -/
def P4349367330535518737.Spec : Prop :=
  ∀ n, P4349367330535518737.a n = A126286 (n + 1)

end A126286

/-! ## A126286.P546398247206691113

`A014963(A028233(n+2))*A032742(n+1)`
-/

namespace A126286.P546398247206691113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A028233 (n + 2)).toNat * A032742 (n + 1)

end

end A126286.P546398247206691113

namespace A126286

/-- `A014963(A028233(n+2))*A032742(n+1)` -/
def P546398247206691113.Spec : Prop :=
  ∀ n, P546398247206691113.a n = A126286 (n + 1)

end A126286

/-! ## A126286.P7646894823206845021

`p?[A008578(A055396(n+1)+1)]*A032742(n+1)`
-/

namespace A126286.P7646894823206845021
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A055396 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) * A032742 (n + 1)

end

end A126286.P7646894823206845021

namespace A126286

/-- `p?[A008578(A055396(n+1)+1)]*A032742(n+1)` -/
def P7646894823206845021.Spec : Prop :=
  ∀ n, P7646894823206845021.a n = A126286 (n + 1)

end A126286

/-! ## A126286.P4376961203326339746

`(A046669(n+2)-A046669(n+1))*A032742(n+1)`
-/

namespace A126286.P4376961203326339746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A046669 (n + 2) - A046669 (n + 1)) * A032742 (n + 1)

end

end A126286.P4376961203326339746

namespace A126286

/-- `(A046669(n+2)-A046669(n+1))*A032742(n+1)` -/
def P4376961203326339746.Spec : Prop :=
  ∀ n, P4376961203326339746.a n = A126286 (n + 1)

end A126286

/-! ## A126286.P3833172403595788085

`(A111234(n+2)-A032742(n+2))*A032742(n+1)`
-/

namespace A126286.P3833172403595788085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A111234 (n + 2) - A032742 (n + 2)) * A032742 (n + 1)

end

end A126286.P3833172403595788085

namespace A126286

/-- `(A111234(n+2)-A032742(n+2))*A032742(n+1)` -/
def P3833172403595788085.Spec : Prop :=
  ∀ n, P3833172403595788085.a n = A126286 (n + 1)

end A126286

/-! ## A126286.P15977697717772389972

`(A285109(n+2)-A020639(n+2))/A020639(n+1)`
-/

namespace A126286.P15977697717772389972
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A285109 (n + 2) - A020639 (n + 2) : ℚ) / (A020639 (n + 1) : ℚ)

end

end A126286.P15977697717772389972

namespace A126286

/-- `(A285109(n+2)-A020639(n+2))/A020639(n+1)` -/
def P15977697717772389972.Spec : Prop :=
  ∀ n, P15977697717772389972.a n = (A126286 (n + 1) : ℚ)

end A126286

/-! ## A126286.P5959831261553716657

`A032742(n+1)/A006530(n+2)*A066048(n+2)`
-/

namespace A126286.P5959831261553716657
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A032742 (n + 1) : ℚ) / (A006530 (n + 2) : ℚ) * (A066048 (n + 2) : ℚ)

end

end A126286.P5959831261553716657

namespace A126286

/-- `A032742(n+1)/A006530(n+2)*A066048(n+2)` -/
def P5959831261553716657.Spec : Prop :=
  ∀ n, P5959831261553716657.a n = (A126286 (n + 1) : ℚ)

end A126286

/-! ## A126286.P1086746364045485372

`A032742(n+1)/A088377(n+2)*A088378(n+2)`
-/

namespace A126286.P1086746364045485372
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A032742 (n + 1) : ℚ) / (A088377 (n + 2) : ℚ) * (A088378 (n + 2) : ℚ)

end

end A126286.P1086746364045485372

namespace A126286

/-- `A032742(n+1)/A088377(n+2)*A088378(n+2)` -/
def P1086746364045485372.Spec : Prop :=
  ∀ n, P1086746364045485372.a n = (A126286 (n + 1) : ℚ)

end A126286

/-!
# A126287: a(1) = 1, a(2) = 1, a(n) = n * LeastPrimeFactor(n-1) / LeastPrimeFactor(n).

The programs for A126287, the canonical program `A126287.P193482144335799817` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A126287 has offset 1).

The definition of A126287 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A126287.P193482144335799817

`A020639(∏{p}[n, #])*A032742(n+1)`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A126287

/-- `A020639(∏{p}[n, #])*A032742(n+1)` -/
def P193482144335799817.Spec : Prop :=
  ∀ n, P193482144335799817.a n = A126287 (n + 1)

theorem P193482144335799817.correct : P193482144335799817.Spec := by
  intro n
  simp only [A126287, Nat.add_sub_cancel]

end A126287

/-! ## A126287.P4034175362151418823

`A028233(∏{p}[n, #])*A032742(n+1)`
-/

namespace A126287.P4034175362151418823
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028233 (∏ p ∈ Nat.primeFactors (f1 n), p) * A032742 (n + 1)

end

end A126287.P4034175362151418823

namespace A126287

/-- `A028233(∏{p}[n, #])*A032742(n+1)` -/
def P4034175362151418823.Spec : Prop :=
  ∀ n, P4034175362151418823.a n = A126287 (n + 1)

end A126287

/-! ## A126287.P13123750464989787545

`A032742(n+1)*A034684(∏{p}[n, #])`
-/

namespace A126287.P13123750464989787545
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032742 (n + 1) * A034684 (∏ p ∈ Nat.primeFactors (f1 n), p)

end

end A126287.P13123750464989787545

namespace A126287

/-- `A032742(n+1)*A034684(∏{p}[n, #])` -/
def P13123750464989787545.Spec : Prop :=
  ∀ n, P13123750464989787545.a n = A126287 (n + 1)

end A126287

/-! ## A126287.P10753384015077570556

`A032742(n+1)*A126773(∏{p}[n, #])`
-/

namespace A126287.P10753384015077570556
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032742 (n + 1) * A126773 (∏ p ∈ Nat.primeFactors (f1 n), p)

end

end A126287.P10753384015077570556

namespace A126287

/-- `A032742(n+1)*A126773(∏{p}[n, #])` -/
def P10753384015077570556.Spec : Prop :=
  ∀ n, P10753384015077570556.a n = A126287 (n + 1)

end A126287

/-! ## A126287.P5493722475129795183

`(n+1)/∏{p}[A020639(n+1), #/A020639(n)]`
-/

namespace A126287.P5493722475129795183
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (∏ p ∈ Nat.primeFactors (f1 n).natAbs, (p : ℚ) / (A020639 n : ℚ))

end

end A126287.P5493722475129795183

namespace A126287

/-- `(n+1)/∏{p}[A020639(n+1), #/A020639(n)]` -/
def P5493722475129795183.Spec : Prop :=
  ∀ n, P5493722475129795183.a n = (A126287 (n + 1) : ℚ)

end A126287

/-! ## A126287.P8078605021313289806

`A020639(A028310(n))*A032742(n+1)`
-/

namespace A126287.P8078605021313289806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A028310 n).toNat * A032742 (n + 1)

end

end A126287.P8078605021313289806

namespace A126287

/-- `A020639(A028310(n))*A032742(n+1)` -/
def P8078605021313289806.Spec : Prop :=
  ∀ n, P8078605021313289806.a n = A126287 (n + 1)

end A126287

/-! ## A126287.P10763953459045394980

`(n+1-A060681(n+1))*A020639(A028310(n))`
-/

namespace A126287.P10763953459045394980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℤ) - A060681 (n + 1)) * A020639 (A028310 n).toNat

end

end A126287.P10763953459045394980

namespace A126287

/-- `(n+1-A060681(n+1))*A020639(A028310(n))` -/
def P10763953459045394980.Spec : Prop :=
  ∀ n, P10763953459045394980.a n = A126287 (n + 1)

end A126287

/-! ## A126287.P6912295260681511001

`(n+1)/A020639(n+1)*A020639(A028310(n))`
-/

namespace A126287.P6912295260681511001
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A020639 (n + 1) : ℚ) * (A020639 (A028310 n).toNat : ℚ)

end

end A126287.P6912295260681511001

namespace A126287

/-- `(n+1)/A020639(n+1)*A020639(A028310(n))` -/
def P6912295260681511001.Spec : Prop :=
  ∀ n, P6912295260681511001.a n = (A126287 (n + 1) : ℚ)

end A126287

/-! ## A126287.P4172601838077117727

`(n+1)/A020639(n+1)*A020639(A257088(n))`
-/

namespace A126287.P4172601838077117727
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A020639 (n + 1) : ℚ) * (A020639 (A257088 n).toNat : ℚ)

end

end A126287.P4172601838077117727

namespace A126287

/-- `(n+1)/A020639(n+1)*A020639(A257088(n))` -/
def P4172601838077117727.Spec : Prop :=
  ∀ n, P4172601838077117727.a n = (A126287 (n + 1) : ℚ)

end A126287

/-! ## A126287.P3456963078686211166

`gcd(n+1, A285639(n+1))*A020639(A028310(n))`
-/

namespace A126287.P3456963078686211166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd (n + 1 : ℤ) (A285639 (n + 1)) : ℤ) * A020639 (A028310 n).toNat

end

end A126287.P3456963078686211166

namespace A126287

/-- `gcd(n+1, A285639(n+1))*A020639(A028310(n))` -/
def P3456963078686211166.Spec : Prop :=
  ∀ n, P3456963078686211166.a n = A126287 (n + 1)

end A126287

/-! ## A126287.P17321041791080313875

`(n+1)/A020639(n+1)*A020639(A000007(n)+n)`
-/

namespace A126287.P17321041791080313875
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A020639 (n + 1) : ℚ) * (A020639 (A000007 n + (n : ℤ)).toNat : ℚ)

end

end A126287.P17321041791080313875

namespace A126287

/-- `(n+1)/A020639(n+1)*A020639(A000007(n)+n)` -/
def P17321041791080313875.Spec : Prop :=
  ∀ n, P17321041791080313875.a n = (A126287 (n + 1) : ℚ)

end A126287

/-! ## A126287.P14626291514652553097

`gcd((2*n+1)²+n, A220096(n+1))*A020639(A028310(n))`
-/

namespace A126287.P14626291514652553097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd ((2 * n + 1) ^ 2 + n : ℤ) (A220096 (n + 1)) : ℤ) * A020639 (A028310 n).toNat

end

end A126287.P14626291514652553097

namespace A126287

/-- `gcd((2*n+1)²+n, A220096(n+1))*A020639(A028310(n))` -/
def P14626291514652553097.Spec : Prop :=
  ∀ n, P14626291514652553097.a n = A126287 (n + 1)

end A126287

/-! ## A126287.P16496856762387824600

`(n+1)/ratio[A020639(A000007(n)+n)]`
-/

namespace A126287.P16496856762387824600
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / ((f1 (n + 1) : ℚ) / (f1 n : ℚ))

end

end A126287.P16496856762387824600

namespace A126287

/-- `(n+1)/ratio[A020639(A000007(n)+n)]` -/
def P16496856762387824600.Spec : Prop :=
  ∀ n, P16496856762387824600.a n = (A126287 (n + 1) : ℚ)

end A126287

/-! ## A126287.P17807519726620642469

`A020639(A253909(n))*A032742(n+1)`
-/

namespace A126287.P17807519726620642469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A253909 n).toNat * A032742 (n + 1)

end

end A126287.P17807519726620642469

namespace A126287

/-- `A020639(A253909(n))*A032742(n+1)` -/
def P17807519726620642469.Spec : Prop :=
  ∀ n, P17807519726620642469.a n = A126287 (n + 1)

end A126287

/-! ## A126287.P14984038627258319582

`(n+1)/A020639(n+1)*A020639(A253909(n))`
-/

namespace A126287.P14984038627258319582
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A020639 (n + 1) : ℚ) * (A020639 (A253909 n).toNat : ℚ)

end

end A126287.P14984038627258319582

namespace A126287

/-- `(n+1)/A020639(n+1)*A020639(A253909(n))` -/
def P14984038627258319582.Spec : Prop :=
  ∀ n, P14984038627258319582.a n = (A126287 (n + 1) : ℚ)

end A126287

/-!
# A126288: a(1) = 2, a(n) = n * LargestPrimeFactor(n+1) / LargestPrimeFactor(n).

The programs for A126288, the canonical program `A126288.P6496446595798080403` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A126288 has offset 1).

The definition of A126288 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A126288.P6496446595798080403

`A006530(n+2)*A052126(n+1)`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A126288

/-- `A006530(n+2)*A052126(n+1)` -/
def P6496446595798080403.Spec : Prop :=
  ∀ n, P6496446595798080403.a n = A126288 (n + 1)

theorem P6496446595798080403.correct : P6496446595798080403.Spec := by
  intro n
  simp only [A126288, Nat.add_sub_cancel]

end A126288

/-! ## A126288.P14162394253966841104

`(n+1)*A006530(n+2)/A006530(n+1)`
-/

namespace A126288.P14162394253966841104
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℤ) * A006530 (n + 2) : ℚ) / (A006530 (n + 1) : ℚ)

end

end A126288.P14162394253966841104

namespace A126288

/-- `(n+1)*A006530(n+2)/A006530(n+1)` -/
def P14162394253966841104.Spec : Prop :=
  ∀ n, P14162394253966841104.a n = (A126288 (n + 1) : ℚ)

end A126288

/-! ## A126288.P2958632479746622179

`(n+1)*ratio[A006530(n+1)]`
-/

namespace A126288.P2958632479746622179
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) * ((f1 (n + 1) : ℚ) / (f1 n : ℚ))

end

end A126288.P2958632479746622179

namespace A126288

/-- `(n+1)*ratio[A006530(n+1)]` -/
def P2958632479746622179.Spec : Prop :=
  ∀ n, P2958632479746622179.a n = (A126288 (n + 1) : ℚ)

end A126288

/-! ## A126288.P18033168370758842223

`A052126(n+1)*A088387(A007947(n+2))`
-/

namespace A126288.P18033168370758842223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052126 (n + 1) * A088387 (A007947 (n + 2)).toNat

end

end A126288.P18033168370758842223

namespace A126288

/-- `A052126(n+1)*A088387(A007947(n+2))` -/
def P18033168370758842223.Spec : Prop :=
  ∀ n, P18033168370758842223.a n = A126288 (n + 1)

end A126288

/-! ## A126288.P16834160863407543335

`lcm(A006530(n+2), A052126(A000027(n+1)))`
-/

namespace A126288.P16834160863407543335
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A006530 (n + 2)) (A052126 (A000027 (n + 1)).toNat)

end

end A126288.P16834160863407543335

namespace A126288

/-- `lcm(A006530(n+2), A052126(A000027(n+1)))` -/
def P16834160863407543335.Spec : Prop :=
  ∀ n, (P16834160863407543335.a n : ℤ) = A126288 (n + 1)

end A126288

/-! ## A126288.P705906137519838867

`A008578(A061395(n+2)+1)*A052126(n+1)`
-/

namespace A126288.P705906137519838867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A061395 (n + 2) + 1).toNat * A052126 (n + 1)

end

end A126288.P705906137519838867

namespace A126288

/-- `A008578(A061395(n+2)+1)*A052126(n+1)` -/
def P705906137519838867.Spec : Prop :=
  ∀ n, P705906137519838867.a n = A126288 (n + 1)

end A126288

/-! ## A126288.P17833203727471580779

`p?[A318884(n+1)-A318886(n+1)]*A052126(n+1)`
-/

namespace A126288.P17833203727471580779
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318884 (n + 1) - A318886 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) * A052126 (n + 1)

end

end A126288.P17833203727471580779

namespace A126288

/-- `p?[A318884(n+1)-A318886(n+1)]*A052126(n+1)` -/
def P17833203727471580779.Spec : Prop :=
  ∀ n, P17833203727471580779.a n = A126288 (n + 1)

end A126288

/-! ## A126288.P2468572724515355986

`(n+1)*(n+2)/A126289(n+2)`
-/

namespace A126288.P2468572724515355986
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) * ((n + 2 : ℚ) / (A126289 (n + 2) : ℚ))

end

end A126288.P2468572724515355986

namespace A126288

/-- `(n+1)*(n+2)/A126289(n+2)` -/
def P2468572724515355986.Spec : Prop :=
  ∀ n, P2468572724515355986.a n = (A126288 (n + 1) : ℚ)

end A126288

/-! ## A126288.P9394961676679687411

`A052126(n+1)*A111089(n+2)`
-/

namespace A126288.P9394961676679687411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052126 (n + 1) * A111089 (n + 2)

end

end A126288.P9394961676679687411

namespace A126288

/-- `A052126(n+1)*A111089(n+2)` -/
def P9394961676679687411.Spec : Prop :=
  ∀ n, P9394961676679687411.a n = A126288 (n + 1)

end A126288

/-! ## A126288.P17025984758313077363

`p?[A053585(∏{p}[n+1, #])]*A052126(n+1)`
-/

namespace A126288.P17025984758313077363
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053585 (∏ p ∈ Nat.primeFactors (f2 n), p)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) * A052126 (n + 1)

end

end A126288.P17025984758313077363

namespace A126288

/-- `p?[A053585(∏{p}[n+1, #])]*A052126(n+1)` -/
def P17025984758313077363.Spec : Prop :=
  ∀ n, P17025984758313077363.a n = A126288 (n + 1)

end A126288

/-! ## A126288.P15520480166408637057

`(n+2)/A052126(n+2)*A052126(n+1)`
-/

namespace A126288.P15520480166408637057
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℚ) / (A052126 (n + 2) : ℚ) * (A052126 (n + 1) : ℚ)

end

end A126288.P15520480166408637057

namespace A126288

/-- `(n+2)/A052126(n+2)*A052126(n+1)` -/
def P15520480166408637057.Spec : Prop :=
  ∀ n, P15520480166408637057.a n = (A126288 (n + 1) : ℚ)

end A126288

/-! ## A126288.P1757289711153009965

`A006530(n+2)*A269304(n+1)-A253560(n+2)`
-/

namespace A126288.P1757289711153009965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 2) * A269304 (n + 1) - A253560 (n + 2)

end

end A126288.P1757289711153009965

namespace A126288

/-- `A006530(n+2)*A269304(n+1)-A253560(n+2)` -/
def P1757289711153009965.Spec : Prop :=
  ∀ n, P1757289711153009965.a n = A126288 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1757289711153009965.correct : P1757289711153009965.Spec := by
  intro n
  simp only [A126288, Nat.add_sub_cancel, A126288.P1757289711153009965.a, A126288.P6496446595798080403.a, A006530, A006530.P7497384957521200611.a, A052126, A052126.P1944428405920482243.a, A253560, A253560.P6679352984908299498.a, A269304, A269304.P13577493983909923936.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A126288

/-! ## A126288.P7848931786467576493

`(A129598(n+2)-A006530(n+2))/A006530(n+1)`
-/

namespace A126288.P7848931786467576493
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A129598 (n + 2) - A006530 (n + 2) : ℚ) / (A006530 (n + 1) : ℚ)

end

end A126288.P7848931786467576493

namespace A126288

/-- `(A129598(n+2)-A006530(n+2))/A006530(n+1)` -/
def P7848931786467576493.Spec : Prop :=
  ∀ n, P7848931786467576493.a n = (A126288 (n + 1) : ℚ)

end A126288

/-! ## A126288.P1983743158078758232

`(A253560(n+2)-A006530(n+2))/A006530(n+1)`
-/

namespace A126288.P1983743158078758232
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A253560 (n + 2) - A006530 (n + 2) : ℚ) / (A006530 (n + 1) : ℚ)

end

end A126288.P1983743158078758232

namespace A126288

/-- `(A253560(n+2)-A006530(n+2))/A006530(n+1)` -/
def P1983743158078758232.Spec : Prop :=
  ∀ n, P1983743158078758232.a n = (A126288 (n + 1) : ℚ)

end A126288

/-! ## A126288.P8740878733981497293

`p?[A051664(n+1)-A070536(n+1)]*A052126(n+1)`
-/

namespace A126288.P8740878733981497293
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051664 (n + 1) - A070536 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) * A052126 (n + 1)

end

end A126288.P8740878733981497293

namespace A126288

/-- `p?[A051664(n+1)-A070536(n+1)]*A052126(n+1)` -/
def P8740878733981497293.Spec : Prop :=
  ∀ n, P8740878733981497293.a n = A126288 (n + 1)

end A126288

/-! ## A126288.P11639840021964318445

`p?[A027746(A022559(n+1)+1)]*A052126(n+1)`
-/

namespace A126288.P11639840021964318445
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027746 (A022559 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) * A052126 (n + 1)

end

end A126288.P11639840021964318445

namespace A126288

/-- `p?[A027746(A022559(n+1)+1)]*A052126(n+1)` -/
def P11639840021964318445.Spec : Prop :=
  ∀ n, P11639840021964318445.a n = A126288 (n + 1)

end A126288

/-! ## A126288.P3766888773555747467

`A111089(n+2)/A111089(n+1)*A233583(n+2)`
-/

namespace A126288.P3766888773555747467
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A111089 (n + 2) : ℚ) / (A111089 (n + 1) : ℚ) * (A233583 (n + 2) : ℚ)

end

end A126288.P3766888773555747467

namespace A126288

/-- `A111089(n+2)/A111089(n+1)*A233583(n+2)` -/
def P3766888773555747467.Spec : Prop :=
  ∀ n, P3766888773555747467.a n = (A126288 (n + 1) : ℚ)

end A126288

/-! ## A126288.P2272834757402457239

`A014963(A304180(n+2))*A052126(n+1)`
-/

namespace A126288.P2272834757402457239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A304180 (n + 2)).toNat * A052126 (n + 1)

end

end A126288.P2272834757402457239

namespace A126288

/-- `A014963(A304180(n+2))*A052126(n+1)` -/
def P2272834757402457239.Spec : Prop :=
  ∀ n, P2272834757402457239.a n = A126288 (n + 1)

end A126288

/-!
# A126289: a(1) = 1, a(2) = 1, a(n) = n * LargestPrimeFactor(n-1) / LargestPrimeFactor(n).

The programs for A126289, the canonical program `A126289.P2545217101425683168` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A126289 has offset 1).

The definition of A126289 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A126289.P8646818555940745172

`A006530(∏{p}[n, #])*A052126(n+1)`
-/

namespace A126289.P8646818555940745172
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (∏ p ∈ Nat.primeFactors (f1 n), p) * A052126 (n + 1)

end

end A126289.P8646818555940745172

namespace A126289

/-- `A006530(∏{p}[n, #])*A052126(n+1)` -/
def P8646818555940745172.Spec : Prop :=
  ∀ n, P8646818555940745172.a n = A126289 (n + 1)

end A126289

/-! ## A126289.P3041883855130115799

`A034699(∏{p}[n, #])*A052126(n+1)`
-/

namespace A126289.P3041883855130115799
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034699 (∏ p ∈ Nat.primeFactors (f1 n), p) * A052126 (n + 1)

end

end A126289.P3041883855130115799

namespace A126289

/-- `A034699(∏{p}[n, #])*A052126(n+1)` -/
def P3041883855130115799.Spec : Prop :=
  ∀ n, P3041883855130115799.a n = A126289 (n + 1)

end A126289

/-! ## A126289.P7216628106676532077

`A052126(n+1)*A053585(∏{p}[n, #])`
-/

namespace A126289.P7216628106676532077
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052126 (n + 1) * A053585 (∏ p ∈ Nat.primeFactors (f1 n), p)

end

end A126289.P7216628106676532077

namespace A126289

/-- `A052126(n+1)*A053585(∏{p}[n, #])` -/
def P7216628106676532077.Spec : Prop :=
  ∀ n, P7216628106676532077.a n = A126289 (n + 1)

end A126289

/-! ## A126289.P11157866859817348813

`A006530(A028310(n))*A052126(n+1)`
-/

namespace A126289.P11157866859817348813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A028310 n).toNat * A052126 (n + 1)

end

end A126289.P11157866859817348813

namespace A126289

/-- `A006530(A028310(n))*A052126(n+1)` -/
def P11157866859817348813.Spec : Prop :=
  ∀ n, P11157866859817348813.a n = A126289 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11157866859817348813.correct : P11157866859817348813.Spec := by
  intro n
  simp only [A126289, Nat.add_sub_cancel, A126289.P11157866859817348813.a, A126289.P2545217101425683168.a, A006530, A006530.P7497384957521200611.a, A028310, A028310.P18130301328277559831.a, A052126, A052126.P1944428405920482243.a, A171462, A171462.P186066025836437895.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A126289

/-! ## A126289.P983544826643897030

`A006530(A257088(n))*A052126(n+1)`
-/

namespace A126289.P983544826643897030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A257088 n).toNat * A052126 (n + 1)

end

end A126289.P983544826643897030

namespace A126289

/-- `A006530(A257088(n))*A052126(n+1)` -/
def P983544826643897030.Spec : Prop :=
  ∀ n, P983544826643897030.a n = A126289 (n + 1)

end A126289

/-! ## A126289.P2545217101425683168

`(1-A171462(n+1)+n)*A006530(A028310(n))`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A126289

/-- `(1-A171462(n+1)+n)*A006530(A028310(n))` -/
def P2545217101425683168.Spec : Prop :=
  ∀ n, P2545217101425683168.a n = A126289 (n + 1)

theorem P2545217101425683168.correct : P2545217101425683168.Spec := by
  intro n
  simp only [A126289, Nat.add_sub_cancel]

end A126289

/-! ## A126289.P18066024107336930277

`(n+1)/A006530(n+1)*A006530(A028310(n))`
-/

namespace A126289.P18066024107336930277
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A006530 (n + 1) : ℚ) * (A006530 (A028310 n).toNat : ℚ)

end

end A126289.P18066024107336930277

namespace A126289

/-- `(n+1)/A006530(n+1)*A006530(A028310(n))` -/
def P18066024107336930277.Spec : Prop :=
  ∀ n, P18066024107336930277.a n = (A126289 (n + 1) : ℚ)

end A126289

/-! ## A126289.P5599662695748227459

`(n+1)/A006530(n+1)*A006530(A257088(n))`
-/

namespace A126289.P5599662695748227459
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A006530 (n + 1) : ℚ) * (A006530 (A257088 n).toNat : ℚ)

end

end A126289.P5599662695748227459

namespace A126289

/-- `(n+1)/A006530(n+1)*A006530(A257088(n))` -/
def P5599662695748227459.Spec : Prop :=
  ∀ n, P5599662695748227459.a n = (A126289 (n + 1) : ℚ)

end A126289

/-! ## A126289.P17035736945287961440

`lcm(n+1, A006530(A008574(n)))/A006530(n+1)`
-/

namespace A126289.P17035736945287961440
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm (n + 1 : ℤ) (A006530 (A008574 n).toNat) : ℚ) / (A006530 (n + 1) : ℚ)

end

end A126289.P17035736945287961440

namespace A126289

/-- `lcm(n+1, A006530(A008574(n)))/A006530(n+1)` -/
def P17035736945287961440.Spec : Prop :=
  ∀ n, P17035736945287961440.a n = (A126289 (n + 1) : ℚ)

end A126289

/-! ## A126289.P4003527466288827548

`(n+1)/ratio[A006530(A000007(n)+n)]`
-/

namespace A126289.P4003527466288827548
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / ((f1 (n + 1) : ℚ) / (f1 n : ℚ))

end

end A126289.P4003527466288827548

namespace A126289

/-- `(n+1)/ratio[A006530(A000007(n)+n)]` -/
def P4003527466288827548.Spec : Prop :=
  ∀ n, P4003527466288827548.a n = (A126289 (n + 1) : ℚ)

end A126289

/-! ## A126289.P10939431452843375521

`A027746(A022559(n)+1)*A052126(n+1)`
-/

namespace A126289.P10939431452843375521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027746 (A022559 n + 1).toNat * A052126 (n + 1)

end

end A126289.P10939431452843375521

namespace A126289

/-- `A027746(A022559(n)+1)*A052126(n+1)` -/
def P10939431452843375521.Spec : Prop :=
  ∀ n, P10939431452843375521.a n = A126289 (n + 1)

end A126289

/-! ## A126289.P10087503286811050104

`(n+1)/A006530(n+1)*A027746(A022559(n)+1)`
-/

namespace A126289.P10087503286811050104
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A006530 (n + 1) : ℚ) * (A027746 (A022559 n + 1).toNat : ℚ)

end

end A126289.P10087503286811050104

namespace A126289

/-- `(n+1)/A006530(n+1)*A027746(A022559(n)+1)` -/
def P10087503286811050104.Spec : Prop :=
  ∀ n, P10087503286811050104.a n = (A126289 (n + 1) : ℚ)

end A126289

/-!
# A126290: Signature-permutation of a Catalan automorphism: A069772-conjugate of A125976.

The programs for A126290, there is no canonical definition to state claims against.
-/

/-! ## A126290.P5707988315050469146

`A126313(A069772(n))`
-/

namespace A126290.P5707988315050469146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126313 (A069772 n).toNat

end

end A126290.P5707988315050469146

/-! ## A126290.P18079220044999734161

`A126315(A069771(n))`
-/

namespace A126290.P18079220044999734161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126315 (A069771 n).toNat

end

end A126290.P18079220044999734161

/-! ## A126290.P14782478275074777143

`A069772(A126314(n))`
-/

namespace A126290.P14782478275074777143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069772 (A126314 n).toNat

end

end A126290.P14782478275074777143

/-! ## A126290.P3449062969751269936

`A069771(A126316(n))`
-/

namespace A126290.P3449062969751269936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069771 (A126316 n).toNat

end

end A126290.P3449062969751269936

/-! ## A126290.P2473448122598159954

`A057164(A126315(A069772(A126316(A126315(n)))))`
-/

namespace A126290.P2473448122598159954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057164 (A126315 (A069772 (A126316 (A126315 n).toNat).toNat).toNat).toNat

end

end A126290.P2473448122598159954

/-!
# A126292: Maximum cycle size in range [A014137(n-1)..A014138(n-1)] of permutation A125985/A125986.

The programs for A126292, there is no canonical definition to state claims against.
-/

/-! ## A126292.P1980950674012774862

`A096115(A115451(n))`
-/

namespace A126292.P1980950674012774862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096115 (A115451 n).toNat

end

end A126292.P1980950674012774862

/-! ## A126292.P1970134413736637712

`A319626(A137564(n!))`
-/

namespace A126292.P1970134413736637712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319626 (A137564 (Nat.factorial n)).toNat

end

end A126292.P1970134413736637712

/-! ## A126292.P2314226087659693938

`A329900(n!*A316674(n))`
-/

namespace A126292.P2314226087659693938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329900 ((Nat.factorial n : ℤ) * A316674 n).toNat

end

end A126292.P2314226087659693938

/-! ## A126292.P4726369689333525965

`A307856(n+1)*A358372(ceil(2^(n-1)))`
-/

namespace A126292.P4726369689333525965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307856 (n + 1) * A358372 ⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉.toNat

end

end A126292.P4726369689333525965

/-!
# A126293: Least common multiple of all cycle sizes in range [A014137(n-1)..A014138(n-1)] of permutation A125985/A125986.

The programs for A126293, there is no canonical definition to state claims against.
-/

/-! ## A126293.P5153229090161535540

`A073203(∑[n])*A126297(n)`
-/

namespace A126293.P5153229090161535540
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073203 (∑ j ∈ Finset.range (n + 1), f1 j) * A126297 n

end

end A126293.P5153229090161535540

/-! ## A126293.P15329648419249340121

`gcd(2, A000013(n))*A126297(n)`
-/

namespace A126293.P15329648419249340121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd 2 (A000013 n) : ℤ) * A126297 n

end

end A126293.P15329648419249340121

/-! ## A126293.P10031112502408064301

`A040000(n²-n)*A126297(n)`
-/

namespace A126293.P10031112502408064301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 (n ^ 2 - n) * A126297 n

end

end A126293.P10031112502408064301

/-! ## A126293.P15745987360513689298

`A020639(A000013(n))*A126297(n)`
-/

namespace A126293.P15745987360513689298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A000013 n).toNat * A126297 n

end

end A126293.P15745987360513689298

/-! ## A126293.P7890423993197677800

`A020639(A037223(n))*A126297(n)`
-/

namespace A126293.P7890423993197677800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A037223 n).toNat * A126297 n

end

end A126293.P7890423993197677800

/-!
# A126294: Number of cycles in range [A014137(n-1)..A014138(n-1)] of permutation A125987/A125988.

The programs for A126294, there is no canonical definition to state claims against.
-/

/-! ## A126294.P6257226542777331851

`A131996(A177432(n))`
-/

namespace A126294.P6257226542777331851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131996 (A177432 n).toNat

end

end A126294.P6257226542777331851

/-! ## A126294.P9114640450623412932

`A353853(A000009(2*(n+2))-∑{d}[n+1, #])`
-/

namespace A126294.P9114640450623412932
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353853 (A000009 (2 * (n + 2)) - ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ)).toNat

end

end A126294.P9114640450623412932

/-! ## A126294.P6660554835640740584

`A085263(A104878(n)+A025192(n))`
-/

namespace A126294.P6660554835640740584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085263 (A104878 n + A025192 n).toNat

end

end A126294.P6660554835640740584

/-! ## A126294.P2139200690225400433

`A364669(n)+A010449(A364673(n))`
-/

namespace A126294.P2139200690225400433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364669 n + A010449 (A364673 n).toNat

end

end A126294.P2139200690225400433

/-! ## A126294.P3275711730422942682

`and(A342622(A109553(n)), A351018(n))`
-/

namespace A126294.P3275711730422942682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A342622 (A109553 n).toNat) (A351018 n)

end

end A126294.P3275711730422942682

/-!
# A126296: Maximum cycle size in range [A014137(n-1)..A014138(n-1)] of permutation A125987/A125988.

The programs for A126296, there is no canonical definition to state claims against.
-/

/-! ## A126296.P8522087978144187011

`A163529(A052841(n))+1`
-/

namespace A126296.P8522087978144187011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163529 (A052841 n).toNat + 1

end

end A126296.P8522087978144187011

/-! ## A126296.P18320457114074640327

`A297769(A026021(n))-A002262(n)`
-/

namespace A126296.P18320457114074640327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297769 (A026021 n).toNat - A002262 n

end

end A126296.P18320457114074640327

/-! ## A126296.P1841392620831174843

`or(A000196(A216367(n)), A054358(n))`
-/

namespace A126296.P1841392620831174843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000196 (A216367 n).toNat) (A054358 n)

end

end A126296.P1841392620831174843

/-! ## A126296.P11271643490814180707

`or(A002330(A001349(n)), A327472(n))`
-/

namespace A126296.P11271643490814180707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A002330 (A001349 n).toNat) (A327472 n)

end

end A126296.P11271643490814180707

/-!
# A126297: Least common multiple of all cycle sizes in range [A014137(n-1)..A014138(n-1)] of permutation A125987/A125988.

The programs for A126297, there is no canonical definition to state claims against.
-/

/-! ## A126297.P14181670216027516763

`ceil(A126293(n)/2)`
-/

namespace A126297.P14181670216027516763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A126293 n : ℚ) / 2⌉

end

end A126297.P14181670216027516763

/-! ## A126297.P1535857394906526510

`A126293(n)/A073203(∑[n])`
-/

namespace A126297.P1535857394906526510
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A126293 n : ℚ) / (A073203 (∑ j ∈ Finset.range (n + 1), f1 j) : ℚ)

end

end A126297.P1535857394906526510

/-! ## A126297.P6791153970790404840

`A126293(n)/gcd(2, A000013(n))`
-/

namespace A126297.P6791153970790404840
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A126293 n : ℚ) / (Int.gcd 2 (A000013 n) : ℚ)

end

end A126297.P6791153970790404840

/-! ## A126297.P13583087910184510764

`lcm(A040000(2*(n+1)), A126293(n))/2`
-/

namespace A126297.P13583087910184510764
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm (A040000 (2 * (n + 1))) (A126293 n) : ℚ) / 2

end

end A126297.P13583087910184510764

/-! ## A126297.P11987690142880757904

`A126293(n)/A020639(A000013(n))`
-/

namespace A126297.P11987690142880757904
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A126293 n : ℚ) / (A020639 (A000013 n).toNat : ℚ)

end

end A126297.P11987690142880757904

/-!
# A126298: Fixed points of the permutation A125987/A125988.

The programs for A126298, there is no canonical definition to state claims against.
-/

/-! ## A126298.P1596236798337802530

`eq[n, A125985(A125985(n))]`
-/

namespace A126298.P1596236798337802530
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125985 (A125985 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A126298.P1596236798337802530

/-! ## A126298.P2788496765070608249

`eq[n, A125986(A125986(n))]`
-/

namespace A126298.P2788496765070608249
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125986 (A125986 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A126298.P2788496765070608249

/-! ## A126298.P12739212742600971493

`lt[xor(A125985(n), A125986(n)), 1]`
-/

namespace A126298.P12739212742600971493
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A125985 n) (A125986 n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A126298.P12739212742600971493

/-! ## A126298.P9728630595610892267

`eq[n, A125987(n)]`
-/

namespace A126298.P9728630595610892267
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125987 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A126298.P9728630595610892267

/-! ## A126298.P8147117180871856638

`eq[n, A125988(n)]`
-/

namespace A126298.P8147117180871856638
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125988 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A126298.P8147117180871856638

/-!
# A126299: Factorial codes for the fixed points of the square of Vaillé's 1997 bijection on Dyck paths.

The programs for A126299, there is no canonical definition to state claims against.
-/

/-! ## A126299.P16821916549525770972

`A007623(A071156(A126298(n)))`
-/

namespace A126299.P16821916549525770972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007623 (A071156 (A126298 n).toNat).toNat

end

end A126299.P16821916549525770972

/-! ## A126299.P1171048180437391229

`∪[A002275(n), A076641(A002275(n))]`
-/

namespace A126299.P1171048180437391229
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002275 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076641 (A002275 n).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A126299.P1171048180437391229

/-! ## A126299.P2250768736127288744

`∪[A002275(n), A028310(A138793(n+1))]`
-/

namespace A126299.P2250768736127288744
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002275 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (A138793 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A126299.P2250768736127288744

