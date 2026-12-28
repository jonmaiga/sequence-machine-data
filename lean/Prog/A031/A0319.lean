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
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C041
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C048
import Seq.B000.C050
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C010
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
import Seq.Opaque.C023
import Seq.Opaque.C024
import SequenceMachineLib.Triangle
import Tactics.Generated.keepers_merged_references
import Tactics.Generated.unfold_grind_references
import Tactics.Generated.window7_closers_references
import Tactics.common_recurrence
import Tactics.generating_function
import Tactics.unfold_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A031900: Lucky numbers with size of gaps equal to 18 (lower terms).

The programs for A031900, there is no canonical definition to state claims against.
-/

/-! ## A031900.P4212562312329922037

`A031901(1+n)-18`
-/

namespace A031900.P4212562312329922037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031901 (1 + n) - 18

end

end A031900.P4212562312329922037

/-! ## A031900.P18092062852315993632

`A269370(A031901(n+1))`
-/

namespace A031900.P18092062852315993632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269370 (A031901 (n + 1)).toNat

end

end A031900.P18092062852315993632

/-! ## A031900.P4150677003386802852

`A023460(A031901(n+1))`
-/

namespace A031900.P4150677003386802852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023460 (A031901 (n + 1)).toNat

end

end A031900.P4150677003386802852

/-!
# A031901: Lucky numbers with size of gaps equal to 18 (upper terms).

The programs for A031901, there is no canonical definition to state claims against.
-/

/-! ## A031901.P15473021607233234195

`A031900(1+n)+18`
-/

namespace A031901.P15473021607233234195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031900 (1 + n) + 18

end

end A031901.P15473021607233234195

/-! ## A031901.P1875574259975815068

`A269369(A031900(1+n))`
-/

namespace A031901.P1875574259975815068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269369 (A031900 (1 + n)).toNat

end

end A031901.P1875574259975815068

/-! ## A031901.P16808369246120189566

`A080693(A031900(1+n))`
-/

namespace A031901.P16808369246120189566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080693 (A031900 (1 + n)).toNat

end

end A031901.P16808369246120189566

/-!
# A031902: Lucky numbers with size of gaps equal to 20 (lower terms).

The programs for A031902, there is no canonical definition to state claims against.
-/

/-! ## A031902.P17318917104405444937

`A031903(1+n)-20`
-/

namespace A031902.P17318917104405444937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031903 (1 + n) - 20

end

end A031902.P17318917104405444937

/-! ## A031902.P529599469119677034

`A269370(A031903(n+1))`
-/

namespace A031902.P529599469119677034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269370 (A031903 (n + 1)).toNat

end

end A031902.P529599469119677034

/-! ## A031902.P4493374498835347459

`A023462(A031903(n+1))`
-/

namespace A031902.P4493374498835347459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023462 (A031903 (n + 1)).toNat

end

end A031902.P4493374498835347459

/-!
# A031903: Lucky numbers with size of gaps equal to 20 (upper terms).

The programs for A031903, there is no canonical definition to state claims against.
-/

/-! ## A031903.P2975716248998760681

`A031902(n+1)+20`
-/

namespace A031903.P2975716248998760681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031902 (n + 1) + 20

end

end A031903.P2975716248998760681

/-! ## A031903.P9972531341182997084

`A269369(A031902(1+n))`
-/

namespace A031903.P9972531341182997084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269369 (A031902 (1 + n)).toNat

end

end A031903.P9972531341182997084

/-!
# A031904: a(n) = prime(9*n - 4).

The programs for A031904, the canonical program `A031904.P15558944915908854016` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031904 has offset 1).

The definition of A031904 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(9*(n+1)-4)` (program `A031904.P15558944915908854016`, by `A031904.P15558944915908854016.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A031904.P15558944915908854016

`A000040(9*(n+1)-4)`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A031904

/-- `A000040(9*(n+1)-4)` -/
def P15558944915908854016.Spec : Prop :=
  ∀ n, P15558944915908854016.a n = A031904 (n + 1)

theorem P15558944915908854016.correct : P15558944915908854016.Spec := by
  intro n
  simp only [A031904, Nat.add_sub_cancel]

end A031904

/-! ## A031904.P117941464910861807

`A373789(9*(1+n))`
-/

namespace A031904.P117941464910861807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373789 (9 * (1 + n))

end

end A031904.P117941464910861807

namespace A031904

/-- `A373789(9*(1+n))` -/
def P117941464910861807.Spec : Prop :=
  ∀ n, P117941464910861807.a n = A031904 (n + 1)

end A031904

/-! ## A031904.P7925575988643720118

`A031369(2+3*n)`
-/

namespace A031904.P7925575988643720118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031369 (2 + 3 * n)

end

end A031904.P7925575988643720118

namespace A031904

/-- `A031369(2+3*n)` -/
def P7925575988643720118.Spec : Prop :=
  ∀ n, P7925575988643720118.a n = A031904 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P7925575988643720118.correct : P7925575988643720118.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031904] [A031904.P7925575988643720118.a, A031904.P15558944915908854016.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A031369, A031369.P7838803522888195590.a]

end A031904

/-! ## A031904.P6982631096224724363

`A001748(A017221(n))/3`
-/

namespace A031904.P6982631096224724363
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001748 (A017221 n).toNat : ℚ) / 3

end

end A031904.P6982631096224724363

namespace A031904

/-- `A001748(A017221(n))/3` -/
def P6982631096224724363.Spec : Prop :=
  ∀ n, P6982631096224724363.a n = (A031904 (n + 1) : ℚ)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P6982631096224724363.correct : P6982631096224724363.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031904] [A031904.P6982631096224724363.a, A031904.P15558944915908854016.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001748, A001748.P16019639290970068825.a, A017221, A017221.P17146920171309072654.a]

end A031904

/-! ## A031904.P5575920401304800131

`A157996(A022144(n)+n)`
-/

namespace A031904.P5575920401304800131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157996 (A022144 n + (n : ℤ)).toNat

end

end A031904.P5575920401304800131

namespace A031904

/-- `A157996(A022144(n)+n)` -/
def P5575920401304800131.Spec : Prop :=
  ∀ n, P5575920401304800131.a n = A031904 (n + 1)

end A031904

/-! ## A031904.P12954490556679673932

`A066050(9*(n+1))`
-/

namespace A031904.P12954490556679673932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066050 (9 * (n + 1))

end

end A031904.P12954490556679673932

namespace A031904

/-- `A066050(9*(n+1))` -/
def P12954490556679673932.Spec : Prop :=
  ∀ n, P12954490556679673932.a n = A031904 (n + 1)

end A031904

/-! ## A031904.P4340440432568757629

`A004139(3+9*n)`
-/

namespace A031904.P4340440432568757629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (3 + 9 * n)

end

end A031904.P4340440432568757629

namespace A031904

/-- `A004139(3+9*n)` -/
def P4340440432568757629.Spec : Prop :=
  ∀ n, P4340440432568757629.a n = A031904 (n + 1)

end A031904

/-! ## A031904.P17603119598371217364

`A008578(9*n+6)`
-/

namespace A031904.P17603119598371217364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (9 * n + 6)

end

end A031904.P17603119598371217364

namespace A031904

/-- `A008578(9*n+6)` -/
def P17603119598371217364.Spec : Prop :=
  ∀ n, P17603119598371217364.a n = A031904 (n + 1)

end A031904

/-! ## A031904.P12145175295587852986

`sqrt(A001248(9*n+5))`
-/

namespace A031904.P12145175295587852986
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A001248 (9 * n + 5) : ℝ)

end

end A031904.P12145175295587852986

namespace A031904

/-- `sqrt(A001248(9*n+5))` -/
def P12145175295587852986.Spec : Prop :=
  ∀ n, P12145175295587852986.a n = (A031904 (n + 1) : ℝ)

end A031904

/-! ## A031904.P8892565721429107731

`A215848(3*(3*n+1))`
-/

namespace A031904.P8892565721429107731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215848 (3 * (3 * n + 1))

end

end A031904.P8892565721429107731

namespace A031904

/-- `A215848(3*(3*n+1))` -/
def P8892565721429107731.Spec : Prop :=
  ∀ n, P8892565721429107731.a n = A031904 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P8892565721429107731.correct : P8892565721429107731.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031904] [A031904.P8892565721429107731.a, A031904.P15558944915908854016.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A215848, A215848.P17068717743202425727.a]

end A031904

/-! ## A031904.P3794503663137452910

`A006093(9*n+5)+1`
-/

namespace A031904.P3794503663137452910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (9 * n + 5) + 1

end

end A031904.P3794503663137452910

namespace A031904

/-- `A006093(9*n+5)+1` -/
def P3794503663137452910.Spec : Prop :=
  ∀ n, P3794503663137452910.a n = A031904 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3794503663137452910.correct : P3794503663137452910.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031904] [A031904.P3794503663137452910.a, A031904.P15558944915908854016.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006093, A006093.P2906174024863549003.a]

end A031904

/-! ## A031904.P16186295078305383753

`A008864(9*n+5)-1`
-/

namespace A031904.P16186295078305383753
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008864 (9 * n + 5) - 1

end

end A031904.P16186295078305383753

namespace A031904

/-- `A008864(9*n+5)-1` -/
def P16186295078305383753.Spec : Prop :=
  ∀ n, P16186295078305383753.a n = A031904 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16186295078305383753.correct : P16186295078305383753.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031904] [A031904.P16186295078305383753.a, A031904.P15558944915908854016.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A008864, A008864.P9177617808325052279.a]

end A031904

/-! ## A031904.P2278243829051839500

`A040976(9*n+5)+2`
-/

namespace A031904.P2278243829051839500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040976 (9 * n + 5) + 2

end

end A031904.P2278243829051839500

namespace A031904

/-- `A040976(9*n+5)+2` -/
def P2278243829051839500.Spec : Prop :=
  ∀ n, P2278243829051839500.a n = A031904 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2278243829051839500.correct : P2278243829051839500.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031904] [A031904.P2278243829051839500.a, A031904.P15558944915908854016.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A040976, A040976.P11599754272797435513.a]

end A031904

/-! ## A031904.P2537651202562318911

`p?[lcm(dr(n), A000040(n+4))]`
-/

namespace A031904.P2537651202562318911
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (SequenceMachineLib.digitalRoot (n : ℤ) : ℤ) (A000040 (n + 4))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A031904.P2537651202562318911

namespace A031904

/-- `p?[lcm(dr(n), A000040(n+4))]` -/
def P2537651202562318911.Spec : Prop :=
  ∀ n, (P2537651202562318911.a n : ℤ) = A031904 (n + 1)

end A031904

/-! ## A031904.P12615861102855346741

`A065091(3*(3*n+1)+1)`
-/

namespace A031904.P12615861102855346741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (3 * (3 * n + 1) + 1)

end

end A031904.P12615861102855346741

namespace A031904

/-- `A065091(3*(3*n+1)+1)` -/
def P12615861102855346741.Spec : Prop :=
  ∀ n, P12615861102855346741.a n = A031904 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P12615861102855346741.correct : P12615861102855346741.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031904] [A031904.P12615861102855346741.a, A031904.P15558944915908854016.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A065091, A065091.P6971844946592549357.a]

end A031904

/-! ## A031904.P14189941497494079094

`A158611(2*n+7*(n+1))`
-/

namespace A031904.P14189941497494079094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (2 * n + 7 * (n + 1))

end

end A031904.P14189941497494079094

namespace A031904

/-- `A158611(2*n+7*(n+1))` -/
def P14189941497494079094.Spec : Prop :=
  ∀ n, P14189941497494079094.a n = A031904 (n + 1)

end A031904

/-! ## A031904.P3372546996208657501

`record[A000040(n+5)/dr(n+1)]`
-/

namespace A031904.P3372546996208657501
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000040 (n + 5) : ℚ) / (SequenceMachineLib.digitalRoot (n + 1 : ℤ) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A031904.P3372546996208657501

namespace A031904

/-- `record[A000040(n+5)/dr(n+1)]` -/
def P3372546996208657501.Spec : Prop :=
  ∀ n, P3372546996208657501.a n = (A031904 (n + 1) : ℚ)

end A031904

/-! ## A031904.P6173089134373617261

`p?[gcd(dr(n+1)%5, A000040(n+1))]`
-/

namespace A031904.P6173089134373617261
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((SequenceMachineLib.digitalRoot (n + 1 : ℤ) % 5 : ℕ) : ℤ) (A000040 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A031904.P6173089134373617261

namespace A031904

/-- `p?[gcd(dr(n+1)%5, A000040(n+1))]` -/
def P6173089134373617261.Spec : Prop :=
  ∀ n, (P6173089134373617261.a n : ℤ) = A031904 (n + 1)

end A031904

/-! ## A031904.P9369754811894658789

`A045319(A017209(n))`
-/

namespace A031904.P9369754811894658789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (A017209 n).toNat

end

end A031904.P9369754811894658789

namespace A031904

/-- `A045319(A017209(n))` -/
def P9369754811894658789.Spec : Prop :=
  ∀ n, P9369754811894658789.a n = A031904 (n + 1)

end A031904

/-! ## A031904.P3912143361072817647

`A046022(A017245(n))`
-/

namespace A031904.P3912143361072817647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046022 (A017245 n).toNat

end

end A031904.P3912143361072817647

namespace A031904

/-- `A046022(A017245(n))` -/
def P3912143361072817647.Spec : Prop :=
  ∀ n, P3912143361072817647.a n = A031904 (n + 1)

end A031904

/-!
# A031905: a(n) = prime(10*n - 4).

The programs for A031905, the canonical program `A031905.P12861109821750205018` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031905 has offset 1).

The definition of A031905 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(10*(n+1)-4)` (program `A031905.P12861109821750205018`, by `A031905.P12861109821750205018.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A031905.P12861109821750205018

`A000040(10*(n+1)-4)`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A031905

/-- `A000040(10*(n+1)-4)` -/
def P12861109821750205018.Spec : Prop :=
  ∀ n, P12861109821750205018.a n = A031905 (n + 1)

theorem P12861109821750205018.correct : P12861109821750205018.Spec := by
  intro n
  simp only [A031905, Nat.add_sub_cancel]

end A031905

/-! ## A031905.P3733863800645230479

`A031392(2*(1+n))`
-/

namespace A031905.P3733863800645230479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031392 (2 * (1 + n))

end

end A031905.P3733863800645230479

namespace A031905

/-- `A031392(2*(1+n))` -/
def P3733863800645230479.Spec : Prop :=
  ∀ n, P3733863800645230479.a n = A031905 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P3733863800645230479.correct : P3733863800645230479.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031905] [A031905.P3733863800645230479.a, A031905.P12861109821750205018.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A031392, A031392.P3082985098239291939.a]

end A031905

/-! ## A031905.P4942204123234952362

`A373789(10*(1+n))`
-/

namespace A031905.P4942204123234952362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373789 (10 * (1 + n))

end

end A031905.P4942204123234952362

namespace A031905

/-- `A373789(10*(1+n))` -/
def P4942204123234952362.Spec : Prop :=
  ∀ n, P4942204123234952362.a n = A031905 (n + 1)

end A031905

/-! ## A031905.P7500648282490155142

`A031215(3+5*n)`
-/

namespace A031905.P7500648282490155142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031215 (3 + 5 * n)

end

end A031905.P7500648282490155142

namespace A031905

/-- `A031215(3+5*n)` -/
def P7500648282490155142.Spec : Prop :=
  ∀ n, P7500648282490155142.a n = A031905 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P7500648282490155142.correct : P7500648282490155142.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031905] [A031905.P7500648282490155142.a, A031905.P12861109821750205018.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A031215, A031215.P2952175553723239727.a]

end A031905

/-! ## A031905.P7609854308938686632

`A001748(10*n+6)/3`
-/

namespace A031905.P7609854308938686632
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001748 (10 * n + 6) : ℚ) / 3

end

end A031905.P7609854308938686632

namespace A031905

/-- `A001748(10*n+6)/3` -/
def P7609854308938686632.Spec : Prop :=
  ∀ n, P7609854308938686632.a n = (A031905 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7609854308938686632.correct : P7609854308938686632.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031905] [A031905.P7609854308938686632.a, A031905.P12861109821750205018.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001748, A001748.P16019639290970068825.a]

end A031905

/-! ## A031905.P2243617595685410532

`∩[A031215(n+1), A031392(n+1)]`
-/

namespace A031905.P2243617595685410532
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031215 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031392 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031905.P2243617595685410532

namespace A031905

/-- `∩[A031215(n+1), A031392(n+1)]` -/
def P2243617595685410532.Spec : Prop :=
  ∀ n, (P2243617595685410532.a n : ℤ) = A031905 (n + 1)

end A031905

/-! ## A031905.P9445535131723043731

`∩[A031392(n+1), A066207(n+1)]`
-/

namespace A031905.P9445535131723043731
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031392 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066207 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031905.P9445535131723043731

namespace A031905

/-- `∩[A031392(n+1), A066207(n+1)]` -/
def P9445535131723043731.Spec : Prop :=
  ∀ n, (P9445535131723043731.a n : ℤ) = A031905 (n + 1)

end A031905

/-! ## A031905.P13775526658613538597

`A066050(10*(n+1))`
-/

namespace A031905.P13775526658613538597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066050 (10 * (n + 1))

end

end A031905.P13775526658613538597

namespace A031905

/-- `A066050(10*(n+1))` -/
def P13775526658613538597.Spec : Prop :=
  ∀ n, P13775526658613538597.a n = A031905 (n + 1)

end A031905

/-! ## A031905.P4867830435366088443

`A004139(10*n+4)`
-/

namespace A031905.P4867830435366088443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (10 * n + 4)

end

end A031905.P4867830435366088443

namespace A031905

/-- `A004139(10*n+4)` -/
def P4867830435366088443.Spec : Prop :=
  ∀ n, P4867830435366088443.a n = A031905 (n + 1)

end A031905

/-! ## A031905.P18020715353088261275

`A045344(10*n+5)`
-/

namespace A031905.P18020715353088261275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (10 * n + 5)

end

end A031905.P18020715353088261275

namespace A031905

/-- `A045344(10*n+5)` -/
def P18020715353088261275.Spec : Prop :=
  ∀ n, P18020715353088261275.a n = A031905 (n + 1)

end A031905

/-! ## A031905.P9974992753700486604

`A065091(5+10*n)`
-/

namespace A031905.P9974992753700486604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (5 + 10 * n)

end

end A031905.P9974992753700486604

namespace A031905

/-- `A065091(5+10*n)` -/
def P9974992753700486604.Spec : Prop :=
  ∀ n, P9974992753700486604.a n = A031905 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P9974992753700486604.correct : P9974992753700486604.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031905] [A031905.P9974992753700486604.a, A031905.P12861109821750205018.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A065091, A065091.P6971844946592549357.a]

end A031905

/-! ## A031905.P4136032953121131044

`A008578(7+10*n)`
-/

namespace A031905.P4136032953121131044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (7 + 10 * n)

end

end A031905.P4136032953121131044

namespace A031905

/-- `A008578(7+10*n)` -/
def P4136032953121131044.Spec : Prop :=
  ∀ n, P4136032953121131044.a n = A031905 (n + 1)

end A031905

/-! ## A031905.P4623811318557102309

`A046022(10*n+8)`
-/

namespace A031905.P4623811318557102309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046022 (10 * n + 8)

end

end A031905.P4623811318557102309

namespace A031905

/-- `A046022(10*n+8)` -/
def P4623811318557102309.Spec : Prop :=
  ∀ n, P4623811318557102309.a n = A031905 (n + 1)

end A031905

/-! ## A031905.P15463664630716209002

`A045319(5*(2*n+1))`
-/

namespace A031905.P15463664630716209002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (5 * (2 * n + 1))

end

end A031905.P15463664630716209002

namespace A031905

/-- `A045319(5*(2*n+1))` -/
def P15463664630716209002.Spec : Prop :=
  ∀ n, P15463664630716209002.a n = A031905 (n + 1)

end A031905

/-! ## A031905.P14178236376813183010

`A140475(5*(2*n+1))`
-/

namespace A031905.P14178236376813183010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140475 (5 * (2 * n + 1))

end

end A031905.P14178236376813183010

namespace A031905

/-- `A140475(5*(2*n+1))` -/
def P14178236376813183010.Spec : Prop :=
  ∀ n, P14178236376813183010.a n = A031905 (n + 1)

end A031905

/-! ## A031905.P17521899787445831915

`A181901(5*(2*n+1))`
-/

namespace A031905.P17521899787445831915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181901 (5 * (2 * n + 1))

end

end A031905.P17521899787445831915

namespace A031905

/-- `A181901(5*(2*n+1))` -/
def P17521899787445831915.Spec : Prop :=
  ∀ n, P17521899787445831915.a n = A031905 (n + 1)

end A031905

/-! ## A031905.P590978842428182839

`A387959(5*(2*n+1))`
-/

namespace A031905.P590978842428182839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387959 (5 * (2 * n + 1))

end

end A031905.P590978842428182839

namespace A031905

/-- `A387959(5*(2*n+1))` -/
def P590978842428182839.Spec : Prop :=
  ∀ n, P590978842428182839.a n = A031905 (n + 1)

end A031905

/-! ## A031905.P2439387527315129634

`A006093(10*n+6)+1`
-/

namespace A031905.P2439387527315129634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (10 * n + 6) + 1

end

end A031905.P2439387527315129634

namespace A031905

/-- `A006093(10*n+6)+1` -/
def P2439387527315129634.Spec : Prop :=
  ∀ n, P2439387527315129634.a n = A031905 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2439387527315129634.correct : P2439387527315129634.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031905] [A031905.P2439387527315129634.a, A031905.P12861109821750205018.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006093, A006093.P2906174024863549003.a]

end A031905

/-! ## A031905.P112863235946781416

`A008864(10*n+6)-1`
-/

namespace A031905.P112863235946781416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008864 (10 * n + 6) - 1

end

end A031905.P112863235946781416

namespace A031905

/-- `A008864(10*n+6)-1` -/
def P112863235946781416.Spec : Prop :=
  ∀ n, P112863235946781416.a n = A031905 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P112863235946781416.correct : P112863235946781416.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031905] [A031905.P112863235946781416.a, A031905.P12861109821750205018.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A008864, A008864.P9177617808325052279.a]

end A031905

/-! ## A031905.P14565441091661159225

`p?[gcd(n²%10, A000040(n+6))]`
-/

namespace A031905.P14565441091661159225
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((n ^ 2 % 10 : ℕ) : ℤ) (A000040 (n + 6))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A031905.P14565441091661159225

namespace A031905

/-- `p?[gcd(n²%10, A000040(n+6))]` -/
def P14565441091661159225.Spec : Prop :=
  ∀ n, (P14565441091661159225.a n : ℤ) = A031905 (n + 1)

end A031905

/-!
# A031906: a(n) = prime(6*n - 5).

The programs for A031906, the canonical program `A031906.P5058431447638058431` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031906 has offset 1).

The definition of A031906 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(6*n+1)` (program `A031906.P5058431447638058431`, by `A031906.P5058431447638058431.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A031906.P5058431447638058431

`A000040(6*n+1)`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A031906

/-- `A000040(6*n+1)` -/
def P5058431447638058431.Spec : Prop :=
  ∀ n, P5058431447638058431.a n = A031906 (n + 1)

theorem P5058431447638058431.correct : P5058431447638058431.Spec := by
  intro n
  simp only [A031906, Nat.add_sub_cancel]

end A031906

/-! ## A031906.P2084208993616836124

`A000040(6*(n+1)-5)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A031906.P2084208993616836124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (6 * (n + 1) - 5)

end

end A031906.P2084208993616836124

namespace A031906

/-- `A000040(6*(n+1)-5)` -/
def P2084208993616836124.Spec : Prop :=
  ∀ n, P2084208993616836124.a n = A031906 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2084208993616836124.correct : P2084208993616836124.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031906] [A031906.P2084208993616836124.a, A031906.P5058431447638058431.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a]

end A031906

/-! ## A031906.P1952359557130741548

`A031377(Δ[n²])`
-/

namespace A031906.P1952359557130741548
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031377 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A031906.P1952359557130741548

namespace A031906

/-- `A031377(Δ[n²])` -/
def P1952359557130741548.Spec : Prop :=
  ∀ n, P1952359557130741548.a n = A031906 (n + 1)

end A031906

/-! ## A031906.P6719470414596393036

`A091735(Δ[n²])`
-/

namespace A031906.P6719470414596393036
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091735 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A031906.P6719470414596393036

namespace A031906

/-- `A091735(Δ[n²])` -/
def P6719470414596393036.Spec : Prop :=
  ∀ n, P6719470414596393036.a n = A031906 (n + 1)

end A031906

/-! ## A031906.P11581354376858328713

`∩[A031377(n+1), A091735(n+1)]`
-/

namespace A031906.P11581354376858328713
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031377 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091735 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031906.P11581354376858328713

namespace A031906

/-- `∩[A031377(n+1), A091735(n+1)]` -/
def P11581354376858328713.Spec : Prop :=
  ∀ n, (P11581354376858328713.a n : ℤ) = A031906 (n + 1)

end A031906

/-! ## A031906.P15632570685969832587

`A031368(1+3*n)`
-/

namespace A031906.P15632570685969832587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031368 (1 + 3 * n)

end

end A031906.P15632570685969832587

namespace A031906

/-- `A031368(1+3*n)` -/
def P15632570685969832587.Spec : Prop :=
  ∀ n, P15632570685969832587.a n = A031906 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15632570685969832587.correct : P15632570685969832587.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031906] [A031906.P15632570685969832587.a, A031906.P5058431447638058431.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A031368, A031368.P13740709942306963407.a]

end A031906

/-! ## A031906.P2658859728920757244

`A001748(6*n+1)/3`
-/

namespace A031906.P2658859728920757244
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001748 (6 * n + 1) : ℚ) / 3

end

end A031906.P2658859728920757244

namespace A031906

/-- `A001748(6*n+1)/3` -/
def P2658859728920757244.Spec : Prop :=
  ∀ n, P2658859728920757244.a n = (A031906 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P2658859728920757244.correct : P2658859728920757244.Spec := by
  sequence_tactic Tactics.unfold_references [A031906] [A031906.P2658859728920757244.a, A031906.P5058431447638058431.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001748, A001748.P16019639290970068825.a] {features := []}

end A031906

/-! ## A031906.P3993034453992907898

`A001749(6*n+1)/4`
-/

namespace A031906.P3993034453992907898
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001749 (6 * n + 1) : ℚ) / 4

end

end A031906.P3993034453992907898

namespace A031906

/-- `A001749(6*n+1)/4` -/
def P3993034453992907898.Spec : Prop :=
  ∀ n, P3993034453992907898.a n = (A031906 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P3993034453992907898.correct : P3993034453992907898.Spec := by
  sequence_tactic Tactics.unfold_references [A031906] [A031906.P3993034453992907898.a, A031906.P5058431447638058431.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001749, A001749.P16106244962881767471.a] {features := []}

end A031906

/-! ## A031906.P16394512267440527033

`∩[A031368(n+1), A031377(n+1)]`
-/

namespace A031906.P16394512267440527033
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031368 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031377 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031906.P16394512267440527033

namespace A031906

/-- `∩[A031368(n+1), A031377(n+1)]` -/
def P16394512267440527033.Spec : Prop :=
  ∀ n, (P16394512267440527033.a n : ℤ) = A031906 (n + 1)

end A031906

/-! ## A031906.P1770198765685023219

`∩[A031377(n+1), A324812(n+1)]`
-/

namespace A031906.P1770198765685023219
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031377 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324812 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031906.P1770198765685023219

namespace A031906

/-- `∩[A031377(n+1), A324812(n+1)]` -/
def P1770198765685023219.Spec : Prop :=
  ∀ n, (P1770198765685023219.a n : ℤ) = A031906 (n + 1)

end A031906

/-! ## A031906.P10399222379253080637

`∩[A031377(n+1), A352143(n+1)]`
-/

namespace A031906.P10399222379253080637
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031377 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352143 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031906.P10399222379253080637

namespace A031906

/-- `∩[A031377(n+1), A352143(n+1)]` -/
def P10399222379253080637.Spec : Prop :=
  ∀ n, (P10399222379253080637.a n : ℤ) = A031906 (n + 1)

end A031906

/-! ## A031906.P16147105741827373182

`A008578(6*n+2)`
-/

namespace A031906.P16147105741827373182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (6 * n + 2)

end

end A031906.P16147105741827373182

namespace A031906

/-- `A008578(6*n+2)` -/
def P16147105741827373182.Spec : Prop :=
  ∀ n, P16147105741827373182.a n = A031906 (n + 1)

end A031906

/-! ## A031906.P3635212529745243775

`A158611(6*n+3)`
-/

namespace A031906.P3635212529745243775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (6 * n + 3)

end

end A031906.P3635212529745243775

namespace A031906

/-- `A158611(6*n+3)` -/
def P3635212529745243775.Spec : Prop :=
  ∀ n, P3635212529745243775.a n = A031906 (n + 1)

end A031906

/-! ## A031906.P1977702015144747329

`A335402(6*n+3)`
-/

namespace A031906.P1977702015144747329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335402 (6 * n + 3)

end

end A031906.P1977702015144747329

namespace A031906

/-- `A335402(6*n+3)` -/
def P1977702015144747329.Spec : Prop :=
  ∀ n, P1977702015144747329.a n = A031906 (n + 1)

end A031906

/-! ## A031906.P14593496600147491605

`A045319(A008458(n))`
-/

namespace A031906.P14593496600147491605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (A008458 n).toNat

end

end A031906.P14593496600147491605

namespace A031906

/-- `A045319(A008458(n))` -/
def P14593496600147491605.Spec : Prop :=
  ∀ n, P14593496600147491605.a n = A031906 (n + 1)

end A031906

/-! ## A031906.P10507193812402180189

`A213642(A271114(n))`
-/

namespace A031906.P10507193812402180189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213642 (A271114 n).toNat

end

end A031906.P10507193812402180189

namespace A031906

/-- `A213642(A271114(n))` -/
def P10507193812402180189.Spec : Prop :=
  ∀ n, P10507193812402180189.a n = A031906 (n + 1)

end A031906

/-! ## A031906.P9846664353843573345

`record[A000040(A176672(n))]`
-/

namespace A031906.P9846664353843573345
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A176672 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A031906.P9846664353843573345

namespace A031906

/-- `record[A000040(A176672(n))]` -/
def P9846664353843573345.Spec : Prop :=
  ∀ n, P9846664353843573345.a n = A031906 (n + 1)

end A031906

/-! ## A031906.P7781014949060655795

`A182986(A008588(n)+2)`
-/

namespace A031906.P7781014949060655795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (A008588 n + 2).toNat

end

end A031906.P7781014949060655795

namespace A031906

/-- `A182986(A008588(n)+2)` -/
def P7781014949060655795.Spec : Prop :=
  ∀ n, P7781014949060655795.a n = A031906 (n + 1)

end A031906

/-! ## A031906.P628732476016610273

`A173135(A101328(n+2))`
-/

namespace A031906.P628732476016610273
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173135 (A101328 (n + 2)).toNat

end

end A031906.P628732476016610273

namespace A031906

/-- `A173135(A101328(n+2))` -/
def P628732476016610273.Spec : Prop :=
  ∀ n, P628732476016610273.a n = A031906 (n + 1)

end A031906

/-! ## A031906.P5864811676682324820

`A040976(A165355(2*n))+2`
-/

namespace A031906.P5864811676682324820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040976 (A165355 (2 * n)).toNat + 2

end

end A031906.P5864811676682324820

namespace A031906

/-- `A040976(A165355(2*n))+2` -/
def P5864811676682324820.Spec : Prop :=
  ∀ n, P5864811676682324820.a n = A031906 (n + 1)

end A031906

/-!
# A031907: a(n) = prime(7*n - 5).

The programs for A031907, the canonical program `A031907.P13278728455576292085` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031907 has offset 1).

The definition of A031907 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(7*(n+1)-5)` (program `A031907.P13278728455576292085`, by `A031907.P13278728455576292085.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A031907.P13278728455576292085

`A000040(7*(n+1)-5)`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A031907

/-- `A000040(7*(n+1)-5)` -/
def P13278728455576292085.Spec : Prop :=
  ∀ n, P13278728455576292085.a n = A031907 (n + 1)

theorem P13278728455576292085.correct : P13278728455576292085.Spec := by
  intro n
  simp only [A031907, Nat.add_sub_cancel]

end A031907

/-! ## A031907.P8365499788396387599

`A001748(7*n+2)/3`
-/

namespace A031907.P8365499788396387599
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001748 (7 * n + 2) : ℚ) / 3

end

end A031907.P8365499788396387599

namespace A031907

/-- `A001748(7*n+2)/3` -/
def P8365499788396387599.Spec : Prop :=
  ∀ n, P8365499788396387599.a n = (A031907 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8365499788396387599.correct : P8365499788396387599.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031907] [A031907.P8365499788396387599.a, A031907.P13278728455576292085.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001748, A001748.P16019639290970068825.a]

end A031907

/-! ## A031907.P8159808508254945843

`A065091(1+7*n)`
-/

namespace A031907.P8159808508254945843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (1 + 7 * n)

end

end A031907.P8159808508254945843

namespace A031907

/-- `A065091(1+7*n)` -/
def P8159808508254945843.Spec : Prop :=
  ∀ n, P8159808508254945843.a n = A031907 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8159808508254945843.correct : P8159808508254945843.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031907] [A031907.P8159808508254945843.a, A031907.P13278728455576292085.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A065091, A065091.P6971844946592549357.a]

end A031907

/-! ## A031907.P3642137891393280178

`A006005(2+7*n)`
-/

namespace A031907.P3642137891393280178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (2 + 7 * n)

end

end A031907.P3642137891393280178

namespace A031907

/-- `A006005(2+7*n)` -/
def P3642137891393280178.Spec : Prop :=
  ∀ n, P3642137891393280178.a n = A031907 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P3642137891393280178.correct : P3642137891393280178.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031907] [A031907.P3642137891393280178.a, A031907.P13278728455576292085.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006005, A006005.P1228063357782503489.a, A000007, A000007.P6599383543502402472.a]

end A031907

/-! ## A031907.P14937180573701190508

`A161847(2+7*n)`
-/

namespace A031907.P14937180573701190508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161847 (2 + 7 * n)

end

end A031907.P14937180573701190508

namespace A031907

/-- `A161847(2+7*n)` -/
def P14937180573701190508.Spec : Prop :=
  ∀ n, P14937180573701190508.a n = A031907 (n + 1)

end A031907

/-! ## A031907.P12871461038714032565

`A008578(3+7*n)`
-/

namespace A031907.P12871461038714032565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (3 + 7 * n)

end

end A031907.P12871461038714032565

namespace A031907

/-- `A008578(3+7*n)` -/
def P12871461038714032565.Spec : Prop :=
  ∀ n, P12871461038714032565.a n = A031907 (n + 1)

end A031907

/-! ## A031907.P2800172210661337166

`A182986(3+7*n)`
-/

namespace A031907.P2800172210661337166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (3 + 7 * n)

end

end A031907.P2800172210661337166

namespace A031907

/-- `A182986(3+7*n)` -/
def P2800172210661337166.Spec : Prop :=
  ∀ n, P2800172210661337166.a n = A031907 (n + 1)

end A031907

/-! ## A031907.P15046114793789572229

`A040976(7*n+2)+2`
-/

namespace A031907.P15046114793789572229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040976 (7 * n + 2) + 2

end

end A031907.P15046114793789572229

namespace A031907

/-- `A040976(7*n+2)+2` -/
def P15046114793789572229.Spec : Prop :=
  ∀ n, P15046114793789572229.a n = A031907 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15046114793789572229.correct : P15046114793789572229.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031907] [A031907.P15046114793789572229.a, A031907.P13278728455576292085.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A040976, A040976.P11599754272797435513.a]

end A031907

/-! ## A031907.P9243837411630834409

`A158611(6*n+4+n)`
-/

namespace A031907.P9243837411630834409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (6 * n + 4 + n)

end

end A031907.P9243837411630834409

namespace A031907

/-- `A158611(6*n+4+n)` -/
def P9243837411630834409.Spec : Prop :=
  ∀ n, P9243837411630834409.a n = A031907 (n + 1)

end A031907

/-! ## A031907.P10537390927073391360

`p?[lcm(n%7, A000040(n+1))]`
-/

namespace A031907.P10537390927073391360
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm ((n % 7 : ℕ) : ℤ) (A000040 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A031907.P10537390927073391360

namespace A031907

/-- `p?[lcm(n%7, A000040(n+1))]` -/
def P10537390927073391360.Spec : Prop :=
  ∀ n, (P10537390927073391360.a n : ℤ) = A031907 (n + 1)

end A031907

/-! ## A031907.P15312256662622767649

`p?[gcd(n²%7, A000040(n+2))]`
-/

namespace A031907.P15312256662622767649
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((n ^ 2 % 7 : ℕ) : ℤ) (A000040 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A031907.P15312256662622767649

namespace A031907

/-- `p?[gcd(n²%7, A000040(n+2))]` -/
def P15312256662622767649.Spec : Prop :=
  ∀ n, (P15312256662622767649.a n : ℤ) = A031907 (n + 1)

end A031907

/-! ## A031907.P17241231472551113764

`record[A000040(gcd(7, 1-n)+n+1)]`
-/

namespace A031907.P17241231472551113764
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (Int.gcd 7 (1 - (n : ℤ)) + (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A031907.P17241231472551113764

namespace A031907

/-- `record[A000040(gcd(7, 1-n)+n+1)]` -/
def P17241231472551113764.Spec : Prop :=
  ∀ n, P17241231472551113764.a n = A031907 (n + 1)

end A031907

/-! ## A031907.P1410868664089345494

`A004139(A008458(n)+n)`
-/

namespace A031907.P1410868664089345494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (A008458 n + (n : ℤ)).toNat

end

end A031907.P1410868664089345494

namespace A031907

/-- `A004139(A008458(n)+n)` -/
def P1410868664089345494.Spec : Prop :=
  ∀ n, P1410868664089345494.a n = A031907 (n + 1)

end A031907

/-! ## A031907.P9152975721196337461

`A045319(A271114(n)+n)`
-/

namespace A031907.P9152975721196337461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (A271114 n + (n : ℤ)).toNat

end

end A031907.P9152975721196337461

namespace A031907

/-- `A045319(A271114(n)+n)` -/
def P9152975721196337461.Spec : Prop :=
  ∀ n, P9152975721196337461.a n = A031907 (n + 1)

end A031907

/-! ## A031907.P3648837692524935426

`A046022(A281813(n)-n)`
-/

namespace A031907.P3648837692524935426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046022 (A281813 n - (n : ℤ)).toNat

end

end A031907.P3648837692524935426

namespace A031907

/-- `A046022(A281813(n)-n)` -/
def P3648837692524935426.Spec : Prop :=
  ∀ n, P3648837692524935426.a n = A031907 (n + 1)

end A031907

/-! ## A031907.P1236503101363471405

`A116570(A131877(n))`
-/

namespace A031907.P1236503101363471405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116570 (A131877 n).toNat

end

end A031907.P1236503101363471405

namespace A031907

/-- `A116570(A131877(n))` -/
def P1236503101363471405.Spec : Prop :=
  ∀ n, P1236503101363471405.a n = A031907 (n + 1)

end A031907

/-! ## A031907.P9182187567622040773

`A082500(A063120(n+1))`
-/

namespace A031907.P9182187567622040773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082500 (A063120 (n + 1)).toNat

end

end A031907.P9182187567622040773

namespace A031907

/-- `A082500(A063120(n+1))` -/
def P9182187567622040773.Spec : Prop :=
  ∀ n, P9182187567622040773.a n = A031907 (n + 1)

end A031907

/-! ## A031907.P16977233504097460434

`A322863(A031911(n+1))`
-/

namespace A031907.P16977233504097460434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322863 (A031911 (n + 1)).toNat

end

end A031907.P16977233504097460434

namespace A031907

/-- `A322863(A031911(n+1))` -/
def P16977233504097460434.Spec : Prop :=
  ∀ n, P16977233504097460434.a n = A031907 (n + 1)

end A031907

/-! ## A031907.P6570997214544862972

`A003961(A031911(n+1))`
-/

namespace A031907.P6570997214544862972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003961 (A031911 (n + 1)).toNat

end

end A031907.P6570997214544862972

namespace A031907

/-- `A003961(A031911(n+1))` -/
def P6570997214544862972.Spec : Prop :=
  ∀ n, P6570997214544862972.a n = A031907 (n + 1)

end A031907

/-! ## A031907.P348291451496506929

`A033302(A031388(n+1))`
-/

namespace A031907.P348291451496506929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033302 (A031388 (n + 1)).toNat

end

end A031907.P348291451496506929

namespace A031907

/-- `A033302(A031388(n+1))` -/
def P348291451496506929.Spec : Prop :=
  ∀ n, P348291451496506929.a n = A031907 (n + 1)

end A031907

/-!
# A031908: a(n) = prime(8*n - 5).

The programs for A031908, the canonical program `A031908.P8543425419070121846` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031908 has offset 1).

The definition of A031908 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(8*(n+1)-5)` (program `A031908.P8543425419070121846`, by `A031908.P8543425419070121846.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A031908.P8543425419070121846

`A000040(8*(n+1)-5)`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A031908

/-- `A000040(8*(n+1)-5)` -/
def P8543425419070121846.Spec : Prop :=
  ∀ n, P8543425419070121846.a n = A031908 (n + 1)

theorem P8543425419070121846.correct : P8543425419070121846.Spec := by
  intro n
  simp only [A031908, Nat.add_sub_cancel]

end A031908

/-! ## A031908.P13070959978911551669

`A031370(Δ[n²])`
-/

namespace A031908.P13070959978911551669
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031370 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A031908.P13070959978911551669

namespace A031908

/-- `A031370(Δ[n²])` -/
def P13070959978911551669.Spec : Prop :=
  ∀ n, P13070959978911551669.a n = A031908 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P13070959978911551669.correct : P13070959978911551669.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031908] [A031908.P13070959978911551669.f1, A031908.P13070959978911551669.a, A031908.P8543425419070121846.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A031370, A031370.P11220492069330290192.a]

end A031908

/-! ## A031908.P7272632156864401895

`A060192(4*n+1)`
-/

namespace A031908.P7272632156864401895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060192 (4 * n + 1)

end

end A031908.P7272632156864401895

namespace A031908

/-- `A060192(4*n+1)` -/
def P7272632156864401895.Spec : Prop :=
  ∀ n, P7272632156864401895.a n = A031908 (n + 1)

end A031908

/-! ## A031908.P11160384793299210481

`A031368(2+4*n)`
-/

namespace A031908.P11160384793299210481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031368 (2 + 4 * n)

end

end A031908.P11160384793299210481

namespace A031908

/-- `A031368(2+4*n)` -/
def P11160384793299210481.Spec : Prop :=
  ∀ n, P11160384793299210481.a n = A031908 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P11160384793299210481.correct : P11160384793299210481.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031908] [A031908.P11160384793299210481.a, A031908.P8543425419070121846.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A031368, A031368.P13740709942306963407.a]

end A031908

/-! ## A031908.P5150140869770668674

`A055670(A017101(n))-1`
-/

namespace A031908.P5150140869770668674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055670 (A017101 n).toNat - 1

end

end A031908.P5150140869770668674

namespace A031908

/-- `A055670(A017101(n))-1` -/
def P5150140869770668674.Spec : Prop :=
  ∀ n, P5150140869770668674.a n = A031908 (n + 1)

end A031908

/-! ## A031908.P13917276533141657057

`A108719(A022144(n))`
-/

namespace A031908.P13917276533141657057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108719 (A022144 n).toNat

end

end A031908.P13917276533141657057

namespace A031908

/-- `A108719(A022144(n))` -/
def P13917276533141657057.Spec : Prop :=
  ∀ n, P13917276533141657057.a n = A031908 (n + 1)

end A031908

/-! ## A031908.P11002751882303002244

`A215848(1+8*n)`
-/

namespace A031908.P11002751882303002244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215848 (1 + 8 * n)

end

end A031908.P11002751882303002244

namespace A031908

/-- `A215848(1+8*n)` -/
def P11002751882303002244.Spec : Prop :=
  ∀ n, P11002751882303002244.a n = A031908 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11002751882303002244.correct : P11002751882303002244.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031908] [A031908.P11002751882303002244.a, A031908.P8543425419070121846.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A215848, A215848.P17068717743202425727.a]

end A031908

/-! ## A031908.P16496924587301893476

`A045344(2+8*n)`
-/

namespace A031908.P16496924587301893476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (2 + 8 * n)

end

end A031908.P16496924587301893476

namespace A031908

/-- `A045344(2+8*n)` -/
def P16496924587301893476.Spec : Prop :=
  ∀ n, P16496924587301893476.a n = A031908 (n + 1)

end A031908

/-! ## A031908.P6691380548614908961

`A065091(2+8*n)`
-/

namespace A031908.P6691380548614908961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (2 + 8 * n)

end

end A031908.P6691380548614908961

namespace A031908

/-- `A065091(2+8*n)` -/
def P6691380548614908961.Spec : Prop :=
  ∀ n, P6691380548614908961.a n = A031908 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P6691380548614908961.correct : P6691380548614908961.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031908] [A031908.P6691380548614908961.a, A031908.P8543425419070121846.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A065091, A065091.P6971844946592549357.a]

end A031908

/-! ## A031908.P17773663565629711411

`A008578(8*n+4)`
-/

namespace A031908.P17773663565629711411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (8 * n + 4)

end

end A031908.P17773663565629711411

namespace A031908

/-- `A008578(8*n+4)` -/
def P17773663565629711411.Spec : Prop :=
  ∀ n, P17773663565629711411.a n = A031908 (n + 1)

end A031908

/-! ## A031908.P13439426193061101209

`A171525(8*n+4)`
-/

namespace A031908.P13439426193061101209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171525 (8 * n + 4)

end

end A031908.P13439426193061101209

namespace A031908

/-- `A171525(8*n+4)` -/
def P13439426193061101209.Spec : Prop :=
  ∀ n, P13439426193061101209.a n = A031908 (n + 1)

end A031908

/-! ## A031908.P5001349590907029988

`A175787(8*n+4)`
-/

namespace A031908.P5001349590907029988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175787 (8 * n + 4)

end

end A031908.P5001349590907029988

namespace A031908

/-- `A175787(8*n+4)` -/
def P5001349590907029988.Spec : Prop :=
  ∀ n, P5001349590907029988.a n = A031908 (n + 1)

end A031908

/-! ## A031908.P6480529076158976736

`A182986(8*n+4)`
-/

namespace A031908.P6480529076158976736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (8 * n + 4)

end

end A031908.P6480529076158976736

namespace A031908

/-- `A182986(8*n+4)` -/
def P6480529076158976736.Spec : Prop :=
  ∀ n, P6480529076158976736.a n = A031908 (n + 1)

end A031908

/-! ## A031908.P7878011161496040588

`A008864(8*n+3)-1`
-/

namespace A031908.P7878011161496040588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008864 (8 * n + 3) - 1

end

end A031908.P7878011161496040588

namespace A031908

/-- `A008864(8*n+3)-1` -/
def P7878011161496040588.Spec : Prop :=
  ∀ n, P7878011161496040588.a n = A031908 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7878011161496040588.correct : P7878011161496040588.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031908] [A031908.P7878011161496040588.a, A031908.P8543425419070121846.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A008864, A008864.P9177617808325052279.a]

end A031908

/-! ## A031908.P240563142919356825

`A040976(7*n+3+n)+2`
-/

namespace A031908.P240563142919356825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040976 (7 * n + 3 + n) + 2

end

end A031908.P240563142919356825

namespace A031908

/-- `A040976(7*n+3+n)+2` -/
def P240563142919356825.Spec : Prop :=
  ∀ n, P240563142919356825.a n = A031908 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P240563142919356825.correct : P240563142919356825.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031908] [A031908.P240563142919356825.a, A031908.P8543425419070121846.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A040976, A040976.P11599754272797435513.a]

end A031908

/-! ## A031908.P16645767065716968109

`A175216(7*n+3+n)-1`
-/

namespace A031908.P16645767065716968109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175216 (7 * n + 3 + n) - 1

end

end A031908.P16645767065716968109

namespace A031908

/-- `A175216(7*n+3+n)-1` -/
def P16645767065716968109.Spec : Prop :=
  ∀ n, P16645767065716968109.a n = A031908 (n + 1)

end A031908

/-! ## A031908.P9680027542228402483

`A116974(A281813(n))`
-/

namespace A031908.P9680027542228402483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116974 (A281813 n).toNat

end

end A031908.P9680027542228402483

namespace A031908

/-- `A116974(A281813(n))` -/
def P9680027542228402483.Spec : Prop :=
  ∀ n, P9680027542228402483.a n = A031908 (n + 1)

end A031908

/-! ## A031908.P3023165659173713682

`A046022(A004770(n+1))`
-/

namespace A031908.P3023165659173713682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046022 (A004770 (n + 1)).toNat

end

end A031908.P3023165659173713682

namespace A031908

/-- `A046022(A004770(n+1))` -/
def P3023165659173713682.Spec : Prop :=
  ∀ n, P3023165659173713682.a n = A031908 (n + 1)

end A031908

/-! ## A031908.P14767499808802478618

`A140475(A047522(2*n+1)+1)`
-/

namespace A031908.P14767499808802478618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140475 (A047522 (2 * n + 1) + 1).toNat

end

end A031908.P14767499808802478618

namespace A031908

/-- `A140475(A047522(2*n+1)+1)` -/
def P14767499808802478618.Spec : Prop :=
  ∀ n, P14767499808802478618.a n = A031908 (n + 1)

end A031908

/-! ## A031908.P11806151001975321122

`A151799(A079424(2*n+2*n+1))`
-/

namespace A031908.P11806151001975321122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151799 (A079424 (2 * n + (2 * n + 1))).toNat

end

end A031908.P11806151001975321122

namespace A031908

/-- `A151799(A079424(2*n+2*n+1))` -/
def P11806151001975321122.Spec : Prop :=
  ∀ n, P11806151001975321122.a n = A031908 (n + 1)

end A031908

/-!
# A031909: a(n) = prime(9*n - 5).

The programs for A031909, the canonical program `A031909.P6913648385421762527` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031909 has offset 1).

The definition of A031909 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(9*(n+1)-5)` (program `A031909.P6913648385421762527`, by `A031909.P6913648385421762527.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A031909.P6913648385421762527

`A000040(9*(n+1)-5)`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A031909

/-- `A000040(9*(n+1)-5)` -/
def P6913648385421762527.Spec : Prop :=
  ∀ n, P6913648385421762527.a n = A031909 (n + 1)

theorem P6913648385421762527.correct : P6913648385421762527.Spec := by
  intro n
  simp only [A031909, Nat.add_sub_cancel]

end A031909

/-! ## A031909.P11727115141784291918

`A031377(2+3*n)`
-/

namespace A031909.P11727115141784291918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031377 (2 + 3 * n)

end

end A031909.P11727115141784291918

namespace A031909

/-- `A031377(2+3*n)` -/
def P11727115141784291918.Spec : Prop :=
  ∀ n, P11727115141784291918.a n = A031909 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P11727115141784291918.correct : P11727115141784291918.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031909] [A031909.P11727115141784291918.a, A031909.P6913648385421762527.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A031377, A031377.P14585949674201147163.a]

end A031909

/-! ## A031909.P2122487900206129683

`A001748(9*n+4)/3`
-/

namespace A031909.P2122487900206129683
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001748 (9 * n + 4) : ℚ) / 3

end

end A031909.P2122487900206129683

namespace A031909

/-- `A001748(9*n+4)/3` -/
def P2122487900206129683.Spec : Prop :=
  ∀ n, P2122487900206129683.a n = (A031909 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2122487900206129683.correct : P2122487900206129683.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031909] [A031909.P2122487900206129683.a, A031909.P6913648385421762527.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001748, A001748.P16019639290970068825.a]

end A031909

/-! ## A031909.P7242543133544534922

`A001749(A017209(n))/4`
-/

namespace A031909.P7242543133544534922
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001749 (A017209 n).toNat : ℚ) / 4

end

end A031909.P7242543133544534922

namespace A031909

/-- `A001749(A017209(n))/4` -/
def P7242543133544534922.Spec : Prop :=
  ∀ n, P7242543133544534922.a n = (A031909 (n + 1) : ℚ)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P7242543133544534922.correct : P7242543133544534922.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031909] [A031909.P7242543133544534922.a, A031909.P6913648385421762527.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001749, A001749.P16106244962881767471.a, A017209, A017209.P14094936957545695605.a]

end A031909

/-! ## A031909.P5001483526043086481

`A090417(A017173(n))`
-/

namespace A031909.P5001483526043086481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090417 (A017173 n).toNat

end

end A031909.P5001483526043086481

namespace A031909

/-- `A090417(A017173(n))` -/
def P5001483526043086481.Spec : Prop :=
  ∀ n, P5001483526043086481.a n = A031909 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5001483526043086481.correct : P5001483526043086481.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031909] [A031909.P5001483526043086481.a, A031909.P6913648385421762527.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A017173, A017173.P17951010485655810208.a, A090417, A090417.P16595927855475938041.a]

end A031909

/-! ## A031909.P7417273859911789784

`A004139(2+9*n)`
-/

namespace A031909.P7417273859911789784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (2 + 9 * n)

end

end A031909.P7417273859911789784

namespace A031909

/-- `A004139(2+9*n)` -/
def P7417273859911789784.Spec : Prop :=
  ∀ n, P7417273859911789784.a n = A031909 (n + 1)

end A031909

/-! ## A031909.P7193460036588211801

`A215848(2+9*n)`
-/

namespace A031909.P7193460036588211801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215848 (2 + 9 * n)

end

end A031909.P7193460036588211801

namespace A031909

/-- `A215848(2+9*n)` -/
def P7193460036588211801.Spec : Prop :=
  ∀ n, P7193460036588211801.a n = A031909 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P7193460036588211801.correct : P7193460036588211801.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031909] [A031909.P7193460036588211801.a, A031909.P6913648385421762527.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A215848, A215848.P17068717743202425727.a]

end A031909

/-! ## A031909.P5220668738358945405

`A045319(9*n+3)`
-/

namespace A031909.P5220668738358945405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (9 * n + 3)

end

end A031909.P5220668738358945405

namespace A031909

/-- `A045319(9*n+3)` -/
def P5220668738358945405.Spec : Prop :=
  ∀ n, P5220668738358945405.a n = A031909 (n + 1)

end A031909

/-! ## A031909.P2041691988650350426

`A065091(3+9*n)`
-/

namespace A031909.P2041691988650350426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (3 + 9 * n)

end

end A031909.P2041691988650350426

namespace A031909

/-- `A065091(3+9*n)` -/
def P2041691988650350426.Spec : Prop :=
  ∀ n, P2041691988650350426.a n = A031909 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P2041691988650350426.correct : P2041691988650350426.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031909] [A031909.P2041691988650350426.a, A031909.P6913648385421762527.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A065091, A065091.P6971844946592549357.a]

end A031909

/-! ## A031909.P1608768946483690202

`A140475(3+9*n)`
-/

namespace A031909.P1608768946483690202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140475 (3 + 9 * n)

end

end A031909.P1608768946483690202

namespace A031909

/-- `A140475(3+9*n)` -/
def P1608768946483690202.Spec : Prop :=
  ∀ n, P1608768946483690202.a n = A031909 (n + 1)

end A031909

/-! ## A031909.P7609298724079084113

`A387959(3+n*9)`
-/

namespace A031909.P7609298724079084113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387959 (3 + n * 9)

end

end A031909.P7609298724079084113

namespace A031909

/-- `A387959(3+n*9)` -/
def P7609298724079084113.Spec : Prop :=
  ∀ n, P7609298724079084113.a n = A031909 (n + 1)

end A031909

/-! ## A031909.P16666909327359159200

`A006005(9*n+4)`
-/

namespace A031909.P16666909327359159200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (9 * n + 4)

end

end A031909.P16666909327359159200

namespace A031909

/-- `A006005(9*n+4)` -/
def P16666909327359159200.Spec : Prop :=
  ∀ n, P16666909327359159200.a n = A031909 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16666909327359159200.correct : P16666909327359159200.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031909] [A031909.P16666909327359159200.a, A031909.P6913648385421762527.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006005, A006005.P1228063357782503489.a, A000007, A000007.P6599383543502402472.a]

end A031909

/-! ## A031909.P3386656819774252706

`A008578(9*n+5)`
-/

namespace A031909.P3386656819774252706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (9 * n + 5)

end

end A031909.P3386656819774252706

namespace A031909

/-- `A008578(9*n+5)` -/
def P3386656819774252706.Spec : Prop :=
  ∀ n, P3386656819774252706.a n = A031909 (n + 1)

end A031909

/-! ## A031909.P5699019347227318263

`p?[lcm(dr(n), A000040(n+3))]`
-/

namespace A031909.P5699019347227318263
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (SequenceMachineLib.digitalRoot (n : ℤ) : ℤ) (A000040 (n + 3))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A031909.P5699019347227318263

namespace A031909

/-- `p?[lcm(dr(n), A000040(n+3))]` -/
def P5699019347227318263.Spec : Prop :=
  ∀ n, (P5699019347227318263.a n : ℤ) = A031909 (n + 1)

end A031909

/-! ## A031909.P10293406191463035332

`A040976(8*n+4+n)+2`
-/

namespace A031909.P10293406191463035332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040976 (8 * n + 4 + n) + 2

end

end A031909.P10293406191463035332

namespace A031909

/-- `A040976(8*n+4+n)+2` -/
def P10293406191463035332.Spec : Prop :=
  ∀ n, P10293406191463035332.a n = A031909 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P10293406191463035332.correct : P10293406191463035332.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031909] [A031909.P10293406191463035332.a, A031909.P6913648385421762527.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A040976, A040976.P11599754272797435513.a]

end A031909

/-! ## A031909.P1532808940127931031

`p?[gcd(3-dr(n), A000040(n+1))]`
-/

namespace A031909.P1532808940127931031
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (3 - (SequenceMachineLib.digitalRoot (n : ℤ) : ℤ)) (A000040 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A031909.P1532808940127931031

namespace A031909

/-- `p?[gcd(3-dr(n), A000040(n+1))]` -/
def P1532808940127931031.Spec : Prop :=
  ∀ n, (P1532808940127931031.a n : ℤ) = A031909 (n + 1)

end A031909

/-! ## A031909.P5449673536704473844

`A046022(A017233(n))`
-/

namespace A031909.P5449673536704473844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046022 (A017233 n).toNat

end

end A031909.P5449673536704473844

namespace A031909

/-- `A046022(A017233(n))` -/
def P5449673536704473844.Spec : Prop :=
  ∀ n, P5449673536704473844.a n = A031909 (n + 1)

end A031909

/-! ## A031909.P10540201390045537460

`A045344(A017185(n)+1)`
-/

namespace A031909.P10540201390045537460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (A017185 n + 1).toNat

end

end A031909.P10540201390045537460

namespace A031909

/-- `A045344(A017185(n)+1)` -/
def P10540201390045537460.Spec : Prop :=
  ∀ n, P10540201390045537460.a n = A031909 (n + 1)

end A031909

/-! ## A031909.P11673226241511229170

`A158611(A122709(n+1))`
-/

namespace A031909.P11673226241511229170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (A122709 (n + 1)).toNat

end

end A031909.P11673226241511229170

namespace A031909

/-- `A158611(A122709(n+1))` -/
def P11673226241511229170.Spec : Prop :=
  ∀ n, P11673226241511229170.a n = A031909 (n + 1)

end A031909

/-! ## A031909.P11761477382737967349

`A103825(Δ[(3*n)²])`
-/

namespace A031909.P11761477382737967349
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (3 * n) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103825 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A031909.P11761477382737967349

namespace A031909

/-- `A103825(Δ[(3*n)²])` -/
def P11761477382737967349.Spec : Prop :=
  ∀ n, P11761477382737967349.a n = A031909 (n + 1)

end A031909

/-!
# A031910: a(n) = prime(10*n - 5).

The programs for A031910, the canonical program `A031910.P3504953341476318013` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031910 has offset 1).

The definition of A031910 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(10*(n+1)-5)` (program `A031910.P3504953341476318013`, by `A031910.P3504953341476318013.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A031910.P3504953341476318013

`A000040(10*(n+1)-5)`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A031910

/-- `A000040(10*(n+1)-5)` -/
def P3504953341476318013.Spec : Prop :=
  ∀ n, P3504953341476318013.a n = A031910 (n + 1)

theorem P3504953341476318013.correct : P3504953341476318013.Spec := by
  intro n
  simp only [A031910, Nat.add_sub_cancel]

end A031910

/-! ## A031910.P7697865253287413651

`A031338(Δ[n²])`
-/

namespace A031910.P7697865253287413651
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031338 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A031910.P7697865253287413651

namespace A031910

/-- `A031338(Δ[n²])` -/
def P7697865253287413651.Spec : Prop :=
  ∀ n, P7697865253287413651.a n = A031910 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P7697865253287413651.correct : P7697865253287413651.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031910] [A031910.P7697865253287413651.f1, A031910.P7697865253287413651.a, A031910.P3504953341476318013.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A031338, A031338.P10894287961732410553.a]

end A031910

/-! ## A031910.P3030530169906641821

`A031368(5*n+3)`
-/

namespace A031910.P3030530169906641821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031368 (5 * n + 3)

end

end A031910.P3030530169906641821

namespace A031910

/-- `A031368(5*n+3)` -/
def P3030530169906641821.Spec : Prop :=
  ∀ n, P3030530169906641821.a n = A031910 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P3030530169906641821.correct : P3030530169906641821.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031910] [A031910.P3030530169906641821.a, A031910.P3504953341476318013.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A031368, A031368.P13740709942306963407.a]

end A031910

/-! ## A031910.P9087560434135432831

`A001749(A017329(n))/4`
-/

namespace A031910.P9087560434135432831
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001749 (A017329 n).toNat : ℚ) / 4

end

end A031910.P9087560434135432831

namespace A031910

/-- `A001749(A017329(n))/4` -/
def P9087560434135432831.Spec : Prop :=
  ∀ n, P9087560434135432831.a n = (A031910 (n + 1) : ℚ)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P9087560434135432831.correct : P9087560434135432831.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031910] [A031910.P9087560434135432831.a, A031910.P3504953341476318013.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001749, A001749.P16106244962881767471.a, A017329, A017329.P13641332030280969901.a]

end A031910

/-! ## A031910.P4102833392525931426

`∩[A031338(n+1), A031368(n+1)]`
-/

namespace A031910.P4102833392525931426
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031338 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031368 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031910.P4102833392525931426

namespace A031910

/-- `∩[A031338(n+1), A031368(n+1)]` -/
def P4102833392525931426.Spec : Prop :=
  ∀ n, (P4102833392525931426.a n : ℤ) = A031910 (n + 1)

end A031910

/-! ## A031910.P5987224684496611280

`∩[A031338(n+1), A324812(n+1)]`
-/

namespace A031910.P5987224684496611280
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031338 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324812 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031910.P5987224684496611280

namespace A031910

/-- `∩[A031338(n+1), A324812(n+1)]` -/
def P5987224684496611280.Spec : Prop :=
  ∀ n, (P5987224684496611280.a n : ℤ) = A031910 (n + 1)

end A031910

/-! ## A031910.P2399065748585276924

`∩[A031338(n+1), A352143(n+1)]`
-/

namespace A031910.P2399065748585276924
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031338 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352143 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031910.P2399065748585276924

namespace A031910

/-- `∩[A031338(n+1), A352143(n+1)]` -/
def P2399065748585276924.Spec : Prop :=
  ∀ n, (P2399065748585276924.a n : ℤ) = A031910 (n + 1)

end A031910

/-! ## A031910.P11195362951635657980

`A140461(2+n*10)`
-/

namespace A031910.P11195362951635657980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140461 (2 + n * 10)

end

end A031910.P11195362951635657980

namespace A031910

/-- `A140461(2+n*10)` -/
def P11195362951635657980.Spec : Prop :=
  ∀ n, P11195362951635657980.a n = A031910 (n + 1)

end A031910

/-! ## A031910.P9510939080157983168

`A004139(3+10*n)`
-/

namespace A031910.P9510939080157983168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (3 + 10 * n)

end

end A031910.P9510939080157983168

namespace A031910

/-- `A004139(3+10*n)` -/
def P9510939080157983168.Spec : Prop :=
  ∀ n, P9510939080157983168.a n = A031910 (n + 1)

end A031910

/-! ## A031910.P5834349990170238002

`A215848(3+10*n)`
-/

namespace A031910.P5834349990170238002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215848 (3 + 10 * n)

end

end A031910.P5834349990170238002

namespace A031910

/-- `A215848(3+10*n)` -/
def P5834349990170238002.Spec : Prop :=
  ∀ n, P5834349990170238002.a n = A031910 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P5834349990170238002.correct : P5834349990170238002.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031910] [A031910.P5834349990170238002.a, A031910.P3504953341476318013.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A215848, A215848.P17068717743202425727.a]

end A031910

/-! ## A031910.P6164621920887368984

`A045344(4+n*10)`
-/

namespace A031910.P6164621920887368984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (4 + n * 10)

end

end A031910.P6164621920887368984

namespace A031910

/-- `A045344(4+n*10)` -/
def P6164621920887368984.Spec : Prop :=
  ∀ n, P6164621920887368984.a n = A031910 (n + 1)

end A031910

/-! ## A031910.P6039511195134958791

`A065091(4+10*n)`
-/

namespace A031910.P6039511195134958791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (4 + 10 * n)

end

end A031910.P6039511195134958791

namespace A031910

/-- `A065091(4+10*n)` -/
def P6039511195134958791.Spec : Prop :=
  ∀ n, P6039511195134958791.a n = A031910 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P6039511195134958791.correct : P6039511195134958791.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031910] [A031910.P6039511195134958791.a, A031910.P3504953341476318013.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A065091, A065091.P6971844946592549357.a]

end A031910

/-! ## A031910.P17430793340723559700

`A008578(6+10*n)`
-/

namespace A031910.P17430793340723559700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (6 + 10 * n)

end

end A031910.P17430793340723559700

namespace A031910

/-- `A008578(6+10*n)` -/
def P17430793340723559700.Spec : Prop :=
  ∀ n, P17430793340723559700.a n = A031910 (n + 1)

end A031910

/-! ## A031910.P3159063863271829007

`A158611(10*n+7)`
-/

namespace A031910.P3159063863271829007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (10 * n + 7)

end

end A031910.P3159063863271829007

namespace A031910

/-- `A158611(10*n+7)` -/
def P3159063863271829007.Spec : Prop :=
  ∀ n, P3159063863271829007.a n = A031910 (n + 1)

end A031910

/-! ## A031910.P14269129833336836825

`A006005(5*(2*n+1))`
-/

namespace A031910.P14269129833336836825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (5 * (2 * n + 1))

end

end A031910.P14269129833336836825

namespace A031910

/-- `A006005(5*(2*n+1))` -/
def P14269129833336836825.Spec : Prop :=
  ∀ n, P14269129833336836825.a n = A031910 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P14269129833336836825.correct : P14269129833336836825.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031910] [A031910.P14269129833336836825.a, A031910.P3504953341476318013.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006005, A006005.P1228063357782503489.a, A000007, A000007.P6599383543502402472.a]

end A031910

/-! ## A031910.P15620528922314953921

`A161847(5*(2*n+1))`
-/

namespace A031910.P15620528922314953921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161847 (5 * (2 * n + 1))

end

end A031910.P15620528922314953921

namespace A031910

/-- `A161847(5*(2*n+1))` -/
def P15620528922314953921.Spec : Prop :=
  ∀ n, P15620528922314953921.a n = A031910 (n + 1)

end A031910

/-! ## A031910.P10426163130695048440

`A171577(5*(2*n+1))`
-/

namespace A031910.P10426163130695048440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171577 (5 * (2 * n + 1))

end

end A031910.P10426163130695048440

namespace A031910

/-- `A171577(5*(2*n+1))` -/
def P10426163130695048440.Spec : Prop :=
  ∀ n, P10426163130695048440.a n = A031910 (n + 1)

end A031910

/-! ## A031910.P16336617095291622721

`A213642(5*(2*n+1))`
-/

namespace A031910.P16336617095291622721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213642 (5 * (2 * n + 1))

end

end A031910.P16336617095291622721

namespace A031910

/-- `A213642(5*(2*n+1))` -/
def P16336617095291622721.Spec : Prop :=
  ∀ n, P16336617095291622721.a n = A031910 (n + 1)

end A031910

/-! ## A031910.P14512555344776748905

`A318871(5*(2*n+1))`
-/

namespace A031910.P14512555344776748905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318871 (5 * (2 * n + 1))

end

end A031910.P14512555344776748905

namespace A031910

/-- `A318871(5*(2*n+1))` -/
def P14512555344776748905.Spec : Prop :=
  ∀ n, P14512555344776748905.a n = A031910 (n + 1)

end A031910

/-! ## A031910.P6597688509628971659

`A330225(5*(2*n+1))`
-/

namespace A031910.P6597688509628971659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330225 (5 * (2 * n + 1))

end

end A031910.P6597688509628971659

namespace A031910

/-- `A330225(5*(2*n+1))` -/
def P6597688509628971659.Spec : Prop :=
  ∀ n, P6597688509628971659.a n = A031910 (n + 1)

end A031910

/-!
# A031911: a(n) = prime(7*n - 6).

The programs for A031911, the canonical program `A031911.P17055668082450228166` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031911 has offset 1).

The definition of A031911 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(7*n+1)` (program `A031911.P17055668082450228166`, by `A031911.P17055668082450228166.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A031911.P17055668082450228166

`A000040(7*n+1)`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A031911

/-- `A000040(7*n+1)` -/
def P17055668082450228166.Spec : Prop :=
  ∀ n, P17055668082450228166.a n = A031911 (n + 1)

theorem P17055668082450228166.correct : P17055668082450228166.Spec := by
  intro n
  simp only [A031911, Nat.add_sub_cancel]

end A031911

/-! ## A031911.P5509470210399852754

`A000040(7*(n+1)-6)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A031911.P5509470210399852754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (7 * (n + 1) - 6)

end

end A031911.P5509470210399852754

namespace A031911

/-- `A000040(7*(n+1)-6)` -/
def P5509470210399852754.Spec : Prop :=
  ∀ n, P5509470210399852754.a n = A031911 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5509470210399852754.correct : P5509470210399852754.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031911] [A031911.P5509470210399852754.a, A031911.P17055668082450228166.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a]

end A031911

/-! ## A031911.P6172593155193525525

`A001748(7*n+1)/3`
-/

namespace A031911.P6172593155193525525
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001748 (7 * n + 1) : ℚ) / 3

end

end A031911.P6172593155193525525

namespace A031911

/-- `A001748(7*n+1)/3` -/
def P6172593155193525525.Spec : Prop :=
  ∀ n, P6172593155193525525.a n = (A031911 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P6172593155193525525.correct : P6172593155193525525.Spec := by
  sequence_tactic Tactics.unfold_references [A031911] [A031911.P6172593155193525525.a, A031911.P17055668082450228166.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001748, A001748.P16019639290970068825.a] {features := []}

end A031911

/-! ## A031911.P18179620473485290498

`A161847(1+7*n)`
-/

namespace A031911.P18179620473485290498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161847 (1 + 7 * n)

end

end A031911.P18179620473485290498

namespace A031911

/-- `A161847(1+7*n)` -/
def P18179620473485290498.Spec : Prop :=
  ∀ n, P18179620473485290498.a n = A031911 (n + 1)

end A031911

/-! ## A031911.P17452660763840388572

`A008578(2+7*n)`
-/

namespace A031911.P17452660763840388572
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (2 + 7 * n)

end

end A031911.P17452660763840388572

namespace A031911

/-- `A008578(2+7*n)` -/
def P17452660763840388572.Spec : Prop :=
  ∀ n, P17452660763840388572.a n = A031911 (n + 1)

end A031911

/-! ## A031911.P15086847291165911065

`A182986(2+7*n)`
-/

namespace A031911.P15086847291165911065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (2 + 7 * n)

end

end A031911.P15086847291165911065

namespace A031911

/-- `A182986(2+7*n)` -/
def P15086847291165911065.Spec : Prop :=
  ∀ n, P15086847291165911065.a n = A031911 (n + 1)

end A031911

/-! ## A031911.P12559023439760319412

`A158611(3+7*n)`
-/

namespace A031911.P12559023439760319412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (3 + 7 * n)

end

end A031911.P12559023439760319412

namespace A031911

/-- `A158611(3+7*n)` -/
def P12559023439760319412.Spec : Prop :=
  ∀ n, P12559023439760319412.a n = A031911 (n + 1)

end A031911

/-! ## A031911.P6725982217488815345

`A006093(7*n+1)+1`
-/

namespace A031911.P6725982217488815345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (7 * n + 1) + 1

end

end A031911.P6725982217488815345

namespace A031911

/-- `A006093(7*n+1)+1` -/
def P6725982217488815345.Spec : Prop :=
  ∀ n, P6725982217488815345.a n = A031911 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6725982217488815345.correct : P6725982217488815345.Spec := by
  sequence_tactic Tactics.unfold_references [A031911] [A031911.P6725982217488815345.a, A031911.P17055668082450228166.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006093, A006093.P2906174024863549003.a] {features := []}

end A031911

/-! ## A031911.P8460140359934681188

`A040976(7*n+1)+2`
-/

namespace A031911.P8460140359934681188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040976 (7 * n + 1) + 2

end

end A031911.P8460140359934681188

namespace A031911

/-- `A040976(7*n+1)+2` -/
def P8460140359934681188.Spec : Prop :=
  ∀ n, P8460140359934681188.a n = A031911 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8460140359934681188.correct : P8460140359934681188.Spec := by
  sequence_tactic Tactics.unfold_references [A031911] [A031911.P8460140359934681188.a, A031911.P17055668082450228166.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A040976, A040976.P11599754272797435513.a] {features := []}

end A031911

/-! ## A031911.P1815346517680176288

`A100484(7*n+1)/2`
-/

namespace A031911.P1815346517680176288
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A100484 (7 * n + 1) : ℚ) / 2

end

end A031911.P1815346517680176288

namespace A031911

/-- `A100484(7*n+1)/2` -/
def P1815346517680176288.Spec : Prop :=
  ∀ n, P1815346517680176288.a n = (A031911 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P1815346517680176288.correct : P1815346517680176288.Spec := by
  sequence_tactic Tactics.unfold_references [A031911] [A031911.P1815346517680176288.a, A031911.P17055668082450228166.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A100484, A100484.P9678625670825099636.a] {features := []}

end A031911

/-! ## A031911.P15307733444224321626

`sqrt(A001248(6*n+n+1))`
-/

namespace A031911.P15307733444224321626
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A001248 (6 * n + (n + 1)) : ℝ)

end

end A031911.P15307733444224321626

namespace A031911

/-- `sqrt(A001248(6*n+n+1))` -/
def P15307733444224321626.Spec : Prop :=
  ∀ n, P15307733444224321626.a n = (A031911 (n + 1) : ℝ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15307733444224321626.correct : P15307733444224321626.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031911] [A031911.P15307733444224321626.a, A031911.P17055668082450228166.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001248, A001248.P16278241061688229202.a]

end A031911

/-! ## A031911.P12460996506461320364

`p?[or(-(n%7), A000040(n+1))]`
-/

namespace A031911.P12460996506461320364
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (-((n % 7 : ℕ) : ℤ)) (A000040 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A031911.P12460996506461320364

namespace A031911

/-- `p?[or(-(n%7), A000040(n+1))]` -/
def P12460996506461320364.Spec : Prop :=
  ∀ n, P12460996506461320364.a n = A031911 (n + 1)

end A031911

/-! ## A031911.P6311438930870981229

`A045319(A008458(n)+n)`
-/

namespace A031911.P6311438930870981229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (A008458 n + (n : ℤ)).toNat

end

end A031911.P6311438930870981229

namespace A031911

/-- `A045319(A008458(n)+n)` -/
def P6311438930870981229.Spec : Prop :=
  ∀ n, P6311438930870981229.a n = A031911 (n + 1)

end A031911

/-! ## A031911.P3714350465750975542

`A001747(A008589(n)+2)/2`
-/

namespace A031911.P3714350465750975542
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001747 (A008589 n + 2).toNat : ℚ) / 2

end

end A031911.P3714350465750975542

namespace A031911

/-- `A001747(A008589(n)+2)/2` -/
def P3714350465750975542.Spec : Prop :=
  ∀ n, P3714350465750975542.a n = (A031911 (n + 1) : ℚ)

end A031911

/-! ## A031911.P2596095078896591036

`A045344(A008574(2*n)-n)`
-/

namespace A031911.P2596095078896591036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (A008574 (2 * n) - (n : ℤ)).toNat

end

end A031911.P2596095078896591036

namespace A031911

/-- `A045344(A008574(2*n)-n)` -/
def P2596095078896591036.Spec : Prop :=
  ∀ n, P2596095078896591036.a n = A031911 (n + 1)

end A031911

/-! ## A031911.P1515027721842945000

`record[A000040(A195312(n+1)-n)]`
-/

namespace A031911.P1515027721842945000
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A195312 (n + 1) - (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A031911.P1515027721842945000

namespace A031911

/-- `record[A000040(A195312(n+1)-n)]` -/
def P1515027721842945000.Spec : Prop :=
  ∀ n, P1515027721842945000.a n = A031911 (n + 1)

end A031911

/-! ## A031911.P18128096305094609643

`A067747(A131877(n))`
-/

namespace A031911.P18128096305094609643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067747 (A131877 n).toNat

end

end A031911.P18128096305094609643

namespace A031911

/-- `A067747(A131877(n))` -/
def P18128096305094609643.Spec : Prop :=
  ∀ n, P18128096305094609643.a n = A031911 (n + 1)

end A031911

/-! ## A031911.P17217896433656673625

`A071988(A215146(n))`
-/

namespace A031911.P17217896433656673625
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071988 (A215146 n).toNat

end

end A031911.P17217896433656673625

namespace A031911

/-- `A071988(A215146(n))` -/
def P17217896433656673625.Spec : Prop :=
  ∀ n, P17217896433656673625.a n = A031911 (n + 1)

end A031911

/-! ## A031911.P10149582407011421632

`A033302(A031394(n+1))`
-/

namespace A031911.P10149582407011421632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033302 (A031394 (n + 1)).toNat

end

end A031911.P10149582407011421632

namespace A031911

/-- `A033302(A031394(n+1))` -/
def P10149582407011421632.Spec : Prop :=
  ∀ n, P10149582407011421632.a n = A031911 (n + 1)

end A031911

/-! ## A031911.P7357182635130673733

`A064989(A031907(n+1))`
-/

namespace A031911.P7357182635130673733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064989 (A031907 (n + 1)).toNat

end

end A031911.P7357182635130673733

namespace A031911

/-- `A064989(A031907(n+1))` -/
def P7357182635130673733.Spec : Prop :=
  ∀ n, P7357182635130673733.a n = A031911 (n + 1)

end A031911

/-!
# A031912: a(n) = prime(8*n - 6).

The programs for A031912, the canonical program `A031912.P13273890542437903869` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031912 has offset 1).

The definition of A031912 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(8*(n+1)-6)` (program `A031912.P13273890542437903869`, by `A031912.P13273890542437903869.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A031912.P13273890542437903869

`A000040(8*(n+1)-6)`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A031912

/-- `A000040(8*(n+1)-6)` -/
def P13273890542437903869.Spec : Prop :=
  ∀ n, P13273890542437903869.a n = A031912 (n + 1)

theorem P13273890542437903869.correct : P13273890542437903869.Spec := by
  intro n
  simp only [A031912, Nat.add_sub_cancel]

end A031912

/-! ## A031912.P18084296795577399581

`A031378(Δ[n²])`
-/

namespace A031912.P18084296795577399581
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031378 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A031912.P18084296795577399581

namespace A031912

/-- `A031378(Δ[n²])` -/
def P18084296795577399581.Spec : Prop :=
  ∀ n, P18084296795577399581.a n = A031912 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P18084296795577399581.correct : P18084296795577399581.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031912] [A031912.P18084296795577399581.f1, A031912.P18084296795577399581.a, A031912.P13273890542437903869.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A031378, A031378.P701728384603288061.a]

end A031912

/-! ## A031912.P2748062617126650541

`A060192(4*n)`
-/

namespace A031912.P2748062617126650541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060192 (4 * n)

end

end A031912.P2748062617126650541

namespace A031912

/-- `A060192(4*n)` -/
def P2748062617126650541.Spec : Prop :=
  ∀ n, P2748062617126650541.a n = A031912 (n + 1)

end A031912

/-! ## A031912.P8830122501192171859

`A031215(1+4*n)`
-/

namespace A031912.P8830122501192171859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031215 (1 + 4 * n)

end

end A031912.P8830122501192171859

namespace A031912

/-- `A031215(1+4*n)` -/
def P8830122501192171859.Spec : Prop :=
  ∀ n, P8830122501192171859.a n = A031912 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P8830122501192171859.correct : P8830122501192171859.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031912] [A031912.P8830122501192171859.a, A031912.P13273890542437903869.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A031215, A031215.P2952175553723239727.a]

end A031912

/-! ## A031912.P2385286795576334604

`A332806(A080148(2*n+2*n+1))`
-/

namespace A031912.P2385286795576334604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332806 (A080148 (2 * n + (2 * n + 1))).toNat

end

end A031912.P2385286795576334604

namespace A031912

/-- `A332806(A080148(2*n+2*n+1))` -/
def P2385286795576334604.Spec : Prop :=
  ∀ n, P2385286795576334604.a n = A031912 (n + 1)

end A031912

/-! ## A031912.P4032759226023948266

`A004139(A022144(n))`
-/

namespace A031912.P4032759226023948266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (A022144 n).toNat

end

end A031912.P4032759226023948266

namespace A031912

/-- `A004139(A022144(n))` -/
def P4032759226023948266.Spec : Prop :=
  ∀ n, P4032759226023948266.a n = A031912 (n + 1)

end A031912

/-! ## A031912.P7854043761943126116

`A065091(1+8*n)`
-/

namespace A031912.P7854043761943126116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (1 + 8 * n)

end

end A031912.P7854043761943126116

namespace A031912

/-- `A065091(1+8*n)` -/
def P7854043761943126116.Spec : Prop :=
  ∀ n, P7854043761943126116.a n = A031912 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7854043761943126116.correct : P7854043761943126116.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031912] [A031912.P7854043761943126116.a, A031912.P13273890542437903869.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A065091, A065091.P6971844946592549357.a]

end A031912

/-! ## A031912.P16398283683742723321

`A008578(8*n+3)`
-/

namespace A031912.P16398283683742723321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (8 * n + 3)

end

end A031912.P16398283683742723321

namespace A031912

/-- `A008578(8*n+3)` -/
def P16398283683742723321.Spec : Prop :=
  ∀ n, P16398283683742723321.a n = A031912 (n + 1)

end A031912

/-! ## A031912.P6324623068950166603

`A158611(8*n+4)`
-/

namespace A031912.P6324623068950166603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (8 * n + 4)

end

end A031912.P6324623068950166603

namespace A031912

/-- `A158611(8*n+4)` -/
def P6324623068950166603.Spec : Prop :=
  ∀ n, P6324623068950166603.a n = A031912 (n + 1)

end A031912

/-! ## A031912.P1285373177263758560

`A040976(7*n+n+2)+2`
-/

namespace A031912.P1285373177263758560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040976 (7 * n + (n + 2)) + 2

end

end A031912.P1285373177263758560

namespace A031912

/-- `A040976(7*n+n+2)+2` -/
def P1285373177263758560.Spec : Prop :=
  ∀ n, P1285373177263758560.a n = A031912 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P1285373177263758560.correct : P1285373177263758560.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031912] [A031912.P1285373177263758560.a, A031912.P13273890542437903869.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A040976, A040976.P11599754272797435513.a]

end A031912

/-! ## A031912.P14285717263462596330

`A046022(A281813(n))`
-/

namespace A031912.P14285717263462596330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046022 (A281813 n).toNat

end

end A031912.P14285717263462596330

namespace A031912

/-- `A046022(A281813(n))` -/
def P14285717263462596330.Spec : Prop :=
  ∀ n, P14285717263462596330.a n = A031912 (n + 1)

end A031912

/-! ## A031912.P18267954549449915884

`A045319(A022144(n)+1)`
-/

namespace A031912.P18267954549449915884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (A022144 n + 1).toNat

end

end A031912.P18267954549449915884

namespace A031912

/-- `A045319(A022144(n)+1)` -/
def P18267954549449915884.Spec : Prop :=
  ∀ n, P18267954549449915884.a n = A031912 (n + 1)

end A031912

/-! ## A031912.P4107716439067610061

`A116974(A281813(n)-1)`
-/

namespace A031912.P4107716439067610061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116974 (A281813 n - 1).toNat

end

end A031912.P4107716439067610061

namespace A031912

/-- `A116974(A281813(n)-1)` -/
def P4107716439067610061.Spec : Prop :=
  ∀ n, P4107716439067610061.a n = A031912 (n + 1)

end A031912

/-! ## A031912.P9477171925066285703

`record[A000040(A176743(n+2))]`
-/

namespace A031912.P9477171925066285703
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A176743 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A031912.P9477171925066285703

namespace A031912

/-- `record[A000040(A176743(n+2))]` -/
def P9477171925066285703.Spec : Prop :=
  ∀ n, P9477171925066285703.a n = A031912 (n + 1)

end A031912

/-! ## A031912.P13595084626516605652

`record[A000040(2*A058281(n))]`
-/

namespace A031912.P13595084626516605652
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (2 * A058281 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A031912.P13595084626516605652

namespace A031912

/-- `record[A000040(2*A058281(n))]` -/
def P13595084626516605652.Spec : Prop :=
  ∀ n, P13595084626516605652.a n = A031912 (n + 1)

end A031912

/-! ## A031912.P2586258232067967906

`record[A000040(2*A086970(n))]`
-/

namespace A031912.P2586258232067967906
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (2 * A086970 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A031912.P2586258232067967906

namespace A031912

/-- `record[A000040(2*A086970(n))]` -/
def P2586258232067967906.Spec : Prop :=
  ∀ n, P2586258232067967906.a n = A031912 (n + 1)

end A031912

/-! ## A031912.P8635334930661693331

`record[A000040(2*A266072(n))]`
-/

namespace A031912.P8635334930661693331
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (2 * A266072 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A031912.P8635334930661693331

namespace A031912

/-- `record[A000040(2*A266072(n))]` -/
def P8635334930661693331.Spec : Prop :=
  ∀ n, P8635334930661693331.a n = A031912 (n + 1)

end A031912

/-! ## A031912.P5050746873008520714

`A006093(A016825(2*n))+1`
-/

namespace A031912.P5050746873008520714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (A016825 (2 * n)).toNat + 1

end

end A031912.P5050746873008520714

namespace A031912

/-- `A006093(A016825(2*n))+1` -/
def P5050746873008520714.Spec : Prop :=
  ∀ n, P5050746873008520714.a n = A031912 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P5050746873008520714.correct : P5050746873008520714.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031912] [A031912.P5050746873008520714.a, A031912.P13273890542437903869.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006093, A006093.P2906174024863549003.a, A016825, A016825.P4712696052905976233.a]

end A031912

/-! ## A031912.P5132779872292198942

`A006005(A005843(2*n+2*n+1))`
-/

namespace A031912.P5132779872292198942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (A005843 (2 * n + (2 * n + 1))).toNat

end

end A031912.P5132779872292198942

namespace A031912

/-- `A006005(A005843(2*n+2*n+1))` -/
def P5132779872292198942.Spec : Prop :=
  ∀ n, P5132779872292198942.a n = A031912 (n + 1)

end A031912

/-! ## A031912.P4706860114447975679

`A062720(A062720(2*n+2*n+1))`
-/

namespace A031912.P4706860114447975679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062720 (A062720 (2 * n + (2 * n + 1))).toNat

end

end A031912.P4706860114447975679

namespace A031912

/-- `A062720(A062720(2*n+2*n+1))` -/
def P4706860114447975679.Spec : Prop :=
  ∀ n, P4706860114447975679.a n = A031912 (n + 1)

end A031912

/-!
# A031913: a(n) = prime(9*n - 6).

The programs for A031913, the canonical program `A031913.P13122813627318698989` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031913 has offset 1).

The definition of A031913 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(9*(n+1)-6)` (program `A031913.P13122813627318698989`, by `A031913.P13122813627318698989.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A031913.P13122813627318698989

`A000040(9*(n+1)-6)`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A031913

/-- `A000040(9*(n+1)-6)` -/
def P13122813627318698989.Spec : Prop :=
  ∀ n, P13122813627318698989.a n = A031913 (n + 1)

theorem P13122813627318698989.correct : P13122813627318698989.Spec := by
  intro n
  simp only [A031913, Nat.add_sub_cancel]

end A031913

/-! ## A031913.P12097571404018896330

`A031336(1+3*n)`
-/

namespace A031913.P12097571404018896330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031336 (1 + 3 * n)

end

end A031913.P12097571404018896330

namespace A031913

/-- `A031336(1+3*n)` -/
def P12097571404018896330.Spec : Prop :=
  ∀ n, P12097571404018896330.a n = A031913 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P12097571404018896330.correct : P12097571404018896330.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031913] [A031913.P12097571404018896330.a, A031913.P13122813627318698989.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A031336, A031336.P4665773882426171462.a]

end A031913

/-! ## A031913.P14323320591071673316

`A215848(1+9*n)`
-/

namespace A031913.P14323320591071673316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215848 (1 + 9 * n)

end

end A031913.P14323320591071673316

namespace A031913

/-- `A215848(1+9*n)` -/
def P14323320591071673316.Spec : Prop :=
  ∀ n, P14323320591071673316.a n = A031913 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14323320591071673316.correct : P14323320591071673316.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031913] [A031913.P14323320591071673316.a, A031913.P13122813627318698989.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A215848, A215848.P17068717743202425727.a]

end A031913

/-! ## A031913.P8583115933444139778

`A108719(A022144(n)+n)`
-/

namespace A031913.P8583115933444139778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108719 (A022144 n + (n : ℤ)).toNat

end

end A031913.P8583115933444139778

namespace A031913

/-- `A108719(A022144(n)+n)` -/
def P8583115933444139778.Spec : Prop :=
  ∀ n, P8583115933444139778.a n = A031913 (n + 1)

end A031913

/-! ## A031913.P4302668420935974856

`p?[dr(n)*p?[2*n+1]]`
-/

namespace A031913.P4302668420935974856
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (n : ℤ) * f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A031913.P4302668420935974856

namespace A031913

/-- `p?[dr(n)*p?[2*n+1]]` -/
def P4302668420935974856.Spec : Prop :=
  ∀ n, (P4302668420935974856.a n : ℤ) = A031913 (n + 1)

end A031913

/-! ## A031913.P5116689994412997552

`A045344(2+n*9)`
-/

namespace A031913.P5116689994412997552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (2 + n * 9)

end

end A031913.P5116689994412997552

namespace A031913

/-- `A045344(2+n*9)` -/
def P5116689994412997552.Spec : Prop :=
  ∀ n, P5116689994412997552.a n = A031913 (n + 1)

end A031913

/-! ## A031913.P994854495347113412

`A065091(2+9*n)`
-/

namespace A031913.P994854495347113412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (2 + 9 * n)

end

end A031913.P994854495347113412

namespace A031913

/-- `A065091(2+9*n)` -/
def P994854495347113412.Spec : Prop :=
  ∀ n, P994854495347113412.a n = A031913 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P994854495347113412.correct : P994854495347113412.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031913] [A031913.P994854495347113412.a, A031913.P13122813627318698989.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A065091, A065091.P6971844946592549357.a]

end A031913

/-! ## A031913.P11819677216999746249

`A140475(2+9*n)`
-/

namespace A031913.P11819677216999746249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140475 (2 + 9 * n)

end

end A031913.P11819677216999746249

namespace A031913

/-- `A140475(2+9*n)` -/
def P11819677216999746249.Spec : Prop :=
  ∀ n, P11819677216999746249.a n = A031913 (n + 1)

end A031913

/-! ## A031913.P18142404435374647967

`A006005(3+9*n)`
-/

namespace A031913.P18142404435374647967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (3 + 9 * n)

end

end A031913.P18142404435374647967

namespace A031913

/-- `A006005(3+9*n)` -/
def P18142404435374647967.Spec : Prop :=
  ∀ n, P18142404435374647967.a n = A031913 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P18142404435374647967.correct : P18142404435374647967.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031913] [A031913.P18142404435374647967.a, A031913.P13122813627318698989.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006005, A006005.P1228063357782503489.a, A000007, A000007.P6599383543502402472.a]

end A031913

/-! ## A031913.P2998326305212602393

`A008578(4+9*n)`
-/

namespace A031913.P2998326305212602393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (4 + 9 * n)

end

end A031913.P2998326305212602393

namespace A031913

/-- `A008578(4+9*n)` -/
def P2998326305212602393.Spec : Prop :=
  ∀ n, P2998326305212602393.a n = A031913 (n + 1)

end A031913

/-! ## A031913.P7695127478046736486

`A000040(Δ[C(3*n, 2)])`
-/

namespace A031913.P7695127478046736486
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (3 * n) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A031913.P7695127478046736486

namespace A031913

/-- `A000040(Δ[C(3*n, 2)])` -/
def P7695127478046736486.Spec : Prop :=
  ∀ n, P7695127478046736486.a n = A031913 (n + 1)

end A031913

/-! ## A031913.P331229589502946250

`A006093(9*n+3)+1`
-/

namespace A031913.P331229589502946250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (9 * n + 3) + 1

end

end A031913.P331229589502946250

namespace A031913

/-- `A006093(9*n+3)+1` -/
def P331229589502946250.Spec : Prop :=
  ∀ n, P331229589502946250.a n = A031913 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P331229589502946250.correct : P331229589502946250.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031913] [A031913.P331229589502946250.a, A031913.P13122813627318698989.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006093, A006093.P2906174024863549003.a]

end A031913

/-! ## A031913.P10358842442316019740

`A008864(9*n+3)-1`
-/

namespace A031913.P10358842442316019740
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008864 (9 * n + 3) - 1

end

end A031913.P10358842442316019740

namespace A031913

/-- `A008864(9*n+3)-1` -/
def P10358842442316019740.Spec : Prop :=
  ∀ n, P10358842442316019740.a n = A031913 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10358842442316019740.correct : P10358842442316019740.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031913] [A031913.P10358842442316019740.a, A031913.P13122813627318698989.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A008864, A008864.P9177617808325052279.a]

end A031913

/-! ## A031913.P16950437689656490834

`A040976(9*n+3)+2`
-/

namespace A031913.P16950437689656490834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040976 (9 * n + 3) + 2

end

end A031913.P16950437689656490834

namespace A031913

/-- `A040976(9*n+3)+2` -/
def P16950437689656490834.Spec : Prop :=
  ∀ n, P16950437689656490834.a n = A031913 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16950437689656490834.correct : P16950437689656490834.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031913] [A031913.P16950437689656490834.a, A031913.P13122813627318698989.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A040976, A040976.P11599754272797435513.a]

end A031913

/-! ## A031913.P3203245359902089244

`p?[lcm(dr(n), A000040(n+2))]`
-/

namespace A031913.P3203245359902089244
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (SequenceMachineLib.digitalRoot (n : ℤ) : ℤ) (A000040 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A031913.P3203245359902089244

namespace A031913

/-- `p?[lcm(dr(n), A000040(n+2))]` -/
def P3203245359902089244.Spec : Prop :=
  ∀ n, (P3203245359902089244.a n : ℤ) = A031913 (n + 1)

end A031913

/-! ## A031913.P3168001268400014587

`sqrt(A001248(3*(3*n+1)))`
-/

namespace A031913.P3168001268400014587
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A001248 (3 * (3 * n + 1)) : ℝ)

end

end A031913.P3168001268400014587

namespace A031913

/-- `sqrt(A001248(3*(3*n+1)))` -/
def P3168001268400014587.Spec : Prop :=
  ∀ n, P3168001268400014587.a n = (A031913 (n + 1) : ℝ)

end A031913

/-! ## A031913.P12360486275432302089

`A046022(A017221(n))`
-/

namespace A031913.P12360486275432302089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046022 (A017221 n).toNat

end

end A031913.P12360486275432302089

namespace A031913

/-- `A046022(A017221(n))` -/
def P12360486275432302089.Spec : Prop :=
  ∀ n, P12360486275432302089.a n = A031913 (n + 1)

end A031913

/-! ## A031913.P14562382384184058668

`A063884(3+9*n)`
-/

namespace A031913.P14562382384184058668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063884 (3 + 9 * n)

end

end A031913.P14562382384184058668

namespace A031913

/-- `A063884(3+9*n)` -/
def P14562382384184058668.Spec : Prop :=
  ∀ n, P14562382384184058668.a n = A031913 (n + 1)

end A031913

/-! ## A031913.P11401131169627842370

`A067747(A242215(n))`
-/

namespace A031913.P11401131169627842370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067747 (A242215 n).toNat

end

end A031913.P11401131169627842370

namespace A031913

/-- `A067747(A242215(n))` -/
def P11401131169627842370.Spec : Prop :=
  ∀ n, P11401131169627842370.a n = A031913 (n + 1)

end A031913

/-! ## A031913.P14386484523510121475

`A063934(A350521(n))`
-/

namespace A031913.P14386484523510121475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063934 (A350521 n).toNat

end

end A031913.P14386484523510121475

namespace A031913

/-- `A063934(A350521(n))` -/
def P14386484523510121475.Spec : Prop :=
  ∀ n, P14386484523510121475.a n = A031913 (n + 1)

end A031913

/-!
# A031914: a(n) = prime(10*n - 6).

The programs for A031914, the canonical program `A031914.P7775459365362597640` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031914 has offset 1).

The definition of A031914 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(10*(n+1)-6)` (program `A031914.P7775459365362597640`, by `A031914.P7775459365362597640.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A031914.P7775459365362597640

`A000040(10*(n+1)-6)`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A031914

/-- `A000040(10*(n+1)-6)` -/
def P7775459365362597640.Spec : Prop :=
  ∀ n, P7775459365362597640.a n = A031914 (n + 1)

theorem P7775459365362597640.correct : P7775459365362597640.Spec := by
  intro n
  simp only [A031914, Nat.add_sub_cancel]

end A031914

/-! ## A031914.P15387080251745294944

`A031371(Δ[n²])`
-/

namespace A031914.P15387080251745294944
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031371 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A031914.P15387080251745294944

namespace A031914

/-- `A031371(Δ[n²])` -/
def P15387080251745294944.Spec : Prop :=
  ∀ n, P15387080251745294944.a n = A031914 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P15387080251745294944.correct : P15387080251745294944.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031914] [A031914.P15387080251745294944.f1, A031914.P15387080251745294944.a, A031914.P7775459365362597640.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A031371, A031371.P523496209099209207.a]

end A031914

/-! ## A031914.P8476136000379706033

`A031215(2+5*n)`
-/

namespace A031914.P8476136000379706033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031215 (2 + 5 * n)

end

end A031914.P8476136000379706033

namespace A031914

/-- `A031215(2+5*n)` -/
def P8476136000379706033.Spec : Prop :=
  ∀ n, P8476136000379706033.a n = A031914 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P8476136000379706033.correct : P8476136000379706033.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031914] [A031914.P8476136000379706033.a, A031914.P7775459365362597640.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A031215, A031215.P2952175553723239727.a]

end A031914

/-! ## A031914.P14610783574379718220

`∩[A031215(n+1), A031371(n+1)]`
-/

namespace A031914.P14610783574379718220
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031215 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031371 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031914.P14610783574379718220

namespace A031914

/-- `∩[A031215(n+1), A031371(n+1)]` -/
def P14610783574379718220.Spec : Prop :=
  ∀ n, (P14610783574379718220.a n : ℤ) = A031914 (n + 1)

end A031914

/-! ## A031914.P1989972211417614989

`∩[A031371(n+1), A100484(n+1)+A066066(n+1)]`
-/

namespace A031914.P1989972211417614989
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031371 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100484 (n + 1) + A066066 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031914.P1989972211417614989

namespace A031914

/-- `∩[A031371(n+1), A100484(n+1)+A066066(n+1)]` -/
def P1989972211417614989.Spec : Prop :=
  ∀ n, (P1989972211417614989.a n : ℤ) = A031914 (n + 1)

end A031914

/-! ## A031914.P6622113051788489179

`∩[A031371(n+1), A066066(n+1)+2*A000040(n+1)]`
-/

namespace A031914.P6622113051788489179
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031371 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066066 (n + 1) + 2 * A000040 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031914.P6622113051788489179

namespace A031914

/-- `∩[A031371(n+1), A066066(n+1)+2*A000040(n+1)]` -/
def P6622113051788489179.Spec : Prop :=
  ∀ n, (P6622113051788489179.a n : ℤ) = A031914 (n + 1)

end A031914

/-! ## A031914.P5698649275459381997

`∩[A031371(n+1), A066207(n+1)]`
-/

namespace A031914.P5698649275459381997
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031371 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066207 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031914.P5698649275459381997

namespace A031914

/-- `∩[A031371(n+1), A066207(n+1)]` -/
def P5698649275459381997.Spec : Prop :=
  ∀ n, (P5698649275459381997.a n : ℤ) = A031914 (n + 1)

end A031914

/-! ## A031914.P4021445259882222492

`A004139(2+10*n)`
-/

namespace A031914.P4021445259882222492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (2 + 10 * n)

end

end A031914.P4021445259882222492

namespace A031914

/-- `A004139(2+10*n)` -/
def P4021445259882222492.Spec : Prop :=
  ∀ n, P4021445259882222492.a n = A031914 (n + 1)

end A031914

/-! ## A031914.P12144098965338009911

`A215848(2+10*n)`
-/

namespace A031914.P12144098965338009911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215848 (2 + 10 * n)

end

end A031914.P12144098965338009911

namespace A031914

/-- `A215848(2+10*n)` -/
def P12144098965338009911.Spec : Prop :=
  ∀ n, P12144098965338009911.a n = A031914 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P12144098965338009911.correct : P12144098965338009911.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031914] [A031914.P12144098965338009911.a, A031914.P7775459365362597640.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A215848, A215848.P17068717743202425727.a]

end A031914

/-! ## A031914.P4494682938139045880

`A045344(10*n+3)`
-/

namespace A031914.P4494682938139045880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (10 * n + 3)

end

end A031914.P4494682938139045880

namespace A031914

/-- `A045344(10*n+3)` -/
def P4494682938139045880.Spec : Prop :=
  ∀ n, P4494682938139045880.a n = A031914 (n + 1)

end A031914

/-! ## A031914.P18004527311489338640

`A065091(3+10*n)`
-/

namespace A031914.P18004527311489338640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (3 + 10 * n)

end

end A031914.P18004527311489338640

namespace A031914

/-- `A065091(3+10*n)` -/
def P18004527311489338640.Spec : Prop :=
  ∀ n, P18004527311489338640.a n = A031914 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P18004527311489338640.correct : P18004527311489338640.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031914] [A031914.P18004527311489338640.a, A031914.P7775459365362597640.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A065091, A065091.P6971844946592549357.a]

end A031914

/-! ## A031914.P9292770676134803355

`A006005(10*n+4)`
-/

namespace A031914.P9292770676134803355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (10 * n + 4)

end

end A031914.P9292770676134803355

namespace A031914

/-- `A006005(10*n+4)` -/
def P9292770676134803355.Spec : Prop :=
  ∀ n, P9292770676134803355.a n = A031914 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9292770676134803355.correct : P9292770676134803355.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031914] [A031914.P9292770676134803355.a, A031914.P7775459365362597640.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006005, A006005.P1228063357782503489.a, A000007, A000007.P6599383543502402472.a]

end A031914

/-! ## A031914.P12999637779076481077

`A008578(5+10*n)`
-/

namespace A031914.P12999637779076481077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (5 + 10 * n)

end

end A031914.P12999637779076481077

namespace A031914

/-- `A008578(5+10*n)` -/
def P12999637779076481077.Spec : Prop :=
  ∀ n, P12999637779076481077.a n = A031914 (n + 1)

end A031914

/-! ## A031914.P2819538786016420560

`A116974(5*(2*n+1))`
-/

namespace A031914.P2819538786016420560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116974 (5 * (2 * n + 1))

end

end A031914.P2819538786016420560

namespace A031914

/-- `A116974(5*(2*n+1))` -/
def P2819538786016420560.Spec : Prop :=
  ∀ n, P2819538786016420560.a n = A031914 (n + 1)

end A031914

/-! ## A031914.P17672118915870161118

`A171525(5*(2*n+1))`
-/

namespace A031914.P17672118915870161118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171525 (5 * (2 * n + 1))

end

end A031914.P17672118915870161118

namespace A031914

/-- `A171525(5*(2*n+1))` -/
def P17672118915870161118.Spec : Prop :=
  ∀ n, P17672118915870161118.a n = A031914 (n + 1)

end A031914

/-! ## A031914.P1655858342035081838

`A175787(5*(2*n+1))`
-/

namespace A031914.P1655858342035081838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175787 (5 * (2 * n + 1))

end

end A031914.P1655858342035081838

namespace A031914

/-- `A175787(5*(2*n+1))` -/
def P1655858342035081838.Spec : Prop :=
  ∀ n, P1655858342035081838.a n = A031914 (n + 1)

end A031914

/-! ## A031914.P2684682352232047614

`A182986(5*(2*n+1))`
-/

namespace A031914.P2684682352232047614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (5 * (2 * n + 1))

end

end A031914.P2684682352232047614

namespace A031914

/-- `A182986(5*(2*n+1))` -/
def P2684682352232047614.Spec : Prop :=
  ∀ n, P2684682352232047614.a n = A031914 (n + 1)

end A031914

/-! ## A031914.P13443045128240423167

`A001747(10*n+5)/2`
-/

namespace A031914.P13443045128240423167
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001747 (10 * n + 5) : ℚ) / 2

end

end A031914.P13443045128240423167

namespace A031914

/-- `A001747(10*n+5)/2` -/
def P13443045128240423167.Spec : Prop :=
  ∀ n, P13443045128240423167.a n = (A031914 (n + 1) : ℚ)

end A031914

/-! ## A031914.P1890525310693309761

`A045319(A017305(n))`
-/

namespace A031914.P1890525310693309761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (A017305 n).toNat

end

end A031914.P1890525310693309761

namespace A031914

/-- `A045319(A017305(n))` -/
def P1890525310693309761.Spec : Prop :=
  ∀ n, P1890525310693309761.a n = A031914 (n + 1)

end A031914

/-! ## A031914.P11251514465003883794

`A046022(A017341(n))`
-/

namespace A031914.P11251514465003883794
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046022 (A017341 n).toNat

end

end A031914.P11251514465003883794

namespace A031914

/-- `A046022(A017341(n))` -/
def P11251514465003883794.Spec : Prop :=
  ∀ n, P11251514465003883794.a n = A031914 (n + 1)

end A031914

/-!
# A031915: a(n) = prime(8*n - 7).

The programs for A031915, the canonical program `A031915.P14553573587550006810` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031915 has offset 1).

The definition of A031915 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(8*n+1)` (program `A031915.P14553573587550006810`, by `A031915.P14553573587550006810.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A031915.P14553573587550006810

`A000040(8*n+1)`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A031915

/-- `A000040(8*n+1)` -/
def P14553573587550006810.Spec : Prop :=
  ∀ n, P14553573587550006810.a n = A031915 (n + 1)

theorem P14553573587550006810.correct : P14553573587550006810.Spec := by
  intro n
  simp only [A031915, Nat.add_sub_cancel]

end A031915

/-! ## A031915.P15517706338760909911

`A000040(8*(n+1)-7)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A031915.P15517706338760909911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (8 * (n + 1) - 7)

end

end A031915.P15517706338760909911

namespace A031915

/-- `A000040(8*(n+1)-7)` -/
def P15517706338760909911.Spec : Prop :=
  ∀ n, P15517706338760909911.a n = A031915 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15517706338760909911.correct : P15517706338760909911.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031915] [A031915.P15517706338760909911.a, A031915.P14553573587550006810.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a]

end A031915

/-! ## A031915.P1776797287709644077

`A031385(Δ[n²])`
-/

namespace A031915.P1776797287709644077
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031385 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A031915.P1776797287709644077

namespace A031915

/-- `A031385(Δ[n²])` -/
def P1776797287709644077.Spec : Prop :=
  ∀ n, P1776797287709644077.a n = A031915 (n + 1)

end A031915

/-! ## A031915.P11577728838828317605

`A060191(4*n)`
-/

namespace A031915.P11577728838828317605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060191 (4 * n)

end

end A031915.P11577728838828317605

namespace A031915

/-- `A060191(4*n)` -/
def P11577728838828317605.Spec : Prop :=
  ∀ n, P11577728838828317605.a n = A031915 (n + 1)

end A031915

/-! ## A031915.P4397892324373630143

`A031368(1+4*n)`
-/

namespace A031915.P4397892324373630143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031368 (1 + 4 * n)

end

end A031915.P4397892324373630143

namespace A031915

/-- `A031368(1+4*n)` -/
def P4397892324373630143.Spec : Prop :=
  ∀ n, P4397892324373630143.a n = A031915 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4397892324373630143.correct : P4397892324373630143.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031915] [A031915.P4397892324373630143.a, A031915.P14553573587550006810.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A031368, A031368.P13740709942306963407.a]

end A031915

/-! ## A031915.P12692208995674262317

`A001749(8*n+1)/4`
-/

namespace A031915.P12692208995674262317
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001749 (8 * n + 1) : ℚ) / 4

end

end A031915.P12692208995674262317

namespace A031915

/-- `A001749(8*n+1)/4` -/
def P12692208995674262317.Spec : Prop :=
  ∀ n, P12692208995674262317.a n = (A031915 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P12692208995674262317.correct : P12692208995674262317.Spec := by
  sequence_tactic Tactics.unfold_references [A031915] [A031915.P12692208995674262317.a, A031915.P14553573587550006810.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001749, A001749.P16106244962881767471.a] {features := []}

end A031915

/-! ## A031915.P10611310550542689169

`A045319(A022144(n))`
-/

namespace A031915.P10611310550542689169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (A022144 n).toNat

end

end A031915.P10611310550542689169

namespace A031915

/-- `A045319(A022144(n))` -/
def P10611310550542689169.Spec : Prop :=
  ∀ n, P10611310550542689169.a n = A031915 (n + 1)

end A031915

/-! ## A031915.P17589551472999676035

`A173135(A133655(n))`
-/

namespace A031915.P17589551472999676035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173135 (A133655 n).toNat

end

end A031915.P17589551472999676035

namespace A031915

/-- `A173135(A133655(n))` -/
def P17589551472999676035.Spec : Prop :=
  ∀ n, P17589551472999676035.a n = A031915 (n + 1)

end A031915

/-! ## A031915.P10795529161213844095

`A008578(8*n+2)`
-/

namespace A031915.P10795529161213844095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (8 * n + 2)

end

end A031915.P10795529161213844095

namespace A031915

/-- `A008578(8*n+2)` -/
def P10795529161213844095.Spec : Prop :=
  ∀ n, P10795529161213844095.a n = A031915 (n + 1)

end A031915

/-! ## A031915.P4650672304071941816

`A008864(8*n+1)-1`
-/

namespace A031915.P4650672304071941816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008864 (8 * n + 1) - 1

end

end A031915.P4650672304071941816

namespace A031915

/-- `A008864(8*n+1)-1` -/
def P4650672304071941816.Spec : Prop :=
  ∀ n, P4650672304071941816.a n = A031915 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4650672304071941816.correct : P4650672304071941816.Spec := by
  sequence_tactic Tactics.unfold_references [A031915] [A031915.P4650672304071941816.a, A031915.P14553573587550006810.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A008864, A008864.P9177617808325052279.a] {features := []}

end A031915

/-! ## A031915.P17667565439701828383

`A040976(8*n+1)+2`
-/

namespace A031915.P17667565439701828383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040976 (8 * n + 1) + 2

end

end A031915.P17667565439701828383

namespace A031915

/-- `A040976(8*n+1)+2` -/
def P17667565439701828383.Spec : Prop :=
  ∀ n, P17667565439701828383.a n = A031915 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17667565439701828383.correct : P17667565439701828383.Spec := by
  sequence_tactic Tactics.unfold_references [A031915] [A031915.P17667565439701828383.a, A031915.P14553573587550006810.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A040976, A040976.P11599754272797435513.a] {features := []}

end A031915

/-! ## A031915.P8358406646686848258

`A158611(A017101(n))`
-/

namespace A031915.P8358406646686848258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (A017101 n).toNat

end

end A031915.P8358406646686848258

namespace A031915

/-- `A158611(A017101(n))` -/
def P8358406646686848258.Spec : Prop :=
  ∀ n, P8358406646686848258.a n = A031915 (n + 1)

end A031915

/-! ## A031915.P11551838850878010124

`A093515(Δ[A077591(n)])`
-/

namespace A031915.P11551838850878010124
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077591 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093515 (f1 (n + 1) - f1 n).toNat

end

end A031915.P11551838850878010124

namespace A031915

/-- `A093515(Δ[A077591(n)])` -/
def P11551838850878010124.Spec : Prop :=
  ∀ n, P11551838850878010124.a n = A031915 (n + 1)

end A031915

/-! ## A031915.P5265069894904012671

`A046022(A281813(n)-1)`
-/

namespace A031915.P5265069894904012671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046022 (A281813 n - 1).toNat

end

end A031915.P5265069894904012671

namespace A031915

/-- `A046022(A281813(n)-1)` -/
def P5265069894904012671.Spec : Prop :=
  ∀ n, P5265069894904012671.a n = A031915 (n + 1)

end A031915

/-! ## A031915.P15501724484332131882

`A116974(A281813(n)-2)`
-/

namespace A031915.P15501724484332131882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116974 (A281813 n - 2).toNat

end

end A031915.P15501724484332131882

namespace A031915

/-- `A116974(A281813(n)-2)` -/
def P15501724484332131882.Spec : Prop :=
  ∀ n, P15501724484332131882.a n = A031915 (n + 1)

end A031915

/-! ## A031915.P12676741332312392615

`A175787(A133653(2*n+1))`
-/

namespace A031915.P12676741332312392615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175787 (A133653 (2 * n + 1)).toNat

end

end A031915.P12676741332312392615

namespace A031915

/-- `A175787(A133653(2*n+1))` -/
def P12676741332312392615.Spec : Prop :=
  ∀ n, P12676741332312392615.a n = A031915 (n + 1)

end A031915

/-! ## A031915.P12613528202695165631

`A067747(A158057(n))`
-/

namespace A031915.P12613528202695165631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067747 (A158057 n).toNat

end

end A031915.P12613528202695165631

namespace A031915

/-- `A067747(A158057(n))` -/
def P12613528202695165631.Spec : Prop :=
  ∀ n, P12613528202695165631.a n = A031915 (n + 1)

end A031915

/-! ## A031915.P10571985783253706842

`A082500(A063116(n+1))`
-/

namespace A031915.P10571985783253706842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082500 (A063116 (n + 1)).toNat

end

end A031915.P10571985783253706842

namespace A031915

/-- `A082500(A063116(n+1))` -/
def P10571985783253706842.Spec : Prop :=
  ∀ n, P10571985783253706842.a n = A031915 (n + 1)

end A031915

/-! ## A031915.P4299708893902827376

`A319525(A031385(n+1))`
-/

namespace A031915.P4299708893902827376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319525 (A031385 (n + 1)).toNat

end

end A031915.P4299708893902827376

namespace A031915

/-- `A319525(A031385(n+1))` -/
def P4299708893902827376.Spec : Prop :=
  ∀ n, P4299708893902827376.a n = A031915 (n + 1)

end A031915

/-! ## A031915.P3492421132779518930

`A071988(A103214(n))`
-/

namespace A031915.P3492421132779518930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071988 (A103214 n).toNat

end

end A031915.P3492421132779518930

namespace A031915

/-- `A071988(A103214(n))` -/
def P3492421132779518930.Spec : Prop :=
  ∀ n, P3492421132779518930.a n = A031915 (n + 1)

end A031915

/-!
# A031916: a(n) = prime(9*n-7).

The programs for A031916, the canonical program `A031916.P15063341948637863701` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031916 has offset 1).

The definition of A031916 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(9*(n+1)-7)` (program `A031916.P15063341948637863701`, by `A031916.P15063341948637863701.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A031916.P15063341948637863701

`A000040(9*(n+1)-7)`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A031916

/-- `A000040(9*(n+1)-7)` -/
def P15063341948637863701.Spec : Prop :=
  ∀ n, P15063341948637863701.a n = A031916 (n + 1)

theorem P15063341948637863701.correct : P15063341948637863701.Spec := by
  intro n
  simp only [A031916, Nat.add_sub_cancel]

end A031916

/-! ## A031916.P5280245141209072038

`A031369(1+3*n)`
-/

namespace A031916.P5280245141209072038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031369 (1 + 3 * n)

end

end A031916.P5280245141209072038

namespace A031916

/-- `A031369(1+3*n)` -/
def P5280245141209072038.Spec : Prop :=
  ∀ n, P5280245141209072038.a n = A031916 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P5280245141209072038.correct : P5280245141209072038.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031916] [A031916.P5280245141209072038.a, A031916.P15063341948637863701.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A031369, A031369.P7838803522888195590.a]

end A031916

/-! ## A031916.P8388592179721456240

`A001748(A017185(n))/3`
-/

namespace A031916.P8388592179721456240
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001748 (A017185 n).toNat : ℚ) / 3

end

end A031916.P8388592179721456240

namespace A031916

/-- `A001748(A017185(n))/3` -/
def P8388592179721456240.Spec : Prop :=
  ∀ n, P8388592179721456240.a n = (A031916 (n + 1) : ℚ)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P8388592179721456240.correct : P8388592179721456240.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031916] [A031916.P8388592179721456240.a, A031916.P15063341948637863701.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001748, A001748.P16019639290970068825.a, A017185, A017185.P12174419037402659888.a]

end A031916

/-! ## A031916.P16272228347599014762

`p?[dr(n+1)*p?[2*n+1]]`
-/

namespace A031916.P16272228347599014762
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (n + 1 : ℤ) * f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A031916.P16272228347599014762

namespace A031916

/-- `p?[dr(n+1)*p?[2*n+1]]` -/
def P16272228347599014762.Spec : Prop :=
  ∀ n, (P16272228347599014762.a n : ℤ) = A031916 (n + 1)

end A031916

/-! ## A031916.P12362642142792351281

`A065091(1+9*n)`
-/

namespace A031916.P12362642142792351281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (1 + 9 * n)

end

end A031916.P12362642142792351281

namespace A031916

/-- `A065091(1+9*n)` -/
def P12362642142792351281.Spec : Prop :=
  ∀ n, P12362642142792351281.a n = A031916 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12362642142792351281.correct : P12362642142792351281.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031916] [A031916.P12362642142792351281.a, A031916.P15063341948637863701.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A065091, A065091.P6971844946592549357.a]

end A031916

/-! ## A031916.P15175312569033889832

`or(1, A045344(A017173(n)))`
-/

namespace A031916.P15175312569033889832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A045344 (A017173 n).toNat)

end

end A031916.P15175312569033889832

namespace A031916

/-- `or(1, A045344(A017173(n)))` -/
def P15175312569033889832.Spec : Prop :=
  ∀ n, P15175312569033889832.a n = A031916 (n + 1)

end A031916

/-! ## A031916.P105858413830329792

`A004139(A022144(n)+n)`
-/

namespace A031916.P105858413830329792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (A022144 n + (n : ℤ)).toNat

end

end A031916.P105858413830329792

namespace A031916

/-- `A004139(A022144(n)+n)` -/
def P105858413830329792.Spec : Prop :=
  ∀ n, P105858413830329792.a n = A031916 (n + 1)

end A031916

/-! ## A031916.P10521848795682725281

`A006005(2+9*n)`
-/

namespace A031916.P10521848795682725281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (2 + 9 * n)

end

end A031916.P10521848795682725281

namespace A031916

/-- `A006005(2+9*n)` -/
def P10521848795682725281.Spec : Prop :=
  ∀ n, P10521848795682725281.a n = A031916 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P10521848795682725281.correct : P10521848795682725281.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031916] [A031916.P10521848795682725281.a, A031916.P15063341948637863701.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006005, A006005.P1228063357782503489.a, A000007, A000007.P6599383543502402472.a]

end A031916

/-! ## A031916.P15693812451018205312

`A008578(3+9*n)`
-/

namespace A031916.P15693812451018205312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (3 + 9 * n)

end

end A031916.P15693812451018205312

namespace A031916

/-- `A008578(3+9*n)` -/
def P15693812451018205312.Spec : Prop :=
  ∀ n, P15693812451018205312.a n = A031916 (n + 1)

end A031916

/-! ## A031916.P3485891542176055309

`A158611(9*n+4)`
-/

namespace A031916.P3485891542176055309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (9 * n + 4)

end

end A031916.P3485891542176055309

namespace A031916

/-- `A158611(9*n+4)` -/
def P3485891542176055309.Spec : Prop :=
  ∀ n, P3485891542176055309.a n = A031916 (n + 1)

end A031916

/-! ## A031916.P18006002262141747826

`A040976(9*n+2)+2`
-/

namespace A031916.P18006002262141747826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040976 (9 * n + 2) + 2

end

end A031916.P18006002262141747826

namespace A031916

/-- `A040976(9*n+2)+2` -/
def P18006002262141747826.Spec : Prop :=
  ∀ n, P18006002262141747826.a n = A031916 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18006002262141747826.correct : P18006002262141747826.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031916] [A031916.P18006002262141747826.a, A031916.P15063341948637863701.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A040976, A040976.P11599754272797435513.a]

end A031916

/-! ## A031916.P7671976132273231556

`p?[lcm(dr(n), A000040(n+1))]`
-/

namespace A031916.P7671976132273231556
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (SequenceMachineLib.digitalRoot (n : ℤ) : ℤ) (A000040 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A031916.P7671976132273231556

namespace A031916

/-- `p?[lcm(dr(n), A000040(n+1))]` -/
def P7671976132273231556.Spec : Prop :=
  ∀ n, (P7671976132273231556.a n : ℤ) = A031916 (n + 1)

end A031916

/-! ## A031916.P4449702739443490904

`record[root(A000040(n+2), dr(n+1))]`
-/

namespace A031916.P4449702739443490904
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A000040 (n + 2) : ℝ) ^ (1 / (SequenceMachineLib.digitalRoot (n + 1 : ℤ) : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A031916.P4449702739443490904

namespace A031916

/-- `record[root(A000040(n+2), dr(n+1))]` -/
def P4449702739443490904.Spec : Prop :=
  ∀ n, P4449702739443490904.a n = (A031916 (n + 1) : ℝ)

end A031916

/-! ## A031916.P4553943530622151770

`A046022(A281813(n)+n)`
-/

namespace A031916.P4553943530622151770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046022 (A281813 n + (n : ℤ)).toNat

end

end A031916.P4553943530622151770

namespace A031916

/-- `A046022(A281813(n)+n)` -/
def P4553943530622151770.Spec : Prop :=
  ∀ n, P4553943530622151770.a n = A031916 (n + 1)

end A031916

/-! ## A031916.P12811445500516404541

`A008864(A008591(n)+2)-1`
-/

namespace A031916.P12811445500516404541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008864 (A008591 n + 2).toNat - 1

end

end A031916.P12811445500516404541

namespace A031916

/-- `A008864(A008591(n)+2)-1` -/
def P12811445500516404541.Spec : Prop :=
  ∀ n, P12811445500516404541.a n = A031916 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P12811445500516404541.correct : P12811445500516404541.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031916] [A031916.P12811445500516404541.a, A031916.P15063341948637863701.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A008591, A008591.P8937864482545511630.a, A008864, A008864.P9177617808325052279.a]

end A031916

/-! ## A031916.P2176415340869016845

`A063884(2+9*n)`
-/

namespace A031916.P2176415340869016845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063884 (2 + 9 * n)

end

end A031916.P2176415340869016845

namespace A031916

/-- `A063884(2+9*n)` -/
def P2176415340869016845.Spec : Prop :=
  ∀ n, P2176415340869016845.a n = A031916 (n + 1)

end A031916

/-! ## A031916.P9329443686814343991

`A116570(A161705(n))`
-/

namespace A031916.P9329443686814343991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116570 (A161705 n).toNat

end

end A031916.P9329443686814343991

namespace A031916

/-- `A116570(A161705(n))` -/
def P9329443686814343991.Spec : Prop :=
  ∀ n, P9329443686814343991.a n = A031916 (n + 1)

end A031916

/-! ## A031916.P2093087302476745864

`A130008(A242215(n))`
-/

namespace A031916.P2093087302476745864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130008 (A242215 n).toNat

end

end A031916.P2093087302476745864

namespace A031916

/-- `A130008(A242215(n))` -/
def P2093087302476745864.Spec : Prop :=
  ∀ n, P2093087302476745864.a n = A031916 (n + 1)

end A031916

/-! ## A031916.P7269350834889453298

`A073846(A350521(n))`
-/

namespace A031916.P7269350834889453298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073846 (A350521 n).toNat

end

end A031916.P7269350834889453298

namespace A031916

/-- `A073846(A350521(n))` -/
def P7269350834889453298.Spec : Prop :=
  ∀ n, P7269350834889453298.a n = A031916 (n + 1)

end A031916

/-! ## A031916.P102529840873166179

`A109763(A063122(n+1))`
-/

namespace A031916.P102529840873166179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109763 (A063122 (n + 1)).toNat

end

end A031916.P102529840873166179

namespace A031916

/-- `A109763(A063122(n+1))` -/
def P102529840873166179.Spec : Prop :=
  ∀ n, P102529840873166179.a n = A031916 (n + 1)

end A031916

/-!
# A031917: a(n) = prime(10*n-7).

The programs for A031917, the canonical program `A031917.P16203163800877821202` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031917 has offset 1).

The definition of A031917 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(10*(n+1)-7)` (program `A031917.P16203163800877821202`, by `A031917.P16203163800877821202.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A031917.P16203163800877821202

`A000040(10*(n+1)-7)`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A031917

/-- `A000040(10*(n+1)-7)` -/
def P16203163800877821202.Spec : Prop :=
  ∀ n, P16203163800877821202.a n = A031917 (n + 1)

theorem P16203163800877821202.correct : P16203163800877821202.Spec := by
  intro n
  simp only [A031917, Nat.add_sub_cancel]

end A031917

/-! ## A031917.P1049385556639703070

`A031379(Δ[n²])`
-/

namespace A031917.P1049385556639703070
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031379 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A031917.P1049385556639703070

namespace A031917

/-- `A031379(Δ[n²])` -/
def P1049385556639703070.Spec : Prop :=
  ∀ n, P1049385556639703070.a n = A031917 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P1049385556639703070.correct : P1049385556639703070.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031917] [A031917.P1049385556639703070.f1, A031917.P1049385556639703070.a, A031917.P16203163800877821202.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A031379, A031379.P15124732238001696136.a]

end A031917

/-! ## A031917.P17075892286220199777

`A031368(2+5*n)`
-/

namespace A031917.P17075892286220199777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031368 (2 + 5 * n)

end

end A031917.P17075892286220199777

namespace A031917

/-- `A031368(2+5*n)` -/
def P17075892286220199777.Spec : Prop :=
  ∀ n, P17075892286220199777.a n = A031917 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P17075892286220199777.correct : P17075892286220199777.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031917] [A031917.P17075892286220199777.a, A031917.P16203163800877821202.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A031368, A031368.P13740709942306963407.a]

end A031917

/-! ## A031917.P3241574245288837626

`A001749(A017305(n))/4`
-/

namespace A031917.P3241574245288837626
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001749 (A017305 n).toNat : ℚ) / 4

end

end A031917.P3241574245288837626

namespace A031917

/-- `A001749(A017305(n))/4` -/
def P3241574245288837626.Spec : Prop :=
  ∀ n, P3241574245288837626.a n = (A031917 (n + 1) : ℚ)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P3241574245288837626.correct : P3241574245288837626.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031917] [A031917.P3241574245288837626.a, A031917.P16203163800877821202.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001749, A001749.P16106244962881767471.a, A017305, A017305.P18400868229800390008.a]

end A031917

/-! ## A031917.P2198248099318638729

`∩[A031368(n+1), A031379(n+1)]`
-/

namespace A031917.P2198248099318638729
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031368 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031379 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031917.P2198248099318638729

namespace A031917

/-- `∩[A031368(n+1), A031379(n+1)]` -/
def P2198248099318638729.Spec : Prop :=
  ∀ n, (P2198248099318638729.a n : ℤ) = A031917 (n + 1)

end A031917

/-! ## A031917.P10117183072452690171

`∩[A031379(n+1), A324812(n+1)]`
-/

namespace A031917.P10117183072452690171
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031379 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324812 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031917.P10117183072452690171

namespace A031917

/-- `∩[A031379(n+1), A324812(n+1)]` -/
def P10117183072452690171.Spec : Prop :=
  ∀ n, (P10117183072452690171.a n : ℤ) = A031917 (n + 1)

end A031917

/-! ## A031917.P6456463565554057043

`∩[A031379(n+1), A352143(n+1)]`
-/

namespace A031917.P6456463565554057043
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031379 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352143 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031917.P6456463565554057043

namespace A031917

/-- `∩[A031379(n+1), A352143(n+1)]` -/
def P6456463565554057043.Spec : Prop :=
  ∀ n, (P6456463565554057043.a n : ℤ) = A031917 (n + 1)

end A031917

/-! ## A031917.P11719037795228588334

`A108719(A008706(2*n))`
-/

namespace A031917.P11719037795228588334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108719 (A008706 (2 * n)).toNat

end

end A031917.P11719037795228588334

namespace A031917

/-- `A108719(A008706(2*n))` -/
def P11719037795228588334.Spec : Prop :=
  ∀ n, P11719037795228588334.a n = A031917 (n + 1)

end A031917

/-! ## A031917.P4983696831245098411

`A215848(1+10*n)`
-/

namespace A031917.P4983696831245098411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215848 (1 + 10 * n)

end

end A031917.P4983696831245098411

namespace A031917

/-- `A215848(1+10*n)` -/
def P4983696831245098411.Spec : Prop :=
  ∀ n, P4983696831245098411.a n = A031917 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4983696831245098411.correct : P4983696831245098411.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031917] [A031917.P4983696831245098411.a, A031917.P16203163800877821202.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A215848, A215848.P17068717743202425727.a]

end A031917

/-! ## A031917.P18326849673274065261

`A045344(2+n*10)`
-/

namespace A031917.P18326849673274065261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (2 + n * 10)

end

end A031917.P18326849673274065261

namespace A031917

/-- `A045344(2+n*10)` -/
def P18326849673274065261.Spec : Prop :=
  ∀ n, P18326849673274065261.a n = A031917 (n + 1)

end A031917

/-! ## A031917.P10312919097536694703

`A065091(2+10*n)`
-/

namespace A031917.P10312919097536694703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (2 + 10 * n)

end

end A031917.P10312919097536694703

namespace A031917

/-- `A065091(2+10*n)` -/
def P10312919097536694703.Spec : Prop :=
  ∀ n, P10312919097536694703.a n = A031917 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P10312919097536694703.correct : P10312919097536694703.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031917] [A031917.P10312919097536694703.a, A031917.P16203163800877821202.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A065091, A065091.P6971844946592549357.a]

end A031917

/-! ## A031917.P8802434956552806574

`A006005(3+10*n)`
-/

namespace A031917.P8802434956552806574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (3 + 10 * n)

end

end A031917.P8802434956552806574

namespace A031917

/-- `A006005(3+10*n)` -/
def P8802434956552806574.Spec : Prop :=
  ∀ n, P8802434956552806574.a n = A031917 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P8802434956552806574.correct : P8802434956552806574.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031917] [A031917.P8802434956552806574.a, A031917.P16203163800877821202.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006005, A006005.P1228063357782503489.a, A000007, A000007.P6599383543502402472.a]

end A031917

/-! ## A031917.P9718287036805212960

`A008578(4+10*n)`
-/

namespace A031917.P9718287036805212960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (4 + 10 * n)

end

end A031917.P9718287036805212960

namespace A031917

/-- `A008578(4+10*n)` -/
def P9718287036805212960.Spec : Prop :=
  ∀ n, P9718287036805212960.a n = A031917 (n + 1)

end A031917

/-! ## A031917.P14905426853399906209

`A046022(5*(2*n+1))`
-/

namespace A031917.P14905426853399906209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046022 (5 * (2 * n + 1))

end

end A031917.P14905426853399906209

namespace A031917

/-- `A046022(5*(2*n+1))` -/
def P14905426853399906209.Spec : Prop :=
  ∀ n, P14905426853399906209.a n = A031917 (n + 1)

end A031917

/-! ## A031917.P13730211393053211781

`A158611(5*(2*n+1))`
-/

namespace A031917.P13730211393053211781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (5 * (2 * n + 1))

end

end A031917.P13730211393053211781

namespace A031917

/-- `A158611(5*(2*n+1))` -/
def P13730211393053211781.Spec : Prop :=
  ∀ n, P13730211393053211781.a n = A031917 (n + 1)

end A031917

/-! ## A031917.P7011905372652855720

`A335402(5*(2*n+1))`
-/

namespace A031917.P7011905372652855720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335402 (5 * (2 * n + 1))

end

end A031917.P7011905372652855720

namespace A031917

/-- `A335402(5*(2*n+1))` -/
def P7011905372652855720.Spec : Prop :=
  ∀ n, P7011905372652855720.a n = A031917 (n + 1)

end A031917

/-! ## A031917.P9450211345618929839

`A006093(10*n+3)+1`
-/

namespace A031917.P9450211345618929839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (10 * n + 3) + 1

end

end A031917.P9450211345618929839

namespace A031917

/-- `A006093(10*n+3)+1` -/
def P9450211345618929839.Spec : Prop :=
  ∀ n, P9450211345618929839.a n = A031917 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9450211345618929839.correct : P9450211345618929839.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031917] [A031917.P9450211345618929839.a, A031917.P16203163800877821202.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006093, A006093.P2906174024863549003.a]

end A031917

/-! ## A031917.P11423468850681034326

`A040976(10*n+3)+2`
-/

namespace A031917.P11423468850681034326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040976 (10 * n + 3) + 2

end

end A031917.P11423468850681034326

namespace A031917

/-- `A040976(10*n+3)+2` -/
def P11423468850681034326.Spec : Prop :=
  ∀ n, P11423468850681034326.a n = A031917 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11423468850681034326.correct : P11423468850681034326.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031917] [A031917.P11423468850681034326.a, A031917.P16203163800877821202.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A040976, A040976.P11599754272797435513.a]

end A031917

/-! ## A031917.P8650728820745540413

`A175216(7*n+3+3*n)-1`
-/

namespace A031917.P8650728820745540413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175216 (7 * n + 3 + 3 * n) - 1

end

end A031917.P8650728820745540413

namespace A031917

/-- `A175216(7*n+3+3*n)-1` -/
def P8650728820745540413.Spec : Prop :=
  ∀ n, P8650728820745540413.a n = A031917 (n + 1)

end A031917

/-! ## A031917.P10753799169807693197

`A213642(A017197(n)+n)`
-/

namespace A031917.P10753799169807693197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213642 (A017197 n + (n : ℤ)).toNat

end

end A031917.P10753799169807693197

namespace A031917

/-- `A213642(A017197(n)+n)` -/
def P10753799169807693197.Spec : Prop :=
  ∀ n, P10753799169807693197.a n = A031917 (n + 1)

end A031917

/-!
# A031918: a(n) = prime(9*n-8).

The programs for A031918, the canonical program `A031918.P3407115391358579549` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031918 has offset 1).

The definition of A031918 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(9*n+1)` (program `A031918.P3407115391358579549`, by `A031918.P3407115391358579549.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A031918.P3407115391358579549

`A000040(9*n+1)`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A031918

/-- `A000040(9*n+1)` -/
def P3407115391358579549.Spec : Prop :=
  ∀ n, P3407115391358579549.a n = A031918 (n + 1)

theorem P3407115391358579549.correct : P3407115391358579549.Spec := by
  intro n
  simp only [A031918, Nat.add_sub_cancel]

end A031918

/-! ## A031918.P13247071671345954820

`A000040(9*(n+1)-8)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A031918.P13247071671345954820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (9 * (n + 1) - 8)

end

end A031918.P13247071671345954820

namespace A031918

/-- `A000040(9*(n+1)-8)` -/
def P13247071671345954820.Spec : Prop :=
  ∀ n, P13247071671345954820.a n = A031918 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13247071671345954820.correct : P13247071671345954820.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031918] [A031918.P13247071671345954820.a, A031918.P3407115391358579549.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a]

end A031918

/-! ## A031918.P9034610757560672531

`A031377(1+3*n)`
-/

namespace A031918.P9034610757560672531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031377 (1 + 3 * n)

end

end A031918.P9034610757560672531

namespace A031918

/-- `A031377(1+3*n)` -/
def P9034610757560672531.Spec : Prop :=
  ∀ n, P9034610757560672531.a n = A031918 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9034610757560672531.correct : P9034610757560672531.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031918] [A031918.P9034610757560672531.a, A031918.P3407115391358579549.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A031377, A031377.P14585949674201147163.a]

end A031918

/-! ## A031918.P6090250145587958557

`A161847(1+9*n)`
-/

namespace A031918.P6090250145587958557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161847 (1 + 9 * n)

end

end A031918.P6090250145587958557

namespace A031918

/-- `A161847(1+9*n)` -/
def P6090250145587958557.Spec : Prop :=
  ∀ n, P6090250145587958557.a n = A031918 (n + 1)

end A031918

/-! ## A031918.P13361457926747597040

`sqrt(A001248(9*n+1))`
-/

namespace A031918.P13361457926747597040
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A001248 (9 * n + 1) : ℝ)

end

end A031918.P13361457926747597040

namespace A031918

/-- `sqrt(A001248(9*n+1))` -/
def P13361457926747597040.Spec : Prop :=
  ∀ n, P13361457926747597040.a n = (A031918 (n + 1) : ℝ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13361457926747597040.correct : P13361457926747597040.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031918] [A031918.P13361457926747597040.a, A031918.P3407115391358579549.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001248, A001248.P16278241061688229202.a]

end A031918

/-! ## A031918.P1641146161924023185

`A008864(9*n+1)-1`
-/

namespace A031918.P1641146161924023185
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008864 (9 * n + 1) - 1

end

end A031918.P1641146161924023185

namespace A031918

/-- `A008864(9*n+1)-1` -/
def P1641146161924023185.Spec : Prop :=
  ∀ n, P1641146161924023185.a n = A031918 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1641146161924023185.correct : P1641146161924023185.Spec := by
  sequence_tactic Tactics.unfold_references [A031918] [A031918.P1641146161924023185.a, A031918.P3407115391358579549.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A008864, A008864.P9177617808325052279.a] {features := []}

end A031918

/-! ## A031918.P13598283824856478745

`A040976(9*n+1)+2`
-/

namespace A031918.P13598283824856478745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040976 (9 * n + 1) + 2

end

end A031918.P13598283824856478745

namespace A031918

/-- `A040976(9*n+1)+2` -/
def P13598283824856478745.Spec : Prop :=
  ∀ n, P13598283824856478745.a n = A031918 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13598283824856478745.correct : P13598283824856478745.Spec := by
  sequence_tactic Tactics.unfold_references [A031918] [A031918.P13598283824856478745.a, A031918.P3407115391358579549.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A040976, A040976.P11599754272797435513.a] {features := []}

end A031918

/-! ## A031918.P5919894869099751128

`record[root(A000040(n+1), dr(n+1))]`
-/

namespace A031918.P5919894869099751128
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A000040 (n + 1) : ℝ) ^ (1 / (SequenceMachineLib.digitalRoot (n + 1 : ℤ) : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A031918.P5919894869099751128

namespace A031918

/-- `record[root(A000040(n+1), dr(n+1))]` -/
def P5919894869099751128.Spec : Prop :=
  ∀ n, P5919894869099751128.a n = (A031918 (n + 1) : ℝ)

end A031918

/-! ## A031918.P7873889224212714113

`A045319(A022144(n)+n)`
-/

namespace A031918.P7873889224212714113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (A022144 n + (n : ℤ)).toNat

end

end A031918.P7873889224212714113

namespace A031918

/-- `A045319(A022144(n)+n)` -/
def P7873889224212714113.Spec : Prop :=
  ∀ n, P7873889224212714113.a n = A031918 (n + 1)

end A031918

/-! ## A031918.P1454020867887238080

`A045344(A008574(2*n)+n)`
-/

namespace A031918.P1454020867887238080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (A008574 (2 * n) + (n : ℤ)).toNat

end

end A031918.P1454020867887238080

namespace A031918

/-- `A045344(A008574(2*n)+n)` -/
def P1454020867887238080.Spec : Prop :=
  ∀ n, P1454020867887238080.a n = A031918 (n + 1)

end A031918

/-! ## A031918.P2405142225613702660

`record[A000040(A317311(n+1)-n)]`
-/

namespace A031918.P2405142225613702660
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A317311 (n + 1) - (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A031918.P2405142225613702660

namespace A031918

/-- `record[A000040(A317311(n+1)-n)]` -/
def P2405142225613702660.Spec : Prop :=
  ∀ n, P2405142225613702660.a n = A031918 (n + 1)

end A031918

/-! ## A031918.P17318028896597833261

`A008578(2+9*n)`
-/

namespace A031918.P17318028896597833261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (2 + 9 * n)

end

end A031918.P17318028896597833261

namespace A031918

/-- `A008578(2+9*n)` -/
def P17318028896597833261.Spec : Prop :=
  ∀ n, P17318028896597833261.a n = A031918 (n + 1)

end A031918

/-! ## A031918.P6108790852059326088

`A182986(2+9*n)`
-/

namespace A031918.P6108790852059326088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (2 + 9 * n)

end

end A031918.P6108790852059326088

namespace A031918

/-- `A182986(2+9*n)` -/
def P6108790852059326088.Spec : Prop :=
  ∀ n, P6108790852059326088.a n = A031918 (n + 1)

end A031918

/-! ## A031918.P2391068498377367320

`A158611(9*n+3)`
-/

namespace A031918.P2391068498377367320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (9 * n + 3)

end

end A031918.P2391068498377367320

namespace A031918

/-- `A158611(9*n+3)` -/
def P2391068498377367320.Spec : Prop :=
  ∀ n, P2391068498377367320.a n = A031918 (n + 1)

end A031918

/-! ## A031918.P14219297238307169918

`A175787(A133653(2*n+1)+n)`
-/

namespace A031918.P14219297238307169918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175787 (A133653 (2 * n + 1) + (n : ℤ)).toNat

end

end A031918.P14219297238307169918

namespace A031918

/-- `A175787(A133653(2*n+1)+n)` -/
def P14219297238307169918.Spec : Prop :=
  ∀ n, P14219297238307169918.a n = A031918 (n + 1)

end A031918

/-! ## A031918.P1545698398448154296

`p?[dr(n)*record[A006530(n+1)]]`
-/

namespace A031918.P1545698398448154296
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.digitalRoot (n : ℤ) : ℤ) * f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A031918.P1545698398448154296

namespace A031918

/-- `p?[dr(n)*record[A006530(n+1)]]` -/
def P1545698398448154296.Spec : Prop :=
  ∀ n, P1545698398448154296.a n = A031918 (n + 1)

end A031918

/-! ## A031918.P11712761022757723298

`p?[dr(n)*record[A020639(n+1)]]`
-/

namespace A031918.P11712761022757723298
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.digitalRoot (n : ℤ) : ℤ) * f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A031918.P11712761022757723298

namespace A031918

/-- `p?[dr(n)*record[A020639(n+1)]]` -/
def P11712761022757723298.Spec : Prop :=
  ∀ n, P11712761022757723298.a n = A031918 (n + 1)

end A031918

/-! ## A031918.P4112073277559247405

`A067747(A161705(n))`
-/

namespace A031918.P4112073277559247405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067747 (A161705 n).toNat

end

end A031918.P4112073277559247405

namespace A031918

/-- `A067747(A161705(n))` -/
def P4112073277559247405.Spec : Prop :=
  ∀ n, P4112073277559247405.a n = A031918 (n + 1)

end A031918

/-! ## A031918.P12714529158909871581

`A130008(A298035(n+1))`
-/

namespace A031918.P12714529158909871581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130008 (A298035 (n + 1)).toNat

end

end A031918.P12714529158909871581

namespace A031918

/-- `A130008(A298035(n+1))` -/
def P12714529158909871581.Spec : Prop :=
  ∀ n, P12714529158909871581.a n = A031918 (n + 1)

end A031918

/-! ## A031918.P15888494201749171738

`A181363(A270700(n))`
-/

namespace A031918.P15888494201749171738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181363 (A270700 n).toNat

end

end A031918.P15888494201749171738

namespace A031918

/-- `A181363(A270700(n))` -/
def P15888494201749171738.Spec : Prop :=
  ∀ n, P15888494201749171738.a n = A031918 (n + 1)

end A031918

/-!
# A031919: a(n) = prime(10*n-8).

The programs for A031919, the canonical program `A031919.P2693496979112551214` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031919 has offset 1).

The definition of A031919 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(10*(n+1)-8)` (program `A031919.P2693496979112551214`, by `A031919.P2693496979112551214.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A031919.P2693496979112551214

`A000040(10*(n+1)-8)`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A031919

/-- `A000040(10*(n+1)-8)` -/
def P2693496979112551214.Spec : Prop :=
  ∀ n, P2693496979112551214.a n = A031919 (n + 1)

theorem P2693496979112551214.correct : P2693496979112551214.Spec := by
  intro n
  simp only [A031919, Nat.add_sub_cancel]

end A031919

/-! ## A031919.P13054409828586966924

`A031386(Δ[n²])`
-/

namespace A031919.P13054409828586966924
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031386 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A031919.P13054409828586966924

namespace A031919

/-- `A031386(Δ[n²])` -/
def P13054409828586966924.Spec : Prop :=
  ∀ n, P13054409828586966924.a n = A031919 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P13054409828586966924.correct : P13054409828586966924.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031919] [A031919.P13054409828586966924.f1, A031919.P13054409828586966924.a, A031919.P2693496979112551214.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A031386, A031386.P1746595684013913662.a]

end A031919

/-! ## A031919.P12543153303074021264

`A031215(1+5*n)`
-/

namespace A031919.P12543153303074021264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031215 (1 + 5 * n)

end

end A031919.P12543153303074021264

namespace A031919

/-- `A031215(1+5*n)` -/
def P12543153303074021264.Spec : Prop :=
  ∀ n, P12543153303074021264.a n = A031919 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P12543153303074021264.correct : P12543153303074021264.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031919] [A031919.P12543153303074021264.a, A031919.P2693496979112551214.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A031215, A031215.P2952175553723239727.a]

end A031919

/-! ## A031919.P7921389069182641835

`∩[A031215(n+1), A031386(n+1)]`
-/

namespace A031919.P7921389069182641835
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031215 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031386 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031919.P7921389069182641835

namespace A031919

/-- `∩[A031215(n+1), A031386(n+1)]` -/
def P7921389069182641835.Spec : Prop :=
  ∀ n, (P7921389069182641835.a n : ℤ) = A031919 (n + 1)

end A031919

/-! ## A031919.P12243858784829094991

`∩[A031386(n+1), A066207(n+1)]`
-/

namespace A031919.P12243858784829094991
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031386 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066207 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031919.P12243858784829094991

namespace A031919

/-- `∩[A031386(n+1), A066207(n+1)]` -/
def P12243858784829094991.Spec : Prop :=
  ∀ n, (P12243858784829094991.a n : ℤ) = A031919 (n + 1)

end A031919

/-! ## A031919.P14113076899595788907

`A004139(A008706(2*n))`
-/

namespace A031919.P14113076899595788907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (A008706 (2 * n)).toNat

end

end A031919.P14113076899595788907

namespace A031919

/-- `A004139(A008706(2*n))` -/
def P14113076899595788907.Spec : Prop :=
  ∀ n, P14113076899595788907.a n = A031919 (n + 1)

end A031919

/-! ## A031919.P4780966398528731363

`A065091(1+10*n)`
-/

namespace A031919.P4780966398528731363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (1 + 10 * n)

end

end A031919.P4780966398528731363

namespace A031919

/-- `A065091(1+10*n)` -/
def P4780966398528731363.Spec : Prop :=
  ∀ n, P4780966398528731363.a n = A031919 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4780966398528731363.correct : P4780966398528731363.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031919] [A031919.P4780966398528731363.a, A031919.P2693496979112551214.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A065091, A065091.P6971844946592549357.a]

end A031919

/-! ## A031919.P13598502614070015471

`A006005(2+10*n)`
-/

namespace A031919.P13598502614070015471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (2 + 10 * n)

end

end A031919.P13598502614070015471

namespace A031919

/-- `A006005(2+10*n)` -/
def P13598502614070015471.Spec : Prop :=
  ∀ n, P13598502614070015471.a n = A031919 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P13598502614070015471.correct : P13598502614070015471.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031919] [A031919.P13598502614070015471.a, A031919.P2693496979112551214.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006005, A006005.P1228063357782503489.a, A000007, A000007.P6599383543502402472.a]

end A031919

/-! ## A031919.P1168482402503332934

`A161847(2+n*10)`
-/

namespace A031919.P1168482402503332934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161847 (2 + n * 10)

end

end A031919.P1168482402503332934

namespace A031919

/-- `A161847(2+n*10)` -/
def P1168482402503332934.Spec : Prop :=
  ∀ n, P1168482402503332934.a n = A031919 (n + 1)

end A031919

/-! ## A031919.P11286057194887645289

`A273960(2+10*n)`
-/

namespace A031919.P11286057194887645289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273960 (2 + 10 * n)

end

end A031919.P11286057194887645289

namespace A031919

/-- `A273960(2+10*n)` -/
def P11286057194887645289.Spec : Prop :=
  ∀ n, P11286057194887645289.a n = A031919 (n + 1)

end A031919

/-! ## A031919.P17062052189260337276

`A008578(3+10*n)`
-/

namespace A031919.P17062052189260337276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (3 + 10 * n)

end

end A031919.P17062052189260337276

namespace A031919

/-- `A008578(3+10*n)` -/
def P17062052189260337276.Spec : Prop :=
  ∀ n, P17062052189260337276.a n = A031919 (n + 1)

end A031919

/-! ## A031919.P9845735504599395778

`A158611(10*n+4)`
-/

namespace A031919.P9845735504599395778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (10 * n + 4)

end

end A031919.P9845735504599395778

namespace A031919

/-- `A158611(10*n+4)` -/
def P9845735504599395778.Spec : Prop :=
  ∀ n, P9845735504599395778.a n = A031919 (n + 1)

end A031919

/-! ## A031919.P7107926941753123784

`A040976(10*n+2)+2`
-/

namespace A031919.P7107926941753123784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040976 (10 * n + 2) + 2

end

end A031919.P7107926941753123784

namespace A031919

/-- `A040976(10*n+2)+2` -/
def P7107926941753123784.Spec : Prop :=
  ∀ n, P7107926941753123784.a n = A031919 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7107926941753123784.correct : P7107926941753123784.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031919] [A031919.P7107926941753123784.a, A031919.P2693496979112551214.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A040976, A040976.P11599754272797435513.a]

end A031919

/-! ## A031919.P17370092547170181544

`A045319(A008706(2*n)+1)`
-/

namespace A031919.P17370092547170181544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (A008706 (2 * n) + 1).toNat

end

end A031919.P17370092547170181544

namespace A031919

/-- `A045319(A008706(2*n)+1)` -/
def P17370092547170181544.Spec : Prop :=
  ∀ n, P17370092547170181544.a n = A031919 (n + 1)

end A031919

/-! ## A031919.P6203383706601951509

`record[A000040(A125886(n+1)+1)]`
-/

namespace A031919.P6203383706601951509
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A125886 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A031919.P6203383706601951509

namespace A031919

/-- `record[A000040(A125886(n+1)+1)]` -/
def P6203383706601951509.Spec : Prop :=
  ∀ n, P6203383706601951509.a n = A031919 (n + 1)

end A031919

/-! ## A031919.P10288518946104840941

`record[A000040(A308232(n+1)+1)]`
-/

namespace A031919.P10288518946104840941
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A308232 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A031919.P10288518946104840941

namespace A031919

/-- `record[A000040(A308232(n+1)+1)]` -/
def P10288518946104840941.Spec : Prop :=
  ∀ n, P10288518946104840941.a n = A031919 (n + 1)

end A031919

/-! ## A031919.P14582564030091154601

`∩[A031386(n+1), A258117(n+1)]`
-/

namespace A031919.P14582564030091154601
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031386 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258117 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031919.P14582564030091154601

namespace A031919

/-- `∩[A031386(n+1), A258117(n+1)]` -/
def P14582564030091154601.Spec : Prop :=
  ∀ n, (P14582564030091154601.a n : ℤ) = A031919 (n + 1)

end A031919

/-! ## A031919.P12150004546523326912

`∩[A031386(n+1), A352140(n+1)]`
-/

namespace A031919.P12150004546523326912
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031386 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352140 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031919.P12150004546523326912

namespace A031919

/-- `∩[A031386(n+1), A352140(n+1)]` -/
def P12150004546523326912.Spec : Prop :=
  ∀ n, (P12150004546523326912.a n : ℤ) = A031919 (n + 1)

end A031919

/-! ## A031919.P8298904375061550830

`∩[A031386(n+1), A341447(n+1)]`
-/

namespace A031919.P8298904375061550830
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031386 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341447 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031919.P8298904375061550830

namespace A031919

/-- `∩[A031386(n+1), A341447(n+1)]` -/
def P8298904375061550830.Spec : Prop :=
  ∀ n, (P8298904375061550830.a n : ℤ) = A031919 (n + 1)

end A031919

/-! ## A031919.P17344921912839886853

`∩[A031386(n+1), A332812(n+1)]`
-/

namespace A031919.P17344921912839886853
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031386 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332812 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031919.P17344921912839886853

namespace A031919

/-- `∩[A031386(n+1), A332812(n+1)]` -/
def P17344921912839886853.Spec : Prop :=
  ∀ n, (P17344921912839886853.a n : ℤ) = A031919 (n + 1)

end A031919

/-!
# A031920: a(n) = prime(10*n-9).

The programs for A031920, the canonical program `A031920.P17065285945563408160` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031920 has offset 1).

The definition of A031920 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(10*n+1)` (program `A031920.P17065285945563408160`, by `A031920.P17065285945563408160.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A031920.P17065285945563408160

`A000040(10*n+1)`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A031920

/-- `A000040(10*n+1)` -/
def P17065285945563408160.Spec : Prop :=
  ∀ n, P17065285945563408160.a n = A031920 (n + 1)

theorem P17065285945563408160.correct : P17065285945563408160.Spec := by
  intro n
  simp only [A031920, Nat.add_sub_cancel]

end A031920

/-! ## A031920.P10463518935883623604

`A000040(10*(n+1)-9)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A031920.P10463518935883623604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (10 * (n + 1) - 9)

end

end A031920.P10463518935883623604

namespace A031920

/-- `A000040(10*(n+1)-9)` -/
def P10463518935883623604.Spec : Prop :=
  ∀ n, P10463518935883623604.a n = A031920 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10463518935883623604.correct : P10463518935883623604.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031920] [A031920.P10463518935883623604.a, A031920.P17065285945563408160.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a]

end A031920

/-! ## A031920.P6425321281668606651

`A031392(Δ[n²])`
-/

namespace A031920.P6425321281668606651
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031392 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A031920.P6425321281668606651

namespace A031920

/-- `A031392(Δ[n²])` -/
def P6425321281668606651.Spec : Prop :=
  ∀ n, P6425321281668606651.a n = A031920 (n + 1)

end A031920

/-! ## A031920.P8932691526582006413

`A031368(1+5*n)`
-/

namespace A031920.P8932691526582006413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031368 (1 + 5 * n)

end

end A031920.P8932691526582006413

namespace A031920

/-- `A031368(1+5*n)` -/
def P8932691526582006413.Spec : Prop :=
  ∀ n, P8932691526582006413.a n = A031920 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8932691526582006413.correct : P8932691526582006413.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031920] [A031920.P8932691526582006413.a, A031920.P17065285945563408160.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A031368, A031368.P13740709942306963407.a]

end A031920

/-! ## A031920.P13783801625221442479

`A001749(A017281(n))/4`
-/

namespace A031920.P13783801625221442479
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001749 (A017281 n).toNat : ℚ) / 4

end

end A031920.P13783801625221442479

namespace A031920

/-- `A001749(A017281(n))/4` -/
def P13783801625221442479.Spec : Prop :=
  ∀ n, P13783801625221442479.a n = (A031920 (n + 1) : ℚ)

end A031920

/-! ## A031920.P9821611999085383334

`∩[A031368(n+1), A031392(n+1)]`
-/

namespace A031920.P9821611999085383334
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031368 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031392 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031920.P9821611999085383334

namespace A031920

/-- `∩[A031368(n+1), A031392(n+1)]` -/
def P9821611999085383334.Spec : Prop :=
  ∀ n, (P9821611999085383334.a n : ℤ) = A031920 (n + 1)

end A031920

/-! ## A031920.P11831345765792986760

`∩[A031392(n+1), A324812(n+1)]`
-/

namespace A031920.P11831345765792986760
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031392 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324812 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031920.P11831345765792986760

namespace A031920

/-- `∩[A031392(n+1), A324812(n+1)]` -/
def P11831345765792986760.Spec : Prop :=
  ∀ n, (P11831345765792986760.a n : ℤ) = A031920 (n + 1)

end A031920

/-! ## A031920.P14279275875205512147

`∩[A031392(n+1), A352143(n+1)]`
-/

namespace A031920.P14279275875205512147
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031392 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352143 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031920.P14279275875205512147

namespace A031920

/-- `∩[A031392(n+1), A352143(n+1)]` -/
def P14279275875205512147.Spec : Prop :=
  ∀ n, (P14279275875205512147.a n : ℤ) = A031920 (n + 1)

end A031920

/-! ## A031920.P4645192710093975230

`A045319(A008706(2*n))`
-/

namespace A031920.P4645192710093975230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (A008706 (2 * n)).toNat

end

end A031920.P4645192710093975230

namespace A031920

/-- `A045319(A008706(2*n))` -/
def P4645192710093975230.Spec : Prop :=
  ∀ n, P4645192710093975230.a n = A031920 (n + 1)

end A031920

/-! ## A031920.P11841196216170490067

`A161847(10*n+1)`
-/

namespace A031920.P11841196216170490067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161847 (10 * n + 1)

end

end A031920.P11841196216170490067

namespace A031920

/-- `A161847(10*n+1)` -/
def P11841196216170490067.Spec : Prop :=
  ∀ n, P11841196216170490067.a n = A031920 (n + 1)

end A031920

/-! ## A031920.P11576975190777467758

`A008578(2+10*n)`
-/

namespace A031920.P11576975190777467758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (2 + 10 * n)

end

end A031920.P11576975190777467758

namespace A031920

/-- `A008578(2+10*n)` -/
def P11576975190777467758.Spec : Prop :=
  ∀ n, P11576975190777467758.a n = A031920 (n + 1)

end A031920

/-! ## A031920.P637960728999161846

`A040976(10*n+1)+2`
-/

namespace A031920.P637960728999161846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040976 (10 * n + 1) + 2

end

end A031920.P637960728999161846

namespace A031920

/-- `A040976(10*n+1)+2` -/
def P637960728999161846.Spec : Prop :=
  ∀ n, P637960728999161846.a n = A031920 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P637960728999161846.correct : P637960728999161846.Spec := by
  sequence_tactic Tactics.unfold_references [A031920] [A031920.P637960728999161846.a, A031920.P17065285945563408160.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A040976, A040976.P11599754272797435513.a] {features := []}

end A031920

/-! ## A031920.P4509874518074127282

`A158611(A017305(n))`
-/

namespace A031920.P4509874518074127282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (A017305 n).toNat

end

end A031920.P4509874518074127282

namespace A031920

/-- `A158611(A017305(n))` -/
def P4509874518074127282.Spec : Prop :=
  ∀ n, P4509874518074127282.a n = A031920 (n + 1)

end A031920

/-! ## A031920.P12643052822367782265

`record[A000040(A125886(n+1))]`
-/

namespace A031920.P12643052822367782265
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A125886 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A031920.P12643052822367782265

namespace A031920

/-- `record[A000040(A125886(n+1))]` -/
def P12643052822367782265.Spec : Prop :=
  ∀ n, P12643052822367782265.a n = A031920 (n + 1)

end A031920

/-! ## A031920.P2865605181816631259

`record[A000040(A308232(n+1))]`
-/

namespace A031920.P2865605181816631259
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A308232 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A031920.P2865605181816631259

namespace A031920

/-- `record[A000040(A308232(n+1))]` -/
def P2865605181816631259.Spec : Prop :=
  ∀ n, P2865605181816631259.a n = A031920 (n + 1)

end A031920

/-! ## A031920.P14030367058105760530

`A006093(A008592(n)+1)+1`
-/

namespace A031920.P14030367058105760530
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (A008592 n + 1).toNat + 1

end

end A031920.P14030367058105760530

namespace A031920

/-- `A006093(A008592(n)+1)+1` -/
def P14030367058105760530.Spec : Prop :=
  ∀ n, P14030367058105760530.a n = A031920 (n + 1)

end A031920

/-! ## A031920.P6700278830819476377

`record[A000040(A317312(n+1)-n)]`
-/

namespace A031920.P6700278830819476377
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A317312 (n + 1) - (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A031920.P6700278830819476377

namespace A031920

/-- `record[A000040(A317312(n+1)-n)]` -/
def P6700278830819476377.Spec : Prop :=
  ∀ n, P6700278830819476377.a n = A031920 (n + 1)

end A031920

/-! ## A031920.P10927640822281344814

`∩[A031392(n+1), A300272(n+1)]`
-/

namespace A031920.P10927640822281344814
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031392 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300272 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031920.P10927640822281344814

namespace A031920

/-- `∩[A031392(n+1), A300272(n+1)]` -/
def P10927640822281344814.Spec : Prop :=
  ∀ n, (P10927640822281344814.a n : ℤ) = A031920 (n + 1)

end A031920

/-! ## A031920.P856301851928393009

`∩[A031392(n+1), A258116(n+1)]`
-/

namespace A031920.P856301851928393009
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031392 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258116 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031920.P856301851928393009

namespace A031920

/-- `∩[A031392(n+1), A258116(n+1)]` -/
def P856301851928393009.Spec : Prop :=
  ∀ n, (P856301851928393009.a n : ℤ) = A031920 (n + 1)

end A031920

/-! ## A031920.P4494914410211112898

`∩[A031392(n+1), A324926(n+1)]`
-/

namespace A031920.P4494914410211112898
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031392 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324926 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031920.P4494914410211112898

namespace A031920

/-- `∩[A031392(n+1), A324926(n+1)]` -/
def P4494914410211112898.Spec : Prop :=
  ∀ n, (P4494914410211112898.a n : ℤ) = A031920 (n + 1)

end A031920

/-!
# A031921: a(n) = prime(100*n).

The programs for A031921, the canonical program `A031921.P2056514017314215111` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031921 has offset 1).

The definition of A031921 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(100*(n+1))` (program `A031921.P2056514017314215111`, by `A031921.P2056514017314215111.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A031921.P2056514017314215111

`A000040(100*(n+1))`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A031921

/-- `A000040(100*(n+1))` -/
def P2056514017314215111.Spec : Prop :=
  ∀ n, P2056514017314215111.a n = A031921 (n + 1)

theorem P2056514017314215111.correct : P2056514017314215111.Spec := by
  intro n
  simp only [A031921, Nat.add_sub_cancel]

end A031921

/-! ## A031921.P7826026386847505930

`A031343(10*(n+1))`
-/

namespace A031921.P7826026386847505930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031343 (10 * (n + 1))

end

end A031921.P7826026386847505930

namespace A031921

/-- `A031343(10*(n+1))` -/
def P7826026386847505930.Spec : Prop :=
  ∀ n, P7826026386847505930.a n = A031921 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P7826026386847505930.correct : P7826026386847505930.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031921] [A031921.P7826026386847505930.a, A031921.P2056514017314215111.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A031343, A031343.P4744976987974907385.a]

end A031921

/-! ## A031921.P1937210559218752396

`A031338(4*5*(n+1))`
-/

namespace A031921.P1937210559218752396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031338 (4 * (5 * (n + 1)))

end

end A031921.P1937210559218752396

namespace A031921

/-- `A031338(4*5*(n+1))` -/
def P1937210559218752396.Spec : Prop :=
  ∀ n, P1937210559218752396.a n = A031921 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P1937210559218752396.correct : P1937210559218752396.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031921] [A031921.P1937210559218752396.a, A031921.P2056514017314215111.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A031338, A031338.P10894287961732410553.a]

end A031921

/-! ## A031921.P7055985215696926422

`A031337(5*5*(n+1))`
-/

namespace A031921.P7055985215696926422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031337 (5 * (5 * (n + 1)))

end

end A031921.P7055985215696926422

namespace A031921

/-- `A031337(5*5*(n+1))` -/
def P7055985215696926422.Spec : Prop :=
  ∀ n, P7055985215696926422.a n = A031921 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P7055985215696926422.correct : P7055985215696926422.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031921] [A031921.P7055985215696926422.a, A031921.P2056514017314215111.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A031337, A031337.P9914527934000565798.a]

end A031921

/-! ## A031921.P6550819012195525690

`A031215(50*(n+1))`
-/

namespace A031921.P6550819012195525690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031215 (50 * (n + 1))

end

end A031921.P6550819012195525690

namespace A031921

/-- `A031215(50*(n+1))` -/
def P6550819012195525690.Spec : Prop :=
  ∀ n, P6550819012195525690.a n = A031921 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P6550819012195525690.correct : P6550819012195525690.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031921] [A031921.P6550819012195525690.a, A031921.P2056514017314215111.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A031215, A031215.P2952175553723239727.a]

end A031921

/-! ## A031921.P883025242753430001

`A060191(A008607(2*(n+1))-1)`
-/

namespace A031921.P883025242753430001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060191 (A008607 (2 * (n + 1)) - 1).toNat

end

end A031921.P883025242753430001

namespace A031921

/-- `A060191(A008607(2*(n+1))-1)` -/
def P883025242753430001.Spec : Prop :=
  ∀ n, P883025242753430001.a n = A031921 (n + 1)

end A031921

/-! ## A031921.P1008118195255235054

`A001749(A158128(n+1)-1)/4`
-/

namespace A031921.P1008118195255235054
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001749 (A158128 (n + 1) - 1).toNat : ℚ) / 4

end

end A031921.P1008118195255235054

namespace A031921

/-- `A001749(A158128(n+1)-1)/4` -/
def P1008118195255235054.Spec : Prop :=
  ∀ n, P1008118195255235054.a n = (A031921 (n + 1) : ℚ)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P1008118195255235054.correct : P1008118195255235054.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031921] [A031921.P1008118195255235054.a, A031921.P2056514017314215111.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001749, A001749.P16106244962881767471.a, A158128, A158128.P10427486004682123714.a]

end A031921

/-! ## A031921.P12624107555478302474

`A065091(A158128(n+1)-2)`
-/

namespace A031921.P12624107555478302474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (A158128 (n + 1) - 2).toNat

end

end A031921.P12624107555478302474

namespace A031921

/-- `A065091(A158128(n+1)-2)` -/
def P12624107555478302474.Spec : Prop :=
  ∀ n, P12624107555478302474.a n = A031921 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P12624107555478302474.correct : P12624107555478302474.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031921] [A031921.P12624107555478302474.a, A031921.P2056514017314215111.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A065091, A065091.P6971844946592549357.a, A158128, A158128.P10427486004682123714.a]

end A031921

/-! ## A031921.P4631657370860502957

`A008578(A158128(n+1))`
-/

namespace A031921.P4631657370860502957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A158128 (n + 1)).toNat

end

end A031921.P4631657370860502957

namespace A031921

/-- `A008578(A158128(n+1))` -/
def P4631657370860502957.Spec : Prop :=
  ∀ n, P4631657370860502957.a n = A031921 (n + 1)

end A031921

/-! ## A031921.P12081606829194225037

`A066050(A102439(n+1))`
-/

namespace A031921.P12081606829194225037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066050 (A102439 (n + 1)).toNat

end

end A031921.P12081606829194225037

namespace A031921

/-- `A066050(A102439(n+1))` -/
def P12081606829194225037.Spec : Prop :=
  ∀ n, P12081606829194225037.a n = A031921 (n + 1)

end A031921

/-!
# A031922: a(n) = prime(1000 * n).

The programs for A031922, the canonical program `A031922.P3816498136187403167` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031922 has offset 1).

The definition of A031922 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(1000*(n+1))` (program `A031922.P3816498136187403167`, by `A031922.P3816498136187403167.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A031922.P3816498136187403167

`A000040(1000*(n+1))`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A031922

/-- `A000040(1000*(n+1))` -/
def P3816498136187403167.Spec : Prop :=
  ∀ n, P3816498136187403167.a n = A031922 (n + 1)

theorem P3816498136187403167.correct : P3816498136187403167.Spec := by
  intro n
  simp only [A031922, Nat.add_sub_cancel]

end A031922

/-! ## A031922.P12850049138020296414

`A031921(10*(n+1))`
-/

namespace A031922.P12850049138020296414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031921 (10 * (n + 1))

end

end A031922.P12850049138020296414

namespace A031922

/-- `A031921(10*(n+1))` -/
def P12850049138020296414.Spec : Prop :=
  ∀ n, P12850049138020296414.a n = A031922 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P12850049138020296414.correct : P12850049138020296414.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031922] [A031922.P12850049138020296414.a, A031922.P3816498136187403167.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A031921, A031921.P2056514017314215111.a]

end A031922

/-! ## A031922.P14428533265349156664

`A031343(A044332(n+1))`
-/

namespace A031922.P14428533265349156664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031343 (A044332 (n + 1)).toNat

end

end A031922.P14428533265349156664

namespace A031922

/-- `A031343(A044332(n+1))` -/
def P14428533265349156664.Spec : Prop :=
  ∀ n, P14428533265349156664.a n = A031922 (n + 1)

end A031922

/-! ## A031922.P4998757281388552810

`A031338(A117412(n+3))`
-/

namespace A031922.P4998757281388552810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031338 (A117412 (n + 3)).toNat

end

end A031922.P4998757281388552810

namespace A031922

/-- `A031338(A117412(n+3))` -/
def P4998757281388552810.Spec : Prop :=
  ∀ n, P4998757281388552810.a n = A031922 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P4998757281388552810.correct : P4998757281388552810.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031922] [A031922.P4998757281388552810.a, A031922.P3816498136187403167.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A031338, A031338.P10894287961732410553.a, A117412, A117412.P1748786084788128.a]

end A031922

/-! ## A031922.P13390157646705108042

`A359679(A168650(n+1))`
-/

namespace A031922.P13390157646705108042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359679 (A168650 (n + 1)).toNat

end

end A031922.P13390157646705108042

namespace A031922

/-- `A359679(A168650(n+1))` -/
def P13390157646705108042.Spec : Prop :=
  ∀ n, P13390157646705108042.a n = A031922 (n + 1)

end A031922

/-!
# A031923: Let r and s be consecutive Fibonacci numbers. Sequence is r^4, r^3 s, r^2 s^2, and r s^3.

The programs for A031923, the canonical program `A031923.P3349073783921481919` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031923 has offset 1).

The definition of A031923 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A031923.P3349073783921481919

`A000045(floor(n/4)+3)^(n%4)*A000045(floor(n/4)+2)^(4-n%4)`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A031923

/-- `A000045(floor(n/4)+3)^(n%4)*A000045(floor(n/4)+2)^(4-n%4)` -/
def P3349073783921481919.Spec : Prop :=
  ∀ n, P3349073783921481919.a n = (A031923 (n + 1) : ℚ)

end A031923

/-! ## A031923.P13253221516994514260

`ogf((1+x+x^2+2x^3+6x^4+2x^5-2x^6-2x^7-3x^8-2x^9-x^10-x^11-2x^12-x^13)/(1-x-x^2+2x^4-2x^5-2x^6-2x^8+2x^9+2x^10-x^12+x^13+x^14))`
-/

namespace A031923.P13253221516994514260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 1, 2, 6, 2, -2, -2, -3, -2, -1, -1, -2, -1] [1, -1, -1, 0, 2, -2, -2, 0, -2, 2, 2, 0, -1, 1, 1] n

end

end A031923.P13253221516994514260

namespace A031923

/-- `ogf((1+x+x^2+2x^3+6x^4+2x^5-2x^6-2x^7-3x^8-2x^9-x^10-x^11-2x^12-x^13)/(1-x-x^2+2x^4-2x^5-2x^6-2x^8+2x^9+2x^10-x^12+x^13+x^14))` -/
def P13253221516994514260.Spec : Prop :=
  ∀ n, P13253221516994514260.a n = A031923 (n + 1)

end A031923

/-! ## A031923.P15254883447479194140

`2^n-A209408(n)`
-/

namespace A031923.P15254883447479194140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - A209408 n

end

end A031923.P15254883447479194140

namespace A031923

/-- `2^n-A209408(n)` -/
def P15254883447479194140.Spec : Prop :=
  ∀ n, P15254883447479194140.a n = A031923 (n + 1)

end A031923

/-! ## A031923.P16523951655445950778

`A000225(n)+1-A209408(n)`
-/

namespace A031923.P16523951655445950778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 n + (1 - A209408 n)

end

end A031923.P16523951655445950778

namespace A031923

/-- `A000225(n)+1-A209408(n)` -/
def P16523951655445950778.Spec : Prop :=
  ∀ n, P16523951655445950778.a n = A031923 (n + 1)

end A031923

/-! ## A031923.P16820158330618809336

`A209409(n)+A209410(n)-A209408(n)`
-/

namespace A031923.P16820158330618809336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209409 n + (A209410 n - A209408 n)

end

end A031923.P16820158330618809336

namespace A031923

/-- `A209409(n)+A209410(n)-A209408(n)` -/
def P16820158330618809336.Spec : Prop :=
  ∀ n, P16820158330618809336.a n = A031923 (n + 1)

end A031923

/-! ## A031923.P14965916243201043368

`A209434(A167614(n+2))`
-/

namespace A031923.P14965916243201043368
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209434 (A167614 (n + 2)).toNat

end

end A031923.P14965916243201043368

namespace A031923

/-- `A209434(A167614(n+2))` -/
def P14965916243201043368.Spec : Prop :=
  ∀ n, P14965916243201043368.a n = A031923 (n + 1)

end A031923

/-! ## A031923.P9295521809935899474

`A209435(∑[n+4]+2)`
-/

namespace A031923.P9295521809935899474
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209435 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A031923.P9295521809935899474

namespace A031923

/-- `A209435(∑[n+4]+2)` -/
def P9295521809935899474.Spec : Prop :=
  ∀ n, P9295521809935899474.a n = A031923 (n + 1)

end A031923

/-!
# A031924: Primes followed by a gap of 6, i.e., next prime is p + 6.

The programs for A031924, the canonical program `A031924.P13407024209646525674` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031924 has offset 1).

The definition of A031924 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6756 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A031924.P10095009433750850389

`A031925(1+n)-6`
-/

namespace A031924.P10095009433750850389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031925 (1 + n) - 6

end

end A031924.P10095009433750850389

namespace A031924

/-- `A031925(1+n)-6` -/
def P10095009433750850389.Spec : Prop :=
  ∀ n, P10095009433750850389.a n = A031924 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10095009433750850389.correct : P10095009433750850389.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031924] [A031924.P10095009433750850389.a, A031924.P13407024209646525674.f1, A031924.P13407024209646525674.a] [A031925, A031925.P13952735283594725269.a, A072571, A072571.P12820443273534986484.f1, A072571.P12820443273534986484.a, A024675, A024675.P1773648843625354992.a, A120325, A120325.P1187024358318604852.a, A001043, A001043.P18269783162673735460.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a]

end A031924

/-! ## A031924.P15640668349110191348

`record[A031925(gcd(n-1, C(2, n)))-6]`
-/

namespace A031924.P15640668349110191348
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031925 (Int.gcd ((n : ℤ) - 1) (Nat.choose 2 n : ℤ)) - 6

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A031924.P15640668349110191348

namespace A031924

/-- `record[A031925(gcd(n-1, C(2, n)))-6]` -/
def P15640668349110191348.Spec : Prop :=
  ∀ n, P15640668349110191348.a n = A031924 (n + 1)

end A031924

/-! ## A031924.P16150351555756501473

`A210477(n+1)/A031925(n+1)`
-/

namespace A031924.P16150351555756501473
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A210477 (n + 1) : ℚ) / (A031925 (n + 1) : ℚ)

end

end A031924.P16150351555756501473

namespace A031924

/-- `A210477(n+1)/A031925(n+1)` -/
def P16150351555756501473.Spec : Prop :=
  ∀ n, P16150351555756501473.a n = (A031924 (n + 1) : ℚ)

end A031924

/-! ## A031924.P2357497416348061954

`∪[A052158(n+1), A052159(n+1)]`
-/

namespace A031924.P2357497416348061954
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052158 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052159 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A031924.P2357497416348061954

namespace A031924

/-- `∪[A052158(n+1), A052159(n+1)]` -/
def P2357497416348061954.Spec : Prop :=
  ∀ n, (P2357497416348061954.a n : ℤ) = A031924 (n + 1)

end A031924

/-! ## A031924.P13407024209646525674

`p?[A072571(n+1)-3]`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A031924

/-- `p?[A072571(n+1)-3]` -/
def P13407024209646525674.Spec : Prop :=
  ∀ n, P13407024209646525674.a n = A031924 (n + 1)

theorem P13407024209646525674.correct : P13407024209646525674.Spec := by
  intro n
  simp only [A031924, Nat.add_sub_cancel]

end A031924

/-! ## A031924.P10820146077496179818

`∩[A015914(n+1), A258578(n+1)]`
-/

namespace A031924.P10820146077496179818
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015914 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258578 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031924.P10820146077496179818

namespace A031924

/-- `∩[A015914(n+1), A258578(n+1)]` -/
def P10820146077496179818.Spec : Prop :=
  ∀ n, (P10820146077496179818.a n : ℤ) = A031924 (n + 1)

end A031924

/-! ## A031924.P10103058194613995485

`∩[A023201(n+1), A258578(n+1)]`
-/

namespace A031924.P10103058194613995485
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023201 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258578 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031924.P10103058194613995485

namespace A031924

/-- `∩[A023201(n+1), A258578(n+1)]` -/
def P10103058194613995485.Spec : Prop :=
  ∀ n, (P10103058194613995485.a n : ℤ) = A031924 (n + 1)

end A031924

/-! ## A031924.P10706813355663698698

`∩[A258578(n+1), A262084(n+1)]`
-/

namespace A031924.P10706813355663698698
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258578 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262084 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031924.P10706813355663698698

namespace A031924

/-- `∩[A258578(n+1), A262084(n+1)]` -/
def P10706813355663698698.Spec : Prop :=
  ∀ n, (P10706813355663698698.a n : ℤ) = A031924 (n + 1)

end A031924

/-! ## A031924.P10452186251405492757

`∩[A124590(n+1), A258578(n+1)]`
-/

namespace A031924.P10452186251405492757
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124590 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258578 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031924.P10452186251405492757

namespace A031924

/-- `∩[A124590(n+1), A258578(n+1)]` -/
def P10452186251405492757.Spec : Prop :=
  ∀ n, (P10452186251405492757.a n : ℤ) = A031924 (n + 1)

end A031924

/-! ## A031924.P10887178997915784474

`∩[A058620(n+1), A258578(n+1)]`
-/

namespace A031924.P10887178997915784474
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058620 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258578 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031924.P10887178997915784474

namespace A031924

/-- `∩[A058620(n+1), A258578(n+1)]` -/
def P10887178997915784474.Spec : Prop :=
  ∀ n, (P10887178997915784474.a n : ℤ) = A031924 (n + 1)

end A031924

/-! ## A031924.P4554773929828169116

`∩[A015914(n+1), A130796(n+1)]`
-/

namespace A031924.P4554773929828169116
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015914 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130796 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031924.P4554773929828169116

namespace A031924

/-- `∩[A015914(n+1), A130796(n+1)]` -/
def P4554773929828169116.Spec : Prop :=
  ∀ n, (P4554773929828169116.a n : ℤ) = A031924 (n + 1)

end A031924

/-! ## A031924.P14531310297039828962

`∩[A023201(n+1), A130796(n+1)]`
-/

namespace A031924.P14531310297039828962
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023201 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130796 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031924.P14531310297039828962

namespace A031924

/-- `∩[A023201(n+1), A130796(n+1)]` -/
def P14531310297039828962.Spec : Prop :=
  ∀ n, (P14531310297039828962.a n : ℤ) = A031924 (n + 1)

end A031924

/-! ## A031924.P1078262403771751635

`∩[A124590(n+1), A130796(n+1)]`
-/

namespace A031924.P1078262403771751635
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124590 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130796 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031924.P1078262403771751635

namespace A031924

/-- `∩[A124590(n+1), A130796(n+1)]` -/
def P1078262403771751635.Spec : Prop :=
  ∀ n, (P1078262403771751635.a n : ℤ) = A031924 (n + 1)

end A031924

/-! ## A031924.P17573102248017706735

`∩[A130796(n+1), A262084(n+1)]`
-/

namespace A031924.P17573102248017706735
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130796 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262084 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031924.P17573102248017706735

namespace A031924

/-- `∩[A130796(n+1), A262084(n+1)]` -/
def P17573102248017706735.Spec : Prop :=
  ∀ n, (P17573102248017706735.a n : ℤ) = A031924 (n + 1)

end A031924

/-! ## A031924.P8037040845841086679

`∩[A015914(n+1), A083370(n+1)]`
-/

namespace A031924.P8037040845841086679
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015914 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083370 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031924.P8037040845841086679

namespace A031924

/-- `∩[A015914(n+1), A083370(n+1)]` -/
def P8037040845841086679.Spec : Prop :=
  ∀ n, (P8037040845841086679.a n : ℤ) = A031924 (n + 1)

end A031924

/-! ## A031924.P16462277556435633794

`∩[A023201(n+1), A083370(n+1)]`
-/

namespace A031924.P16462277556435633794
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023201 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083370 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031924.P16462277556435633794

namespace A031924

/-- `∩[A023201(n+1), A083370(n+1)]` -/
def P16462277556435633794.Spec : Prop :=
  ∀ n, (P16462277556435633794.a n : ℤ) = A031924 (n + 1)

end A031924

/-! ## A031924.P5674777079766202059

`∩[A083370(n+1), A124590(n+1)]`
-/

namespace A031924.P5674777079766202059
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083370 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124590 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031924.P5674777079766202059

namespace A031924

/-- `∩[A083370(n+1), A124590(n+1)]` -/
def P5674777079766202059.Spec : Prop :=
  ∀ n, (P5674777079766202059.a n : ℤ) = A031924 (n + 1)

end A031924

/-! ## A031924.P71902323736428550

`∩[A083370(n+1), A262084(n+1)]`
-/

namespace A031924.P71902323736428550
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083370 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262084 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031924.P71902323736428550

namespace A031924

/-- `∩[A083370(n+1), A262084(n+1)]` -/
def P71902323736428550.Spec : Prop :=
  ∀ n, (P71902323736428550.a n : ℤ) = A031924 (n + 1)

end A031924

/-! ## A031924.P14592370733343335897

`p?[A024675(n+3)-3]`
-/

namespace A031924.P14592370733343335897
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024675 (n + 3) - 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A031924.P14592370733343335897

namespace A031924

/-- `p?[A024675(n+3)-3]` -/
def P14592370733343335897.Spec : Prop :=
  ∀ n, P14592370733343335897.a n = A031924 (n + 1)

end A031924

/-! ## A031924.P716110599348803604

`A000040(A320701(1+n))`
-/

namespace A031924.P716110599348803604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A320701 (1 + n)).toNat

end

end A031924.P716110599348803604

namespace A031924

/-- `A000040(A320701(1+n))` -/
def P716110599348803604.Spec : Prop :=
  ∀ n, P716110599348803604.a n = A031924 (n + 1)

end A031924

/-!
# A031925: Upper prime of a difference of 6 between consecutive primes.

The programs for A031925, the canonical program `A031925.P13952735283594725269` is in `Seq.B005.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031925 has offset 1).

The definition of A031925 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A031925.P13952735283594725269

`A031924(1+n)+6`

The canonical program, it is in `Seq.B005.C000`.
-/

namespace A031925

/-- `A031924(1+n)+6` -/
def P13952735283594725269.Spec : Prop :=
  ∀ n, P13952735283594725269.a n = A031925 (n + 1)

theorem P13952735283594725269.correct : P13952735283594725269.Spec := by
  intro n
  simp only [A031925, Nat.add_sub_cancel]

end A031925

/-! ## A031925.P13582419852647254648

`p?[A072571(n+1)+3]`
-/

namespace A031925.P13582419852647254648
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072571 (n + 1) + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A031925.P13582419852647254648

namespace A031925

/-- `p?[A072571(n+1)+3]` -/
def P13582419852647254648.Spec : Prop :=
  ∀ n, P13582419852647254648.a n = A031925 (n + 1)

end A031925

/-! ## A031925.P1004082503018278751

`p?[A258578(n+1)+6]`
-/

namespace A031925.P1004082503018278751
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258578 (n + 1) + 6

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A031925.P1004082503018278751

namespace A031925

/-- `p?[A258578(n+1)+6]` -/
def P1004082503018278751.Spec : Prop :=
  ∀ n, P1004082503018278751.a n = A031925 (n + 1)

end A031925

/-! ## A031925.P15544920752763660478

`∩[A046117(n+1), A327748(n+1)]`
-/

namespace A031925.P15544920752763660478
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046117 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327748 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031925.P15544920752763660478

namespace A031925

/-- `∩[A046117(n+1), A327748(n+1)]` -/
def P15544920752763660478.Spec : Prop :=
  ∀ n, (P15544920752763660478.a n : ℤ) = A031925 (n + 1)

end A031925

/-! ## A031925.P3337667036808364006

`∩[A067831(n+1), A327748(n+1)]`
-/

namespace A031925.P3337667036808364006
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067831 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327748 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031925.P3337667036808364006

namespace A031925

/-- `∩[A067831(n+1), A327748(n+1)]` -/
def P3337667036808364006.Spec : Prop :=
  ∀ n, (P3337667036808364006.a n : ℤ) = A031925 (n + 1)

end A031925

/-! ## A031925.P6255317420601777605

`∩[A172071(n+1), A327748(n+1)]`
-/

namespace A031925.P6255317420601777605
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172071 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327748 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031925.P6255317420601777605

namespace A031925

/-- `∩[A172071(n+1), A327748(n+1)]` -/
def P6255317420601777605.Spec : Prop :=
  ∀ n, (P6255317420601777605.a n : ℤ) = A031925 (n + 1)

end A031925

/-! ## A031925.P2214520385975605322

`∩[A243153(n+1), A327748(n+1)]`
-/

namespace A031925.P2214520385975605322
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243153 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327748 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031925.P2214520385975605322

namespace A031925

/-- `∩[A243153(n+1), A327748(n+1)]` -/
def P2214520385975605322.Spec : Prop :=
  ∀ n, (P2214520385975605322.a n : ℤ) = A031925 (n + 1)

end A031925

/-! ## A031925.P14981054916513587850

`∩[A243153(n+1), A396248(n+1)]`
-/

namespace A031925.P14981054916513587850
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243153 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396248 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031925.P14981054916513587850

namespace A031925

/-- `∩[A243153(n+1), A396248(n+1)]` -/
def P14981054916513587850.Spec : Prop :=
  ∀ n, (P14981054916513587850.a n : ℤ) = A031925 (n + 1)

end A031925

/-! ## A031925.P11115318958248518677

`∩[A046117(n+1), A355161(n+1)]`
-/

namespace A031925.P11115318958248518677
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046117 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355161 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031925.P11115318958248518677

namespace A031925

/-- `∩[A046117(n+1), A355161(n+1)]` -/
def P11115318958248518677.Spec : Prop :=
  ∀ n, (P11115318958248518677.a n : ℤ) = A031925 (n + 1)

end A031925

/-! ## A031925.P7798220565540714237

`∩[A067831(n+1), A355161(n+1)]`
-/

namespace A031925.P7798220565540714237
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067831 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355161 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031925.P7798220565540714237

namespace A031925

/-- `∩[A067831(n+1), A355161(n+1)]` -/
def P7798220565540714237.Spec : Prop :=
  ∀ n, (P7798220565540714237.a n : ℤ) = A031925 (n + 1)

end A031925

/-! ## A031925.P16583184344487813728

`∩[A172071(n+1), A355161(n+1)]`
-/

namespace A031925.P16583184344487813728
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172071 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355161 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031925.P16583184344487813728

namespace A031925

/-- `∩[A172071(n+1), A355161(n+1)]` -/
def P16583184344487813728.Spec : Prop :=
  ∀ n, (P16583184344487813728.a n : ℤ) = A031925 (n + 1)

end A031925

/-! ## A031925.P14328255015663343951

`∩[A172988(n+1), A355161(n+1)]`
-/

namespace A031925.P14328255015663343951
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172988 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355161 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031925.P14328255015663343951

namespace A031925

/-- `∩[A172988(n+1), A355161(n+1)]` -/
def P14328255015663343951.Spec : Prop :=
  ∀ n, (P14328255015663343951.a n : ℤ) = A031925 (n + 1)

end A031925

/-! ## A031925.P7428724687889046016

`∩[A046117(n+1), A134100(n+1)]`
-/

namespace A031925.P7428724687889046016
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046117 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134100 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031925.P7428724687889046016

namespace A031925

/-- `∩[A046117(n+1), A134100(n+1)]` -/
def P7428724687889046016.Spec : Prop :=
  ∀ n, (P7428724687889046016.a n : ℤ) = A031925 (n + 1)

end A031925

/-! ## A031925.P17514772596649683333

`∩[A067831(n+1), A134100(n+1)]`
-/

namespace A031925.P17514772596649683333
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067831 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134100 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031925.P17514772596649683333

namespace A031925

/-- `∩[A067831(n+1), A134100(n+1)]` -/
def P17514772596649683333.Spec : Prop :=
  ∀ n, (P17514772596649683333.a n : ℤ) = A031925 (n + 1)

end A031925

/-! ## A031925.P11856330265814989676

`∩[A134100(n+1), A172071(n+1)]`
-/

namespace A031925.P11856330265814989676
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134100 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172071 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031925.P11856330265814989676

namespace A031925

/-- `∩[A134100(n+1), A172071(n+1)]` -/
def P11856330265814989676.Spec : Prop :=
  ∀ n, (P11856330265814989676.a n : ℤ) = A031925 (n + 1)

end A031925

/-! ## A031925.P15157869798851611672

`∩[A134100(n+1), A172988(n+1)]`
-/

namespace A031925.P15157869798851611672
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134100 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172988 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031925.P15157869798851611672

namespace A031925

/-- `∩[A134100(n+1), A172988(n+1)]` -/
def P15157869798851611672.Spec : Prop :=
  ∀ n, (P15157869798851611672.a n : ℤ) = A031925 (n + 1)

end A031925

/-! ## A031925.P17771994204496316111

`p?[A024675(n+2)+3]`
-/

namespace A031925.P17771994204496316111
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024675 (n + 2) + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A031925.P17771994204496316111

namespace A031925

/-- `p?[A024675(n+2)+3]` -/
def P17771994204496316111.Spec : Prop :=
  ∀ n, P17771994204496316111.a n = A031925 (n + 1)

end A031925

/-! ## A031925.P14180830397740088561

`p?[round(sqrt(A006094(n+3)))+3]`
-/

namespace A031925.P14180830397740088561
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A006094 (n + 3) : ℝ)) + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A031925.P14180830397740088561

namespace A031925

/-- `p?[round(sqrt(A006094(n+3)))+3]` -/
def P14180830397740088561.Spec : Prop :=
  ∀ n, P14180830397740088561.a n = A031925 (n + 1)

end A031925

/-! ## A031925.P13085395818708965437

`A045319(A320701(n+1))`
-/

namespace A031925.P13085395818708965437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (A320701 (n + 1)).toNat

end

end A031925.P13085395818708965437

namespace A031925

/-- `A045319(A320701(n+1))` -/
def P13085395818708965437.Spec : Prop :=
  ∀ n, P13085395818708965437.a n = A031925 (n + 1)

end A031925

/-!
# A031926: Lower prime of a difference of 8 between consecutive primes.

The programs for A031926, there is no canonical definition to state claims against.
-/

/-! ## A031926.P8744132423304382723

`A031927(n)-8`
-/

namespace A031926.P8744132423304382723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031927 n - 8

end

end A031926.P8744132423304382723

/-! ## A031926.P12485289377966573804

`∩[A015915(n+1), A394735(n+1)]`
-/

namespace A031926.P12485289377966573804
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015915 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394735 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031926.P12485289377966573804

/-! ## A031926.P6022048955558847419

`∩[A023202(n+1), A394735(n+1)]`
-/

namespace A031926.P6022048955558847419
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023202 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394735 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031926.P6022048955558847419

/-! ## A031926.P896280127471409335

`∩[A262085(n+1), A394735(n+1)]`
-/

namespace A031926.P896280127471409335
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262085 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394735 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031926.P896280127471409335

/-! ## A031926.P17082796184964241648

`∩[A015915(n+1), A355272(n+1)]`
-/

namespace A031926.P17082796184964241648
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015915 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355272 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031926.P17082796184964241648

/-! ## A031926.P343285595754278404

`∩[A023202(n+1), A355272(n+1)]`
-/

namespace A031926.P343285595754278404
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023202 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355272 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031926.P343285595754278404

/-! ## A031926.P7635143540582684557

`∩[A262085(n+1), A355272(n+1)]`
-/

namespace A031926.P7635143540582684557
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262085 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355272 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031926.P7635143540582684557

/-! ## A031926.P8708097452469698589

`∩[A015915(n+1), A098059(n+1)]`
-/

namespace A031926.P8708097452469698589
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015915 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098059 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031926.P8708097452469698589

/-! ## A031926.P16400781776068810569

`∩[A023202(n+1), A098059(n+1)]`
-/

namespace A031926.P16400781776068810569
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023202 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098059 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031926.P16400781776068810569

/-! ## A031926.P4523532944770513855

`∩[A098059(n+1), A262085(n+1)]`
-/

namespace A031926.P4523532944770513855
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098059 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262085 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031926.P4523532944770513855

/-! ## A031926.P8469315589416282216

`A055670(A320702(n+1))-1`
-/

namespace A031926.P8469315589416282216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055670 (A320702 (n + 1)).toNat - 1

end

end A031926.P8469315589416282216

/-! ## A031926.P12118057465096798251

`∩[A015915(n+1), A083371(n+1)]`
-/

namespace A031926.P12118057465096798251
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015915 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083371 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031926.P12118057465096798251

/-! ## A031926.P5660014436377485023

`∩[A023202(n+1), A083371(n+1)]`
-/

namespace A031926.P5660014436377485023
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023202 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083371 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031926.P5660014436377485023

/-! ## A031926.P7662843293551821596

`∩[A083371(n+1), A262085(n+1)]`
-/

namespace A031926.P7662843293551821596
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083371 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262085 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031926.P7662843293551821596

/-! ## A031926.P4860448467400686149

`∪[A141026(n+1), A288024(n+1)]`
-/

namespace A031926.P4860448467400686149
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141026 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288024 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A031926.P4860448467400686149

/-! ## A031926.P11259339191224321327

`A000040(A320702(1+n))`
-/

namespace A031926.P11259339191224321327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A320702 (1 + n)).toNat

end

end A031926.P11259339191224321327

/-! ## A031926.P9739532094941013258

`A318871(A320702(n+1))`
-/

namespace A031926.P9739532094941013258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318871 (A320702 (n + 1)).toNat

end

end A031926.P9739532094941013258

/-! ## A031926.P310539952925872489

`A008578(1+A320702(n+1))`
-/

namespace A031926.P310539952925872489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (1 + A320702 (n + 1)).toNat

end

end A031926.P310539952925872489

/-! ## A031926.P332375256518550571

`A045319(A320702(n+1)-1)`
-/

namespace A031926.P332375256518550571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (A320702 (n + 1) - 1).toNat

end

end A031926.P332375256518550571

/-! ## A031926.P8119122565833890068

`A065091(A320702(n+1)-1)`
-/

namespace A031926.P8119122565833890068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (A320702 (n + 1) - 1).toNat

end

end A031926.P8119122565833890068

/-!
# A031927: Upper prime of a difference of 8 between consecutive primes.

The programs for A031927, there is no canonical definition to state claims against.
-/

/-! ## A031927.P12206235240462079942

`A031926(1+n)+8`
-/

namespace A031927.P12206235240462079942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031926 (1 + n) + 8

end

end A031927.P12206235240462079942

/-! ## A031927.P15989404824973137461

`∩[A092402(n+1), A243155(n+1)]`
-/

namespace A031927.P15989404824973137461
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092402 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243155 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031927.P15989404824973137461

/-! ## A031927.P11448927754334342494

`∩[A243155(n+1), A321891(n+1)]`
-/

namespace A031927.P11448927754334342494
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243155 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321891 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031927.P11448927754334342494

/-! ## A031927.P1400202380925103690

`∩[A092402(n+1), A355272(n+1)]`
-/

namespace A031927.P1400202380925103690
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092402 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355272 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031927.P1400202380925103690

/-! ## A031927.P16290887881662705706

`∩[A121764(n+1), A243155(n+1)]`
-/

namespace A031927.P16290887881662705706
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121764 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243155 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031927.P16290887881662705706

/-! ## A031927.P6793096925811262617

`∩[A121764(n+1), A396340(n+1)]`
-/

namespace A031927.P6793096925811262617
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121764 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396340 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031927.P6793096925811262617

/-! ## A031927.P986775316190018818

`∩[A192594(n+1), A243155(n+1)]`
-/

namespace A031927.P986775316190018818
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192594 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243155 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031927.P986775316190018818

/-! ## A031927.P4064904979160930072

`∩[A002476(n+1), A243155(n+1)]`
-/

namespace A031927.P4064904979160930072
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002476 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243155 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031927.P4064904979160930072

/-! ## A031927.P9610688645206912335

`∩[A045375(n+1), A243155(n+1)]`
-/

namespace A031927.P9610688645206912335
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045375 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243155 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031927.P9610688645206912335

/-! ## A031927.P16481574302831758559

`∩[A123365(n+1), A243155(n+1)]`
-/

namespace A031927.P16481574302831758559
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123365 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243155 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031927.P16481574302831758559

/-! ## A031927.P4710379207247772569

`∩[A133290(n+1), A243155(n+1)]`
-/

namespace A031927.P4710379207247772569
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133290 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243155 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031927.P4710379207247772569

/-! ## A031927.P6548180313839304449

`∩[A137827(n+1), A243155(n+1)]`
-/

namespace A031927.P6548180313839304449
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137827 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243155 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031927.P6548180313839304449

/-! ## A031927.P9381965012126830093

`∩[A243155(n+1), A354936(n+1)]`
-/

namespace A031927.P9381965012126830093
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243155 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354936 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031927.P9381965012126830093

/-! ## A031927.P13761209332452868816

`filter[A243155(n+1), A070563(#)]`
-/

namespace A031927.P13761209332452868816
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243155 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A070563 (f1 j).toNat = 1) n)

end

end A031927.P13761209332452868816

/-! ## A031927.P7677740661624198496

`∩[A140562(n+1), A243155(n+1)]`
-/

namespace A031927.P7677740661624198496
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140562 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243155 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031927.P7677740661624198496

/-! ## A031927.P6551123043589301941

`∩[A107925(n+1), A243155(n+1)]`
-/

namespace A031927.P6551123043589301941
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107925 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243155 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031927.P6551123043589301941

/-! ## A031927.P12996922766105219480

`∩[A004611(n+1), A243155(n+1)]`
-/

namespace A031927.P12996922766105219480
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004611 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243155 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031927.P12996922766105219480

/-! ## A031927.P13591162674098681065

`∩[A129904(n+1), A243155(n+1)]`
-/

namespace A031927.P13591162674098681065
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129904 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243155 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031927.P13591162674098681065

/-! ## A031927.P14363577984190279663

`∩[A243155(n+1), A348932(n+1)]`
-/

namespace A031927.P14363577984190279663
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243155 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348932 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031927.P14363577984190279663

/-! ## A031927.P6382423779623977843

`∩[A243155(n+1), A260682(n+1)]`
-/

namespace A031927.P6382423779623977843
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243155 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260682 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031927.P6382423779623977843

/-!
# A031928: Lower prime of a difference of 10 between consecutive primes.

The programs for A031928, the canonical program `A031928.P11672901129551717801` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031928 has offset 1).

The definition of A031928 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A320703, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A031928.P11672901129551717801

`A000040(A320703(n+1))`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A031928

/-- `A000040(A320703(n+1))` -/
def P11672901129551717801.Spec : Prop :=
  ∀ n, P11672901129551717801.a n = A031928 (n + 1)

theorem P11672901129551717801.correct : P11672901129551717801.Spec := by
  intro n
  simp only [A031928, Nat.add_sub_cancel]

end A031928

/-! ## A031928.P10590258232786283445

`A031929(n)-10`
-/

namespace A031928.P10590258232786283445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031929 n - 10

end

end A031928.P10590258232786283445

namespace A031928

/-- `A031929(n)-10` -/
def P10590258232786283445.Spec : Prop :=
  ∀ n, P10590258232786283445.a n = A031928 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10590258232786283445.correct : P10590258232786283445.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031928] [A031928.P10590258232786283445.a, A031928.P11672901129551717801.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A031929, A031929.P13996098283873643956.a, A320703, A320703.P14247558582401174259.f1, A320703.P14247558582401174259.f2, A320703.P14247558582401174259.a, A001223, A001223.P5034056745985311719.a]

end A031928

/-! ## A031928.P16716660748425756381

`∩[A015916(n+1), A209618(n+1)]`
-/

namespace A031928.P16716660748425756381
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015916 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209618 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031928.P16716660748425756381

namespace A031928

/-- `∩[A015916(n+1), A209618(n+1)]` -/
def P16716660748425756381.Spec : Prop :=
  ∀ n, (P16716660748425756381.a n : ℤ) = A031928 (n + 1)

end A031928

/-! ## A031928.P1102673849386310009

`∩[A023203(n+1), A209618(n+1)]`
-/

namespace A031928.P1102673849386310009
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023203 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209618 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031928.P1102673849386310009

namespace A031928

/-- `∩[A023203(n+1), A209618(n+1)]` -/
def P1102673849386310009.Spec : Prop :=
  ∀ n, (P1102673849386310009.a n : ℤ) = A031928 (n + 1)

end A031928

/-! ## A031928.P1559385721851789637

`∩[A209618(n+1), A262086(n+1)]`
-/

namespace A031928.P1559385721851789637
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209618 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262086 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031928.P1559385721851789637

namespace A031928

/-- `∩[A209618(n+1), A262086(n+1)]` -/
def P1559385721851789637.Spec : Prop :=
  ∀ n, (P1559385721851789637.a n : ℤ) = A031928 (n + 1)

end A031928

/-! ## A031928.P18351289710153475504

`∩[A015916(n+1), A290450(n+1)]`
-/

namespace A031928.P18351289710153475504
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015916 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290450 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031928.P18351289710153475504

namespace A031928

/-- `∩[A015916(n+1), A290450(n+1)]` -/
def P18351289710153475504.Spec : Prop :=
  ∀ n, (P18351289710153475504.a n : ℤ) = A031928 (n + 1)

end A031928

/-! ## A031928.P15019056794464561815

`∩[A023203(n+1), A290450(n+1)]`
-/

namespace A031928.P15019056794464561815
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023203 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290450 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031928.P15019056794464561815

namespace A031928

/-- `∩[A023203(n+1), A290450(n+1)]` -/
def P15019056794464561815.Spec : Prop :=
  ∀ n, (P15019056794464561815.a n : ℤ) = A031928 (n + 1)

end A031928

/-! ## A031928.P1067638491523882074

`∩[A262086(n+1), A290450(n+1)]`
-/

namespace A031928.P1067638491523882074
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262086 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290450 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031928.P1067638491523882074

namespace A031928

/-- `∩[A262086(n+1), A290450(n+1)]` -/
def P1067638491523882074.Spec : Prop :=
  ∀ n, (P1067638491523882074.a n : ℤ) = A031928 (n + 1)

end A031928

/-! ## A031928.P13982983360792548716

`∩[A058620(n+1), A290450(n+1)]`
-/

namespace A031928.P13982983360792548716
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058620 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290450 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031928.P13982983360792548716

namespace A031928

/-- `∩[A058620(n+1), A290450(n+1)]` -/
def P13982983360792548716.Spec : Prop :=
  ∀ n, (P13982983360792548716.a n : ℤ) = A031928 (n + 1)

end A031928

/-! ## A031928.P10082253008267868722

`∩[A015916(n+1), A382766(n+1)]`
-/

namespace A031928.P10082253008267868722
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015916 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382766 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031928.P10082253008267868722

namespace A031928

/-- `∩[A015916(n+1), A382766(n+1)]` -/
def P10082253008267868722.Spec : Prop :=
  ∀ n, (P10082253008267868722.a n : ℤ) = A031928 (n + 1)

end A031928

/-! ## A031928.P13109822257360706803

`∩[A023203(n+1), A382766(n+1)]`
-/

namespace A031928.P13109822257360706803
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023203 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382766 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031928.P13109822257360706803

namespace A031928

/-- `∩[A023203(n+1), A382766(n+1)]` -/
def P13109822257360706803.Spec : Prop :=
  ∀ n, (P13109822257360706803.a n : ℤ) = A031928 (n + 1)

end A031928

/-! ## A031928.P15236242631475543442

`∩[A262086(n+1), A382766(n+1)]`
-/

namespace A031928.P15236242631475543442
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262086 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382766 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031928.P15236242631475543442

namespace A031928

/-- `∩[A262086(n+1), A382766(n+1)]` -/
def P15236242631475543442.Spec : Prop :=
  ∀ n, (P15236242631475543442.a n : ℤ) = A031928 (n + 1)

end A031928

/-! ## A031928.P11609425737302804952

`∩[A015916(n+1), A083371(n+1)]`
-/

namespace A031928.P11609425737302804952
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015916 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083371 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031928.P11609425737302804952

namespace A031928

/-- `∩[A015916(n+1), A083371(n+1)]` -/
def P11609425737302804952.Spec : Prop :=
  ∀ n, (P11609425737302804952.a n : ℤ) = A031928 (n + 1)

end A031928

/-! ## A031928.P9514916791092592141

`∩[A023203(n+1), A083371(n+1)]`
-/

namespace A031928.P9514916791092592141
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023203 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083371 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031928.P9514916791092592141

namespace A031928

/-- `∩[A023203(n+1), A083371(n+1)]` -/
def P9514916791092592141.Spec : Prop :=
  ∀ n, (P9514916791092592141.a n : ℤ) = A031928 (n + 1)

end A031928

/-! ## A031928.P14113921785360911346

`∩[A083371(n+1), A262086(n+1)]`
-/

namespace A031928.P14113921785360911346
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083371 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262086 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031928.P14113921785360911346

namespace A031928

/-- `∩[A083371(n+1), A262086(n+1)]` -/
def P14113921785360911346.Spec : Prop :=
  ∀ n, (P14113921785360911346.a n : ℤ) = A031928 (n + 1)

end A031928

/-! ## A031928.P7069397086776167656

`A008578(A320703(n+1)+1)`
-/

namespace A031928.P7069397086776167656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A320703 (n + 1) + 1).toNat

end

end A031928.P7069397086776167656

namespace A031928

/-- `A008578(A320703(n+1)+1)` -/
def P7069397086776167656.Spec : Prop :=
  ∀ n, P7069397086776167656.a n = A031928 (n + 1)

end A031928

/-! ## A031928.P11614426747615844689

`A045319(A320703(n+1)-1)`
-/

namespace A031928.P11614426747615844689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (A320703 (n + 1) - 1).toNat

end

end A031928.P11614426747615844689

namespace A031928

/-- `A045319(A320703(n+1)-1)` -/
def P11614426747615844689.Spec : Prop :=
  ∀ n, P11614426747615844689.a n = A031928 (n + 1)

end A031928

/-! ## A031928.P15417838582699260885

`A065091(A320703(n+1)-1)`
-/

namespace A031928.P15417838582699260885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (A320703 (n + 1) - 1).toNat

end

end A031928.P15417838582699260885

namespace A031928

/-- `A065091(A320703(n+1)-1)` -/
def P15417838582699260885.Spec : Prop :=
  ∀ n, P15417838582699260885.a n = A031928 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P15417838582699260885.correct : P15417838582699260885.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031928] [A031928.P15417838582699260885.a, A031928.P11672901129551717801.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A065091, A065091.P6971844946592549357.a, A320703, A320703.P14247558582401174259.f1, A320703.P14247558582401174259.f2, A320703.P14247558582401174259.a, A001223, A001223.P5034056745985311719.a]

end A031928

/-! ## A031928.P12247101934711465017

`∩[A083371(n+1), A172407(n+1)]`
-/

namespace A031928.P12247101934711465017
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083371 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172407 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031928.P12247101934711465017

namespace A031928

/-- `∩[A083371(n+1), A172407(n+1)]` -/
def P12247101934711465017.Spec : Prop :=
  ∀ n, (P12247101934711465017.a n : ℤ) = A031928 (n + 1)

end A031928

/-! ## A031928.P4464018439852272944

`∩[A172407(n+1), A209618(n+1)]`
-/

namespace A031928.P4464018439852272944
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172407 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209618 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031928.P4464018439852272944

namespace A031928

/-- `∩[A172407(n+1), A209618(n+1)]` -/
def P4464018439852272944.Spec : Prop :=
  ∀ n, (P4464018439852272944.a n : ℤ) = A031928 (n + 1)

end A031928

/-!
# A031929: Upper prime of a difference of 10 between consecutive primes.

The programs for A031929, the canonical program `A031929.P13996098283873643956` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031929 has offset 0).

The definition of A031929 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A031929.P13996098283873643956

`A031928(1+n)+10`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A031929

/-- `A031928(1+n)+10` -/
def P13996098283873643956.Spec : Prop :=
  ∀ n, P13996098283873643956.a n = A031929 n

theorem P13996098283873643956.correct : P13996098283873643956.Spec := by
  intro n
  simp only [A031929]

end A031929

/-! ## A031929.P8426410049659034699

`p?[A290450(n+1)+10]`
-/

namespace A031929.P8426410049659034699
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290450 (n + 1) + 10

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A031929.P8426410049659034699

namespace A031929

/-- `p?[A290450(n+1)+10]` -/
def P8426410049659034699.Spec : Prop :=
  ∀ n, P8426410049659034699.a n = A031929 n

end A031929

/-! ## A031929.P8599289458984133283

`p?[A083371(n+1)+10]`
-/

namespace A031929.P8599289458984133283
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083371 (n + 1) + 10

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A031929.P8599289458984133283

namespace A031929

/-- `p?[A083371(n+1)+10]` -/
def P8599289458984133283.Spec : Prop :=
  ∀ n, P8599289458984133283.a n = A031929 n

end A031929

/-! ## A031929.P11028415126463065205

`A045319(A320703(n+1))`
-/

namespace A031929.P11028415126463065205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (A320703 (n + 1)).toNat

end

end A031929.P11028415126463065205

namespace A031929

/-- `A045319(A320703(n+1))` -/
def P11028415126463065205.Spec : Prop :=
  ∀ n, P11028415126463065205.a n = A031929 n

end A031929

/-! ## A031929.P9893178066690932233

`A000040(A320703(n+1)+1)`
-/

namespace A031929.P9893178066690932233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A320703 (n + 1) + 1).toNat

end

end A031929.P9893178066690932233

namespace A031929

/-- `A000040(A320703(n+1)+1)` -/
def P9893178066690932233.Spec : Prop :=
  ∀ n, P9893178066690932233.a n = A031929 n

end A031929

/-! ## A031929.P18279849953052179200

`A008578(A320703(n+1)+2)`
-/

namespace A031929.P18279849953052179200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A320703 (n + 1) + 2).toNat

end

end A031929.P18279849953052179200

namespace A031929

/-- `A008578(A320703(n+1)+2)` -/
def P18279849953052179200.Spec : Prop :=
  ∀ n, P18279849953052179200.a n = A031929 n

end A031929

/-! ## A031929.P8499620439441718273

`A065091(eq[10, A054541(n+1)])`
-/

namespace A031929.P8499620439441718273
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054541 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A031929.P8499620439441718273

namespace A031929

/-- `A065091(eq[10, A054541(n+1)])` -/
def P8499620439441718273.Spec : Prop :=
  ∀ n, P8499620439441718273.a n = A031929 n

end A031929

/-! ## A031929.P17182322016040313884

`A001747(A320703(n+1)+2)/2`
-/

namespace A031929.P17182322016040313884
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001747 (A320703 (n + 1) + 2).toNat : ℚ) / 2

end

end A031929.P17182322016040313884

namespace A031929

/-- `A001747(A320703(n+1)+2)/2` -/
def P17182322016040313884.Spec : Prop :=
  ∀ n, P17182322016040313884.a n = (A031929 n : ℚ)

end A031929

/-! ## A031929.P15343729398391437138

`A000040(eq[10, A054541(n+1)])+10`
-/

namespace A031929.P15343729398391437138
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054541 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n) + 10

end

end A031929.P15343729398391437138

namespace A031929

/-- `A000040(eq[10, A054541(n+1)])+10` -/
def P15343729398391437138.Spec : Prop :=
  ∀ n, P15343729398391437138.a n = A031929 n

end A031929

/-! ## A031929.P2731565456792688625

`A151800(A031928(n+1))`
-/

namespace A031929.P2731565456792688625
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151800 (A031928 (n + 1)).toNat

end

end A031929.P2731565456792688625

namespace A031929

/-- `A151800(A031928(n+1))` -/
def P2731565456792688625.Spec : Prop :=
  ∀ n, P2731565456792688625.a n = A031929 n

end A031929

/-! ## A031929.P12320542298771039979

`∩[A092146(n+1), A209619(n+1)]`
-/

namespace A031929.P12320542298771039979
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092146 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209619 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031929.P12320542298771039979

namespace A031929

/-- `∩[A092146(n+1), A209619(n+1)]` -/
def P12320542298771039979.Spec : Prop :=
  ∀ n, (P12320542298771039979.a n : ℤ) = A031929 n

end A031929

/-! ## A031929.P8323817775174766335

`∩[A175225(n+1), A209619(n+1)]`
-/

namespace A031929.P8323817775174766335
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175225 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209619 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031929.P8323817775174766335

namespace A031929

/-- `∩[A175225(n+1), A209619(n+1)]` -/
def P8323817775174766335.Spec : Prop :=
  ∀ n, (P8323817775174766335.a n : ℤ) = A031929 n

end A031929

/-! ## A031929.P12024993199500148115

`A219606(2*(A320703(n+1)+1))`
-/

namespace A031929.P12024993199500148115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219606 (2 * (A320703 (n + 1) + 1)).toNat

end

end A031929.P12024993199500148115

namespace A031929

/-- `A219606(2*(A320703(n+1)+1))` -/
def P12024993199500148115.Spec : Prop :=
  ∀ n, P12024993199500148115.a n = A031929 n

end A031929

/-! ## A031929.P779039644177436224

`A003961(A031928(n+1))`
-/

namespace A031929.P779039644177436224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003961 (A031928 (n + 1)).toNat

end

end A031929.P779039644177436224

namespace A031929

/-- `A003961(A031928(n+1))` -/
def P779039644177436224.Spec : Prop :=
  ∀ n, P779039644177436224.a n = A031929 n

end A031929

/-! ## A031929.P2736349174149670717

`record[A014963(A290450(n+1)+10)]`
-/

namespace A031929.P2736349174149670717
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A290450 (n + 1) + 10).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A031929.P2736349174149670717

namespace A031929

/-- `record[A014963(A290450(n+1)+10)]` -/
def P2736349174149670717.Spec : Prop :=
  ∀ n, P2736349174149670717.a n = A031929 n

end A031929

/-! ## A031929.P18105665852552985286

`A174350(A052905(n+1)+10)+10`
-/

namespace A031929.P18105665852552985286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174350 (A052905 (n + 1) + 10).toNat + 10

end

end A031929.P18105665852552985286

namespace A031929

/-- `A174350(A052905(n+1)+10)+10` -/
def P18105665852552985286.Spec : Prop :=
  ∀ n, P18105665852552985286.a n = A031929 n

end A031929

/-!
# A031930: Lower prime of a difference of 12 between consecutive primes.

The programs for A031930, the canonical program `A031930.P14447064096362393253` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031930 has offset 1).

The definition of A031930 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A320704, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A031930.P14447064096362393253

`A000040(A320704(n+1))`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A031930

/-- `A000040(A320704(n+1))` -/
def P14447064096362393253.Spec : Prop :=
  ∀ n, P14447064096362393253.a n = A031930 (n + 1)

theorem P14447064096362393253.correct : P14447064096362393253.Spec := by
  intro n
  simp only [A031930, Nat.add_sub_cancel]

end A031930

/-! ## A031930.P8791604370425880395

`A031931(1+n)-12`
-/

namespace A031930.P8791604370425880395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031931 (1 + n) - 12

end

end A031930.P8791604370425880395

namespace A031930

/-- `A031931(1+n)-12` -/
def P8791604370425880395.Spec : Prop :=
  ∀ n, P8791604370425880395.a n = A031930 (n + 1)

end A031930

/-! ## A031930.P7988576439883058351

`p?[A072573(n+1)-6]`
-/

namespace A031930.P7988576439883058351
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072573 (n + 1) - 6

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A031930.P7988576439883058351

namespace A031930

/-- `p?[A072573(n+1)-6]` -/
def P7988576439883058351.Spec : Prop :=
  ∀ n, P7988576439883058351.a n = A031930 (n + 1)

end A031930

/-! ## A031930.P16233814586780903008

`A083370(eq[8, A134101(n+1)-A134099(n+1)]+1)`
-/

namespace A031930.P16233814586780903008
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134101 (n + 1) - A134099 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083370 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A031930.P16233814586780903008

namespace A031930

/-- `A083370(eq[8, A134101(n+1)-A134099(n+1)]+1)` -/
def P16233814586780903008.Spec : Prop :=
  ∀ n, P16233814586780903008.a n = A031930 (n + 1)

end A031930

/-! ## A031930.P6517665241890418686

`p?[A024675(n+4)-6]`
-/

namespace A031930.P6517665241890418686
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024675 (n + 4) - 6

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A031930.P6517665241890418686

namespace A031930

/-- `p?[A024675(n+4)-6]` -/
def P6517665241890418686.Spec : Prop :=
  ∀ n, P6517665241890418686.a n = A031930 (n + 1)

end A031930

/-! ## A031930.P3473435483473929787

`A182986(A320704(n+1)+1)`
-/

namespace A031930.P3473435483473929787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (A320704 (n + 1) + 1).toNat

end

end A031930.P3473435483473929787

namespace A031930

/-- `A182986(A320704(n+1)+1)` -/
def P3473435483473929787.Spec : Prop :=
  ∀ n, P3473435483473929787.a n = A031930 (n + 1)

end A031930

/-! ## A031930.P9256266498505216326

`A045319(A320704(n+1)-1)`
-/

namespace A031930.P9256266498505216326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (A320704 (n + 1) - 1).toNat

end

end A031930.P9256266498505216326

namespace A031930

/-- `A045319(A320704(n+1)-1)` -/
def P9256266498505216326.Spec : Prop :=
  ∀ n, P9256266498505216326.a n = A031930 (n + 1)

end A031930

/-! ## A031930.P7630775343180338885

`A065091(A320704(n+1)-1)`
-/

namespace A031930.P7630775343180338885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (A320704 (n + 1) - 1).toNat

end

end A031930.P7630775343180338885

namespace A031930

/-- `A065091(A320704(n+1)-1)` -/
def P7630775343180338885.Spec : Prop :=
  ∀ n, P7630775343180338885.a n = A031930 (n + 1)

end A031930

/-! ## A031930.P12010927936743106961

`record[A006530(A072573(n+1)-6)]`
-/

namespace A031930.P12010927936743106961
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A072573 (n + 1) - 6).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A031930.P12010927936743106961

namespace A031930

/-- `record[A006530(A072573(n+1)-6)]` -/
def P12010927936743106961.Spec : Prop :=
  ∀ n, P12010927936743106961.a n = A031930 (n + 1)

end A031930

/-! ## A031930.P11602029788817662946

`A151799(A031931(n+1))`
-/

namespace A031930.P11602029788817662946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151799 (A031931 (n + 1)).toNat

end

end A031930.P11602029788817662946

namespace A031930

/-- `A151799(A031931(n+1))` -/
def P11602029788817662946.Spec : Prop :=
  ∀ n, P11602029788817662946.a n = A031930 (n + 1)

end A031930

/-! ## A031930.P9697107582534886225

`∩[A015917(n+1), A124585(n+1)]`
-/

namespace A031930.P9697107582534886225
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015917 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124585 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031930.P9697107582534886225

namespace A031930

/-- `∩[A015917(n+1), A124585(n+1)]` -/
def P9697107582534886225.Spec : Prop :=
  ∀ n, (P9697107582534886225.a n : ℤ) = A031930 (n + 1)

end A031930

/-! ## A031930.P11614942964069886189

`∩[A046133(n+1), A124585(n+1)]`
-/

namespace A031930.P11614942964069886189
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046133 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124585 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031930.P11614942964069886189

namespace A031930

/-- `∩[A046133(n+1), A124585(n+1)]` -/
def P11614942964069886189.Spec : Prop :=
  ∀ n, (P11614942964069886189.a n : ℤ) = A031930 (n + 1)

end A031930

/-! ## A031930.P8329017609678363136

`∩[A056775(n+1), A124585(n+1)]`
-/

namespace A031930.P8329017609678363136
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056775 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124585 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031930.P8329017609678363136

namespace A031930

/-- `∩[A056775(n+1), A124585(n+1)]` -/
def P8329017609678363136.Spec : Prop :=
  ∀ n, (P8329017609678363136.a n : ℤ) = A031930 (n + 1)

end A031930

/-! ## A031930.P1168348568332907070

`A174350(A134869(n+5)+5)`
-/

namespace A031930.P1168348568332907070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174350 (A134869 (n + 5) + 5).toNat

end

end A031930.P1168348568332907070

namespace A031930

/-- `A174350(A134869(n+5)+5)` -/
def P1168348568332907070.Spec : Prop :=
  ∀ n, P1168348568332907070.a n = A031930 (n + 1)

end A031930

/-! ## A031930.P13622442386677610600

`A023454(A031931(n+1))`
-/

namespace A031930.P13622442386677610600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023454 (A031931 (n + 1)).toNat

end

end A031930.P13622442386677610600

namespace A031930

/-- `A023454(A031931(n+1))` -/
def P13622442386677610600.Spec : Prop :=
  ∀ n, P13622442386677610600.a n = A031930 (n + 1)

end A031930

/-! ## A031930.P140120807704947364

`record[A014963(A072573(n+1)-6)]`
-/

namespace A031930.P140120807704947364
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A072573 (n + 1) - 6).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A031930.P140120807704947364

namespace A031930

/-- `record[A014963(A072573(n+1)-6)]` -/
def P140120807704947364.Spec : Prop :=
  ∀ n, P140120807704947364.a n = A031930 (n + 1)

end A031930

/-!
# A031931: Upper prime of a difference of 12 between consecutive primes.

The programs for A031931, the canonical program `A031931.P16517579187730330433` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031931 has offset 1).

The definition of A031931 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6846 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A031931.P18381565241977592668

`12+A031930(n+1)`
-/

namespace A031931.P18381565241977592668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  12 + A031930 (n + 1)

end

end A031931.P18381565241977592668

namespace A031931

/-- `12+A031930(n+1)` -/
def P18381565241977592668.Spec : Prop :=
  ∀ n, P18381565241977592668.a n = A031931 (n + 1)

end A031931

/-! ## A031931.P16517579187730330433

`p?[A072573(n+1)+6]`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A031931

/-- `p?[A072573(n+1)+6]` -/
def P16517579187730330433.Spec : Prop :=
  ∀ n, P16517579187730330433.a n = A031931 (n + 1)

theorem P16517579187730330433.correct : P16517579187730330433.Spec := by
  intro n
  simp only [A031931, Nat.add_sub_cancel]

end A031931

/-! ## A031931.P3860019028627121273

`∩[A092216(n+1), A303214(n+1)]`
-/

namespace A031931.P3860019028627121273
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092216 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303214 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031931.P3860019028627121273

namespace A031931

/-- `∩[A092216(n+1), A303214(n+1)]` -/
def P3860019028627121273.Spec : Prop :=
  ∀ n, (P3860019028627121273.a n : ℤ) = A031931 (n + 1)

end A031931

/-! ## A031931.P3371849215892906927

`p?[A072569(n+1)+6]`
-/

namespace A031931.P3371849215892906927
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072569 (n + 1) + 6

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A031931.P3371849215892906927

namespace A031931

/-- `p?[A072569(n+1)+6]` -/
def P3371849215892906927.Spec : Prop :=
  ∀ n, P3371849215892906927.a n = A031931 (n + 1)

end A031931

/-! ## A031931.P6057751701411231442

`A045319(A320704(n+1))`
-/

namespace A031931.P6057751701411231442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (A320704 (n + 1)).toNat

end

end A031931.P6057751701411231442

namespace A031931

/-- `A045319(A320704(n+1))` -/
def P6057751701411231442.Spec : Prop :=
  ∀ n, P6057751701411231442.a n = A031931 (n + 1)

end A031931

/-! ## A031931.P8925115781839681893

`A000040(A320704(n+1)+1)`
-/

namespace A031931.P8925115781839681893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A320704 (n + 1) + 1).toNat

end

end A031931.P8925115781839681893

namespace A031931

/-- `A000040(A320704(n+1)+1)` -/
def P8925115781839681893.Spec : Prop :=
  ∀ n, P8925115781839681893.a n = A031931 (n + 1)

end A031931

/-! ## A031931.P6697739805769352554

`A151800(A031930(n+1))`
-/

namespace A031931.P6697739805769352554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151800 (A031930 (n + 1)).toNat

end

end A031931.P6697739805769352554

namespace A031931

/-- `A151800(A031930(n+1))` -/
def P6697739805769352554.Spec : Prop :=
  ∀ n, P6697739805769352554.a n = A031931 (n + 1)

end A031931

/-! ## A031931.P18344149707908387789

`record[A006530(A072573(n+1)+6)]`
-/

namespace A031931.P18344149707908387789
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A072573 (n + 1) + 6).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A031931.P18344149707908387789

namespace A031931

/-- `record[A006530(A072573(n+1)+6)]` -/
def P18344149707908387789.Spec : Prop :=
  ∀ n, P18344149707908387789.a n = A031931 (n + 1)

end A031931

/-! ## A031931.P9520885422622696236

`A003961(A031930(n+1))`
-/

namespace A031931.P9520885422622696236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003961 (A031930 (n + 1)).toNat

end

end A031931.P9520885422622696236

namespace A031931

/-- `A003961(A031930(n+1))` -/
def P9520885422622696236.Spec : Prop :=
  ∀ n, P9520885422622696236.a n = A031931 (n + 1)

end A031931

/-! ## A031931.P3062873785000747976

`p?[A073830(A024675(n+1))+2]`
-/

namespace A031931.P3062873785000747976
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073830 (A024675 (n + 1)).toNat + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A031931.P3062873785000747976

namespace A031931

/-- `p?[A073830(A024675(n+1))+2]` -/
def P3062873785000747976.Spec : Prop :=
  ∀ n, P3062873785000747976.a n = A031931 (n + 1)

end A031931

/-! ## A031931.P2081755949032954743

`record[A014963(A072573(n+1)+6)]`
-/

namespace A031931.P2081755949032954743
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A072573 (n + 1) + 6).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A031931.P2081755949032954743

namespace A031931

/-- `record[A014963(A072573(n+1)+6)]` -/
def P2081755949032954743.Spec : Prop :=
  ∀ n, P2081755949032954743.a n = A031931 (n + 1)

end A031931

/-! ## A031931.P11732494960859361864

`p?[A146308(A001043(n+2)/2)]`
-/

namespace A031931.P11732494960859361864
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146308 (SequenceMachineLib.roundAway ((A001043 (n + 2) : ℚ) / 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A031931.P11732494960859361864

namespace A031931

/-- `p?[A146308(A001043(n+2)/2)]` -/
def P11732494960859361864.Spec : Prop :=
  ∀ n, P11732494960859361864.a n = A031931 (n + 1)

end A031931

/-!
# A031932: Lower prime of a pair of consecutive primes having a difference of 14.

The programs for A031932, there is no canonical definition to state claims against.
-/

/-! ## A031932.P8051495772209859262

`A000040(A320705(n+1))`
-/

namespace A031932.P8051495772209859262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A320705 (n + 1)).toNat

end

end A031932.P8051495772209859262

/-! ## A031932.P9787053128351862755

`A031933(n)-3-22/2`
-/

namespace A031932.P9787053128351862755
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A031933 n - 3 : ℚ) - (22 : ℚ) / 2

end

end A031932.P9787053128351862755

/-! ## A031932.P15519855093047848730

`A023456(n)+A031933(n)-n`
-/

namespace A031932.P15519855093047848730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023456 n + (A031933 n - (n : ℤ))

end

end A031932.P15519855093047848730

/-! ## A031932.P5070671729914231268

`∩[A124586(n+1), A153417(n+1)]`
-/

namespace A031932.P5070671729914231268
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124586 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153417 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031932.P5070671729914231268

/-! ## A031932.P18025989306841239886

`A045319(A320705(n+1)-1)`
-/

namespace A031932.P18025989306841239886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (A320705 (n + 1) - 1).toNat

end

end A031932.P18025989306841239886

/-! ## A031932.P15911162700783733379

`A065091(A320705(n+1)-1)`
-/

namespace A031932.P15911162700783733379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (A320705 (n + 1) - 1).toNat

end

end A031932.P15911162700783733379

/-! ## A031932.P3850816894397447478

`A008578(A320705(n+1)+1)`
-/

namespace A031932.P3850816894397447478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A320705 (n + 1) + 1).toNat

end

end A031932.P3850816894397447478

/-! ## A031932.P12767624388032132267

`A000203(A031933(n))-15`
-/

namespace A031932.P12767624388032132267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A031933 n).toNat - 15

end

end A031932.P12767624388032132267

/-! ## A031932.P7759111910953831977

`A174350(A000124(n+7)-(n+1))`
-/

namespace A031932.P7759111910953831977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174350 (A000124 (n + 7) - (n + 1 : ℤ)).toNat

end

end A031932.P7759111910953831977

/-! ## A031932.P13239776941521288739

`A023456(A031933(n))`
-/

namespace A031932.P13239776941521288739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023456 (A031933 n).toNat

end

end A031932.P13239776941521288739

/-!
# A031933: Upper prime of a difference of 14 between consecutive primes.

The programs for A031933, there is no canonical definition to state claims against.
-/

/-! ## A031933.P14242511731998250191

`A031932(1+n)+14`
-/

namespace A031933.P14242511731998250191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031932 (1 + n) + 14

end

end A031933.P14242511731998250191

/-! ## A031933.P2291083477362544509

`∩[A124586(n+1), A153417(n+1)]+14`
-/

namespace A031933.P2291083477362544509
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124586 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153417 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n + 14

end

end A031933.P2291083477362544509

/-! ## A031933.P17914865290632282778

`A045319(A320705(1+n))`
-/

namespace A031933.P17914865290632282778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (A320705 (1 + n)).toNat

end

end A031933.P17914865290632282778

/-! ## A031933.P8254758512692230320

`A000040(A320705(n+1)+1)`
-/

namespace A031933.P8254758512692230320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A320705 (n + 1) + 1).toNat

end

end A031933.P8254758512692230320

/-! ## A031933.P15332332661007395716

`A008578(A320705(n+1)+2)`
-/

namespace A031933.P15332332661007395716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A320705 (n + 1) + 2).toNat

end

end A031933.P15332332661007395716

/-! ## A031933.P2993206752355651351

`A151800(A031932(n+1))`
-/

namespace A031933.P2993206752355651351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151800 (A031932 (n + 1)).toNat

end

end A031933.P2993206752355651351

/-! ## A031933.P5340905008856127503

`A003961(A031932(n+1))`
-/

namespace A031933.P5340905008856127503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003961 (A031932 (n + 1)).toNat

end

end A031933.P5340905008856127503

/-!
# A031934: Lower prime of a pair of consecutive primes having a difference of 16.

The programs for A031934, there is no canonical definition to state claims against.
-/

/-! ## A031934.P4379027690314858974

`A000040(A320706(n+1))`
-/

namespace A031934.P4379027690314858974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A320706 (n + 1)).toNat

end

end A031934.P4379027690314858974

/-! ## A031934.P18321041282262941428

`A031935(n)-16`
-/

namespace A031934.P18321041282262941428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031935 n - 16

end

end A031934.P18321041282262941428

/-! ## A031934.P11933446861673318374

`∩[A049488(n+1), A124587(n+1)]`
-/

namespace A031934.P11933446861673318374
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049488 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124587 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031934.P11933446861673318374

/-! ## A031934.P8625245541993877623

`∩[A049488(n+1), A124586(n+1)]`
-/

namespace A031934.P8625245541993877623
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049488 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124586 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031934.P8625245541993877623

/-! ## A031934.P9648482708671888694

`A045319(A320706(n+1)-1)`
-/

namespace A031934.P9648482708671888694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (A320706 (n + 1) - 1).toNat

end

end A031934.P9648482708671888694

/-! ## A031934.P10739161396060389637

`A065091(A320706(n+1)-1)`
-/

namespace A031934.P10739161396060389637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (A320706 (n + 1) - 1).toNat

end

end A031934.P10739161396060389637

/-! ## A031934.P4817659202780460017

`A008578(1+A320706(n+1))`
-/

namespace A031934.P4817659202780460017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (1 + A320706 (n + 1)).toNat

end

end A031934.P4817659202780460017

/-! ## A031934.P14052476366903583294

`A219606(2*A320706(n+1))`
-/

namespace A031934.P14052476366903583294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219606 (2 * A320706 (n + 1)).toNat

end

end A031934.P14052476366903583294

/-! ## A031934.P7795820628628854907

`A174350(A000124(n+7)+7)`
-/

namespace A031934.P7795820628628854907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174350 (A000124 (n + 7) + 7).toNat

end

end A031934.P7795820628628854907

/-! ## A031934.P3199624237194606095

`A065769(A031935(n))`
-/

namespace A031934.P3199624237194606095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065769 (A031935 n).toNat

end

end A031934.P3199624237194606095

/-!
# A031935: Upper prime of a difference of 16 between consecutive primes.

The programs for A031935, there is no canonical definition to state claims against.
-/

/-! ## A031935.P16963153492270366607

`A031934(1+n)+16`
-/

namespace A031935.P16963153492270366607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031934 (1 + n) + 16

end

end A031935.P16963153492270366607

/-! ## A031935.P10641089740630362211

`A055670(A320706(n+1)+1)-1`
-/

namespace A031935.P10641089740630362211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055670 (A320706 (n + 1) + 1).toNat - 1

end

end A031935.P10641089740630362211

/-! ## A031935.P4716365122159171682

`A045319(A320706(1+n))`
-/

namespace A031935.P4716365122159171682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (A320706 (1 + n)).toNat

end

end A031935.P4716365122159171682

/-! ## A031935.P18295075903892985533

`A065091(A320706(n+1))`
-/

namespace A031935.P18295075903892985533
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (A320706 (n + 1)).toNat

end

end A031935.P18295075903892985533

/-! ## A031935.P14683562928582141170

`A000040(A320706(1+n)+1)`
-/

namespace A031935.P14683562928582141170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A320706 (1 + n) + 1).toNat

end

end A031935.P14683562928582141170

/-! ## A031935.P9159375220343877250

`A008578(2+A320706(n+1))`
-/

namespace A031935.P9159375220343877250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (2 + A320706 (n + 1)).toNat

end

end A031935.P9159375220343877250

/-! ## A031935.P13841258656315782022

`A151800(A031934(n+1))`
-/

namespace A031935.P13841258656315782022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151800 (A031934 (n + 1)).toNat

end

end A031935.P13841258656315782022

/-! ## A031935.P4815552551508446262

`A219606(2*(A320706(n+1)+1))`
-/

namespace A031935.P4815552551508446262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219606 (2 * (A320706 (n + 1) + 1)).toNat

end

end A031935.P4815552551508446262

/-! ## A031935.P6587071340411181768

`A067792(A031934(n+1))`
-/

namespace A031935.P6587071340411181768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067792 (A031934 (n + 1)).toNat

end

end A031935.P6587071340411181768

/-!
# A031936: Lower prime of a difference of 18 between consecutive primes.

The programs for A031936, there is no canonical definition to state claims against.
-/

/-! ## A031936.P10530916670316278447

`A000040(A320707(n+1))`
-/

namespace A031936.P10530916670316278447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A320707 (n + 1)).toNat

end

end A031936.P10530916670316278447

/-! ## A031936.P2722782438085896860

`A031937(n)-18`
-/

namespace A031936.P2722782438085896860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031937 n - 18

end

end A031936.P2722782438085896860

/-! ## A031936.P15546283648070766541

`∩[A117838(n+1), A153418(n+1)]`
-/

namespace A031936.P15546283648070766541
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117838 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153418 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031936.P15546283648070766541

/-! ## A031936.P7146006537605516195

`A008578(A320707(n+1)+1)`
-/

namespace A031936.P7146006537605516195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A320707 (n + 1) + 1).toNat

end

end A031936.P7146006537605516195

/-! ## A031936.P13553490362247585501

`A045319(A320707(n+1)-1)`
-/

namespace A031936.P13553490362247585501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (A320707 (n + 1) - 1).toNat

end

end A031936.P13553490362247585501

/-! ## A031936.P6849537057751742349

`A065091(A320707(n+1)-1)`
-/

namespace A031936.P6849537057751742349
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (A320707 (n + 1) - 1).toNat

end

end A031936.P6849537057751742349

/-! ## A031936.P16683149602430336376

`A065769(A031937(n))`
-/

namespace A031936.P16683149602430336376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065769 (A031937 n).toNat

end

end A031936.P16683149602430336376

/-!
# A031937: Upper prime of a difference of 18 between consecutive primes.

The programs for A031937, there is no canonical definition to state claims against.
-/

/-! ## A031937.P6049155019209241567

`A031936(n+1)+18`
-/

namespace A031937.P6049155019209241567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031936 (n + 1) + 18

end

end A031937.P6049155019209241567

/-! ## A031937.P16151465361569561307

`A045319(A320707(1+n))`
-/

namespace A031937.P16151465361569561307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (A320707 (1 + n)).toNat

end

end A031937.P16151465361569561307

/-! ## A031937.P17762161882570048718

`A000040(A320707(1+n)+1)`
-/

namespace A031937.P17762161882570048718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A320707 (1 + n) + 1).toNat

end

end A031937.P17762161882570048718

/-! ## A031937.P6801905078000609865

`A008578(A320707(n+1)+2)`
-/

namespace A031937.P6801905078000609865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A320707 (n + 1) + 2).toNat

end

end A031937.P6801905078000609865

/-! ## A031937.P8219237442338587483

`A006093(A320707(n+1)+1)+1`
-/

namespace A031937.P8219237442338587483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (A320707 (n + 1) + 1).toNat + 1

end

end A031937.P8219237442338587483

/-! ## A031937.P853122984783137062

`A151800(A031936(n+1))`
-/

namespace A031937.P853122984783137062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151800 (A031936 (n + 1)).toNat

end

end A031937.P853122984783137062

/-! ## A031937.P17326828625144258012

`A067792(A031936(n+1))`
-/

namespace A031937.P17326828625144258012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067792 (A031936 (n + 1)).toNat

end

end A031937.P17326828625144258012

/-!
# A031938: Lower prime of a difference of 20 between consecutive primes.

The programs for A031938, there is no canonical definition to state claims against.
-/

/-! ## A031938.P6932106611724414363

`A000040(A320708(n+1))`
-/

namespace A031938.P6932106611724414363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A320708 (n + 1)).toNat

end

end A031938.P6932106611724414363

/-! ## A031938.P17749555671544840584

`A031939(1+n)-20`
-/

namespace A031938.P17749555671544840584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031939 (1 + n) - 20

end

end A031938.P17749555671544840584

/-! ## A031938.P9655665430714534536

`p?[A290450(n+1)+20]-20`
-/

namespace A031938.P9655665430714534536
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290450 (n + 1) + 20

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) - 20

end

end A031938.P9655665430714534536

/-! ## A031938.P13104002185495710347

`∩[A153419(n+1), A290450(n+1)]`
-/

namespace A031938.P13104002185495710347
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153419 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290450 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031938.P13104002185495710347

/-! ## A031938.P10500138850046373384

`∩[A153419(n+1), A164513(n+1)]`
-/

namespace A031938.P10500138850046373384
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153419 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164513 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031938.P10500138850046373384

/-! ## A031938.P9518088917070575423

`A008578(A320708(n+1)+1)`
-/

namespace A031938.P9518088917070575423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A320708 (n + 1) + 1).toNat

end

end A031938.P9518088917070575423

/-! ## A031938.P8006603988088217714

`A045319(A320708(n+1)-1)`
-/

namespace A031938.P8006603988088217714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (A320708 (n + 1) - 1).toNat

end

end A031938.P8006603988088217714

/-! ## A031938.P1689210930045287430

`A065091(A320708(n+1)-1)`
-/

namespace A031938.P1689210930045287430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (A320708 (n + 1) - 1).toNat

end

end A031938.P1689210930045287430

/-! ## A031938.P10650624978303976432

`A004139(A320708(n+1)-2)`
-/

namespace A031938.P10650624978303976432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (A320708 (n + 1) - 2).toNat

end

end A031938.P10650624978303976432

/-! ## A031938.P6860222757864913483

`∑{d}[A320708(n+1), A007444(#)]`
-/

namespace A031938.P6860222757864913483
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320708 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A007444 d

end

end A031938.P6860222757864913483

/-! ## A031938.P2666886520458661060

`A006005(A320708(2*(n+1)-(n+1)))`
-/

namespace A031938.P2666886520458661060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (A320708 (2 * (n + 1) - (n + 1))).toNat

end

end A031938.P2666886520458661060

/-! ## A031938.P3637382043590330703

`A151799(A031939(n+1))`
-/

namespace A031938.P3637382043590330703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151799 (A031939 (n + 1)).toNat

end

end A031938.P3637382043590330703

/-! ## A031938.P2158806708504938975

`A073846(2*A320708(n+1))`
-/

namespace A031938.P2158806708504938975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073846 (2 * A320708 (n + 1)).toNat

end

end A031938.P2158806708504938975

/-!
# A031939: Upper prime of a difference of 20 between consecutive primes.

The programs for A031939, there is no canonical definition to state claims against.
-/

/-! ## A031939.P18289213641631697734

`A031938(n+1)+20`
-/

namespace A031939.P18289213641631697734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031938 (n + 1) + 20

end

end A031939.P18289213641631697734

/-! ## A031939.P9576339302017852594

`p?[A290450(n+1)+20]`
-/

namespace A031939.P9576339302017852594
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290450 (n + 1) + 20

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A031939.P9576339302017852594

/-! ## A031939.P2473140352009526485

`p?[A164513(n+1)+20]`
-/

namespace A031939.P2473140352009526485
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164513 (n + 1) + 20

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A031939.P2473140352009526485

/-! ## A031939.P2528237071441804960

`A055670(A320708(n+1)+1)-1`
-/

namespace A031939.P2528237071441804960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055670 (A320708 (n + 1) + 1).toNat - 1

end

end A031939.P2528237071441804960

/-! ## A031939.P9880091840618407709

`A045319(A320708(n+1))`
-/

namespace A031939.P9880091840618407709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (A320708 (n + 1)).toNat

end

end A031939.P9880091840618407709

/-! ## A031939.P17031220815507598824

`A000040(A320708(n+1)+1)`
-/

namespace A031939.P17031220815507598824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A320708 (n + 1) + 1).toNat

end

end A031939.P17031220815507598824

/-! ## A031939.P12973496011159183562

`A006005(A320708(n+1)+1)`
-/

namespace A031939.P12973496011159183562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (A320708 (n + 1) + 1).toNat

end

end A031939.P12973496011159183562

/-! ## A031939.P15066651621987958358

`A004139(A320708(n+1)-1)`
-/

namespace A031939.P15066651621987958358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (A320708 (n + 1) - 1).toNat

end

end A031939.P15066651621987958358

/-! ## A031939.P3932310332811490121

`A008578(A320708(n+1)+2)`
-/

namespace A031939.P3932310332811490121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A320708 (n + 1) + 2).toNat

end

end A031939.P3932310332811490121

/-! ## A031939.P9196491902382618693

`∑{d}[A320708(n+1)+1, A007444(#)]`
-/

namespace A031939.P9196491902382618693
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320708 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A007444 d

end

end A031939.P9196491902382618693

/-! ## A031939.P17559187456000755584

`A151800(A031938(n+1))`
-/

namespace A031939.P17559187456000755584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151800 (A031938 (n + 1)).toNat

end

end A031939.P17559187456000755584

/-! ## A031939.P6184393074717502629

`A073846(2*(A320708(n+1)+1))`
-/

namespace A031939.P6184393074717502629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073846 (2 * (A320708 (n + 1) + 1)).toNat

end

end A031939.P6184393074717502629

/-!
# A031940: Length of longest legal domino snake using full set of dominoes up to [n:n].

The programs for A031940, the canonical program `A031940.P15671098890164078666` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031940 has offset 1).

The definition of A031940 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A031940.P15671098890164078666

`ogf((1+2x+x^2-x^3+x^4)/(1-x-2x^2+2x^3+x^4-x^5))`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A031940

/-- `ogf((1+2x+x^2-x^3+x^4)/(1-x-2x^2+2x^3+x^4-x^5))` -/
def P15671098890164078666.Spec : Prop :=
  ∀ n, P15671098890164078666.a n = A031940 (n + 1)

theorem P15671098890164078666.correct : P15671098890164078666.Spec := by
  intro n
  simp only [A031940, Nat.add_sub_cancel]

end A031940

/-! ## A031940.P8210928387164360976

`((-1)^(n+1)*(2-(n+1))+2+n+1+2*(n+1)²)/4`
-/

namespace A031940.P8210928387164360976
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((-1) ^ (n + 1) * (2 - (n + 1 : ℤ)) + (2 + (n + 1) + 2 * (n + 1) ^ 2 : ℤ) : ℚ) / 4

end

end A031940.P8210928387164360976

namespace A031940

/-- `((-1)^(n+1)*(2-(n+1))+2+n+1+2*(n+1)²)/4` -/
def P8210928387164360976.Spec : Prop :=
  ∀ n, P8210928387164360976.a n = (A031940 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P8210928387164360976.correct : P8210928387164360976.Spec := by
  sequence_tactic Tactics.generating_function [A031940] [A031940.P8210928387164360976.a, A031940.P15671098890164078666.a] [] {numerator := [1, 2, 1, -1, 1], denominator := [1, -1, -2, 2, 1, -1], expansion := "canonical", features := ["zpow"]}

end A031940

/-! ## A031940.P14439370082671520226

`or(1, n)+n+a(n-2)` with `a(0)=1, a(1)=3`
-/

namespace A031940.P14439370082671520226
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n a =>
  Nat.lor 1 n + (n + a (n - 2))

end

end A031940.P14439370082671520226

namespace A031940

/-- `or(1, n)+n+a(n-2)` -/
def P14439370082671520226.Spec : Prop :=
  ∀ n, (P14439370082671520226.a n : ℤ) = A031940 (n + 1)

end A031940

/-! ## A031940.P12527250936994652118

`ceil(n*(or(1, n)/2+1))+1`
-/

namespace A031940.P12527250936994652118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℚ) * ((Nat.lor 1 n : ℚ) / 2 + 1)⌉ + 1

end

end A031940.P12527250936994652118

namespace A031940

/-- `ceil(n*(or(1, n)/2+1))+1` -/
def P12527250936994652118.Spec : Prop :=
  ∀ n, P12527250936994652118.a n = A031940 (n + 1)

end A031940

/-! ## A031940.P17609098251704641032

`xor(1, n+2)*ceil(n/2)+1`
-/

namespace A031940.P17609098251704641032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.xor 1 (n + 2) : ℤ) * ⌈(n : ℚ) / 2⌉ + 1

end

end A031940.P17609098251704641032

namespace A031940

/-- `xor(1, n+2)*ceil(n/2)+1` -/
def P17609098251704641032.Spec : Prop :=
  ∀ n, P17609098251704641032.a n = A031940 (n + 1)

end A031940

/-! ## A031940.P3444946282989974469

`(xor(1, n)+2)*∑[n%2]+1`
-/

namespace A031940.P3444946282989974469
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (Nat.xor 1 n + 2) * (∑ j ∈ Finset.range (n + 1), f1 j) + 1

end

end A031940.P3444946282989974469

namespace A031940

/-- `(xor(1, n)+2)*∑[n%2]+1` -/
def P3444946282989974469.Spec : Prop :=
  ∀ n, (P3444946282989974469.a n : ℤ) = A031940 (n + 1)

end A031940

/-! ## A031940.P9503478511387276050

`∑[n+1]-Δ[C(floor(n/2), 2)]`
-/

namespace A031940.P9503478511387276050
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ⌊(n : ℚ) / 2⌋.toNat 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - ((f2 (n + 1) : ℤ) - (f2 n : ℤ))

end

end A031940.P9503478511387276050

namespace A031940

/-- `∑[n+1]-Δ[C(floor(n/2), 2)]` -/
def P9503478511387276050.Spec : Prop :=
  ∀ n, P9503478511387276050.a n = A031940 (n + 1)

end A031940

/-! ## A031940.P6195447221902001254

`∑[∑[xor(1, 2-a(n-1))]]` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A031940.P6195447221902001254
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1] fun n f2 =>
  Int.xor 1 (2 - f2 (n - 1))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A031940.P6195447221902001254

namespace A031940

/-- `∑[∑[xor(1, 2-a(n-1))]]` -/
def P6195447221902001254.Spec : Prop :=
  ∀ n, P6195447221902001254.a n = A031940 (n + 1)

end A031940

/-! ## A031940.P12864245870106344575

`(n-1)*∑[1-a(n-1)]+n+2` with `a(0)=1`
-/

namespace A031940.P12864245870106344575
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  1 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) * (∑ j ∈ Finset.range (n + 1), f1 j) + (n + 2 : ℤ)

end

end A031940.P12864245870106344575

namespace A031940

/-- `(n-1)*∑[1-a(n-1)]+n+2` -/
def P12864245870106344575.Spec : Prop :=
  ∀ n, P12864245870106344575.a n = A031940 (n + 1)

end A031940

/-! ## A031940.P7326393934740197856

`2*n+a(n-2)+a(n-1)%n` with `a(0)=1, a(1)=3`
-/

namespace A031940.P7326393934740197856
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n a =>
  2 * n + (a (n - 2) + a (n - 1) % n)

end

end A031940.P7326393934740197856

namespace A031940

/-- `2*n+a(n-2)+a(n-1)%n` -/
def P7326393934740197856.Spec : Prop :=
  ∀ n, (P7326393934740197856.a n : ℤ) = A031940 (n + 1)

end A031940

/-! ## A031940.P11785797159628484839

`A266287(n)+1`
-/

namespace A031940.P11785797159628484839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266287 n + 1

end

end A031940.P11785797159628484839

namespace A031940

/-- `A266287(n)+1` -/
def P11785797159628484839.Spec : Prop :=
  ∀ n, P11785797159628484839.a n = A031940 (n + 1)

end A031940

/-! ## A031940.P357259873528544903

`∑[A266286(n)]+1`
-/

namespace A031940.P357259873528544903
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266286 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A031940.P357259873528544903

namespace A031940

/-- `∑[A266286(n)]+1` -/
def P357259873528544903.Spec : Prop :=
  ∀ n, P357259873528544903.a n = A031940 (n + 1)

end A031940

/-! ## A031940.P3659482797043879379

`∑[∑[A099570(n)]+n]`
-/

namespace A031940.P3659482797043879379
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099570 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A031940.P3659482797043879379

namespace A031940

/-- `∑[∑[A099570(n)]+n]` -/
def P3659482797043879379.Spec : Prop :=
  ∀ n, P3659482797043879379.a n = A031940 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P3659482797043879379.correct : P3659482797043879379.Spec := by
  sequence_tactic Tactics.window7_closers_references [A031940] [A031940.P3659482797043879379.f2, A031940.P3659482797043879379.f1, A031940.P3659482797043879379.a, A031940.P15671098890164078666.a] [A099570, A099570.P11583572729929615613.a]

end A031940

/-! ## A031940.P16490702547038088134

`(n+1)²-A128223(n)`
-/

namespace A031940.P16490702547038088134
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) - A128223 n

end

end A031940.P16490702547038088134

namespace A031940

/-- `(n+1)²-A128223(n)` -/
def P16490702547038088134.Spec : Prop :=
  ∀ n, P16490702547038088134.a n = A031940 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P16490702547038088134.correct : P16490702547038088134.Spec := by
  sequence_tactic Tactics.common_recurrence [A031940] [A031940.P16490702547038088134.a, A031940.P15671098890164078666.a] [A128223, A128223.P18118016430647137938.a] {expansion := "canonical", numerator := [1, 2, 1, -1, 1], denominator := [1, -1, -2, 2, 1, -1], common := [1, -1, -2, 2, 1, -1], part := [1, -1, -2, 2, 1, -1], cofactor := [1], base := 5, partial_sum := 0, terms := [[[0, 0, 0, 0, 0], [1, -1, -2, 2, 1, -1], [1], 0, 0, [5, 1, 2, 3, 4, 5]]]}

end A031940

/-! ## A031940.P3045141040139684412

`∑[A097140(n)+n]+1`
-/

namespace A031940.P3045141040139684412
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097140 n + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A031940.P3045141040139684412

namespace A031940

/-- `∑[A097140(n)+n]+1` -/
def P3045141040139684412.Spec : Prop :=
  ∀ n, P3045141040139684412.a n = A031940 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3045141040139684412.correct : P3045141040139684412.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031940] [A031940.P3045141040139684412.f1, A031940.P3045141040139684412.a, A031940.P15671098890164078666.a] [A097140, A097140.P16329895557312567376.a]

end A031940

/-! ## A031940.P5070799318360383333

`A031878(n+1)+1+n`
-/

namespace A031940.P5070799318360383333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031878 (n + 1) + 1 + (n : ℤ)

end

end A031940.P5070799318360383333

namespace A031940

/-- `A031878(n+1)+1+n` -/
def P5070799318360383333.Spec : Prop :=
  ∀ n, P5070799318360383333.a n = A031940 (n + 1)

end A031940

/-! ## A031940.P3229267450237206931

`or(n%2, ∑[A123684(n+1)])`
-/

namespace A031940.P3229267450237206931
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123684 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor ((n % 2 : ℕ) : ℤ) (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A031940.P3229267450237206931

namespace A031940

/-- `or(n%2, ∑[A123684(n+1)])` -/
def P3229267450237206931.Spec : Prop :=
  ∀ n, P3229267450237206931.a n = A031940 (n + 1)

end A031940

/-! ## A031940.P16214915269268551107

`A074148(n+1)-gcd(n, ∑[n])`
-/

namespace A031940.P16214915269268551107
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074148 (n + 1) - (Nat.gcd n (∑ j ∈ Finset.range (n + 1), f1 j) : ℤ)

end

end A031940.P16214915269268551107

namespace A031940

/-- `A074148(n+1)-gcd(n, ∑[n])` -/
def P16214915269268551107.Spec : Prop :=
  ∀ n, P16214915269268551107.a n = A031940 (n + 1)

end A031940

/-! ## A031940.P13019351344217631512

`or(char[Δ[n²]], A093005(n+1))`
-/

namespace A031940.P13019351344217631512
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) (A093005 (n + 1))

end

end A031940.P13019351344217631512

namespace A031940

/-- `or(char[Δ[n²]], A093005(n+1))` -/
def P13019351344217631512.Spec : Prop :=
  ∀ n, P13019351344217631512.a n = A031940 (n + 1)

end A031940

/-! ## A031940.P11796426502908016212

`∑[A109613(n)+n-a(n-1)]` with `a(0)=1, a(1)=2`
-/

namespace A031940.P11796426502908016212
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  A109613 n + (n : ℤ) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A031940.P11796426502908016212

namespace A031940

/-- `∑[A109613(n)+n-a(n-1)]` -/
def P11796426502908016212.Spec : Prop :=
  ∀ n, P11796426502908016212.a n = A031940 (n + 1)

end A031940

/-!
# A031941: Numbers without consecutive equal base 3 digits.

The programs for A031941, there is no canonical definition to state claims against.
-/

/-! ## A031941.P6113455659719602383

`A043089(1+n)`
-/

namespace A031941.P6113455659719602383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043089 (1 + n)

end

end A031941.P6113455659719602383

/-! ## A031941.P17932898174902353907

`∑[abs(Δ[A043089(n)])]`
-/

namespace A031941.P17932898174902353907
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043089 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A031941.P17932898174902353907

/-! ## A031941.P15319199977204666099

`record[A043089(abs(1-n))]`
-/

namespace A031941.P15319199977204666099
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043089 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A031941.P15319199977204666099

/-! ## A031941.P15648953307677282792

`∑[A000027(Δ[A043089(n)])]`
-/

namespace A031941.P15648953307677282792
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043089 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A031941.P15648953307677282792

/-! ## A031941.P5837095136947447617

`eq[1, A043277(n+1)]+1`
-/

namespace A031941.P5837095136947447617
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043277 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A031941.P5837095136947447617

/-! ## A031941.P7515271676507205056

`filter[A043089(n), A060584(#)]`
-/

namespace A031941.P7515271676507205056
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043089 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A060584 (f1 j).toNat = 1) n)

end

end A031941.P7515271676507205056

/-! ## A031941.P775329562438497187

`filter[A043089(n), A168182(#)]`
-/

namespace A031941.P775329562438497187
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043089 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A168182 (f1 j).toNat = 1) n)

end

end A031941.P775329562438497187

/-! ## A031941.P8673776597889527201

`eq[A043555(n), A080342(n+1)]`
-/

namespace A031941.P8673776597889527201
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043555 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080342 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A031941.P8673776597889527201

/-! ## A031941.P263157485376848885

`eq[A037818(n+1), A037826(n+1)]+1`
-/

namespace A031941.P263157485376848885
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037818 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037826 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A031941.P263157485376848885

/-! ## A031941.P17252049308933470455

`eq[A043555(n+1), A081604(n+1)]+1`
-/

namespace A031941.P17252049308933470455
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043555 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081604 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A031941.P17252049308933470455

/-! ## A031941.P8665572832788194049

`eq[n, A028310(n)*A043277(A028310(n))]`
-/

namespace A031941.P8665572832788194049
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 n * A043277 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031941.P8665572832788194049

/-! ## A031941.P18444570617130334097

`lt[A043277(n+1), A020639(A063228(n+1))]+1`
-/

namespace A031941.P18444570617130334097
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043277 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A063228 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A031941.P18444570617130334097

/-!
# A031942: Numbers with no consecutive equal base 4 digits.

The programs for A031942, there is no canonical definition to state claims against.
-/

/-! ## A031942.P3559799770064130185

`A043090(1+n)`
-/

namespace A031942.P3559799770064130185
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043090 (1 + n)

end

end A031942.P3559799770064130185

/-! ## A031942.P535693572588291052

`∑[abs(Δ[A043090(n)])]`
-/

namespace A031942.P535693572588291052
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043090 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A031942.P535693572588291052

/-! ## A031942.P7556443831385870788

`record[A043090(abs(1-n))]`
-/

namespace A031942.P7556443831385870788
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043090 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A031942.P7556443831385870788

/-! ## A031942.P7858596762902644637

`∑[A000027(Δ[A043090(n)])]`
-/

namespace A031942.P7858596762902644637
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043090 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A031942.P7858596762902644637

/-! ## A031942.P946617911422029732

`eq[1, A043278(1+n)]+1`
-/

namespace A031942.P946617911422029732
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043278 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A031942.P946617911422029732

/-! ## A031942.P12628134549942135757

`filter[A043090(n), A057427(#)]`
-/

namespace A031942.P12628134549942135757
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043090 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A057427 (f1 j).toNat = 1) n)

end

end A031942.P12628134549942135757

/-! ## A031942.P7531715576293873043

`eq[A037819(n+1), A037827(n+1)]+1`
-/

namespace A031942.P7531715576293873043
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037819 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037827 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A031942.P7531715576293873043

/-! ## A031942.P2111822005441430726

`eq[A043556(n+1), A110591(n+1)]+1`
-/

namespace A031942.P2111822005441430726
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043556 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110591 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A031942.P2111822005441430726

/-! ## A031942.P11698625656851634100

`eq[n, A028310(n)*A043278(A028310(n))]`
-/

namespace A031942.P11698625656851634100
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 n * A043278 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031942.P11698625656851634100

/-! ## A031942.P683094705883053831

`A065362(A043308(n+1))`
-/

namespace A031942.P683094705883053831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065362 (A043308 (n + 1)).toNat

end

end A031942.P683094705883053831

/-!
# A031943: Numbers with no consecutive equal base-5 digits.

The programs for A031943, there is no canonical definition to state claims against.
-/

/-! ## A031943.P515852214699755096

`A043091(1+n)`
-/

namespace A031943.P515852214699755096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043091 (1 + n)

end

end A031943.P515852214699755096

/-! ## A031943.P17572169586836523596

`∑[abs(Δ[A043091(n)])]`
-/

namespace A031943.P17572169586836523596
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043091 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A031943.P17572169586836523596

/-! ## A031943.P2256978926496765077

`record[A043091(abs(1-n))]`
-/

namespace A031943.P2256978926496765077
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043091 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A031943.P2256978926496765077

/-! ## A031943.P18249414843075207153

`∑[A028310(Δ[A043091(n)])]`
-/

namespace A031943.P18249414843075207153
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043091 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A031943.P18249414843075207153

/-! ## A031943.P11071511053885815179

`eq[1, A043279(1+n)]+1`
-/

namespace A031943.P11071511053885815179
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043279 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A031943.P11071511053885815179

/-! ## A031943.P3307660683722007215

`record[A000027(n+1)/A043279(n+1)]`
-/

namespace A031943.P3307660683722007215
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000027 (n + 1) : ℚ) / (A043279 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A031943.P3307660683722007215

/-! ## A031943.P5047495413475466211

`eq[A043557(n+1), A110592(n+1)]+1`
-/

namespace A031943.P5047495413475466211
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043557 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110592 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A031943.P5047495413475466211

/-! ## A031943.P15907392231888794527

`eq[n, A028310(n)*A043279(A028310(n))]`
-/

namespace A031943.P15907392231888794527
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 n * A043279 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031943.P15907392231888794527

/-! ## A031943.P9092020028937195744

`record[A008619(2*n)/A043279(n+1)]`
-/

namespace A031943.P9092020028937195744
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008619 (2 * n) : ℚ) / (A043279 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A031943.P9092020028937195744

/-! ## A031943.P2490539117268094826

`record[A028242(2*n)/A043279(n+1)]`
-/

namespace A031943.P2490539117268094826
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028242 (2 * n) : ℚ) / (A043279 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A031943.P2490539117268094826

/-! ## A031943.P15853040237526235527

`record[A029579(2*n)/A043279(n+1)]`
-/

namespace A031943.P15853040237526235527
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A029579 (2 * n) : ℚ) / (A043279 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A031943.P15853040237526235527

/-! ## A031943.P1490819858318525201

`record[A065033(n)/A043279(A065033(n))]`
-/

namespace A031943.P1490819858318525201
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A065033 n : ℚ) / (A043279 (A065033 n).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A031943.P1490819858318525201

/-! ## A031943.P521338590178035534

`record[A008611(n)/A043279(A008620(n))]`
-/

namespace A031943.P521338590178035534
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008611 n : ℚ) / (A043279 (A008620 n).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A031943.P521338590178035534

/-! ## A031943.P15808768477751104619

`record[A126759(n)/A043279(A126759(n))]`
-/

namespace A031943.P15808768477751104619
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A126759 n : ℚ) / (A043279 (A126759 n).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A031943.P15808768477751104619

/-! ## A031943.P10034277771021869087

`lt[n, A321801(A014263(n+1))]`
-/

namespace A031943.P10034277771021869087
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321801 (A014263 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A031943.P10034277771021869087

/-! ## A031943.P17928634124171500471

`eq[A054977(n), A196368(A007091(n))]`
-/

namespace A031943.P17928634124171500471
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054977 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196368 (A007091 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A031943.P17928634124171500471

/-! ## A031943.P10594487964554880919

`eq[A057427(n), A196368(A007091(n))]`
-/

namespace A031943.P10594487964554880919
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196368 (A007091 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A031943.P10594487964554880919

/-! ## A031943.P18246131070755950890

`eq[A158388(n), A196368(A007091(n))]`
-/

namespace A031943.P18246131070755950890
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158388 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196368 (A007091 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A031943.P18246131070755950890

/-!
# A031944: Numbers in which digits 0,1,2 all occur in base 3.

The programs for A031944, the canonical program `A031944.P1260323757507289481` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031944 has offset 1).

The definition of A031944 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A031944.P2239625173768667919

`comp[A154314(1+n)]`
-/

namespace A031944.P2239625173768667919
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154314 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A031944.P2239625173768667919

namespace A031944

/-- `comp[A154314(1+n)]` -/
def P2239625173768667919.Spec : Prop :=
  ∀ n, (P2239625173768667919.a n : ℤ) = A031944 (n + 1)

end A031944

/-! ## A031944.P16535477291193616630

`lt[2, A043530(n+1)]+1`
-/

namespace A031944.P16535477291193616630
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043530 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A031944.P16535477291193616630

namespace A031944

/-- `lt[2, A043530(n+1)]+1` -/
def P16535477291193616630.Spec : Prop :=
  ∀ n, (P16535477291193616630.a n : ℤ) = A031944 (n + 1)

end A031944

/-! ## A031944.P1544982229681819825

`eq[3, A043530(n+3)]+3`
-/

namespace A031944.P1544982229681819825
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043530 (n + 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 3

end

end A031944.P1544982229681819825

namespace A031944

/-- `eq[3, A043530(n+3)]+3` -/
def P1544982229681819825.Spec : Prop :=
  ∀ n, (P1544982229681819825.a n : ℤ) = A031944 (n + 1)

end A031944

/-! ## A031944.P1260323757507289481

`eq[A037897(n), A105220(n)]`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A031944

/-- `eq[A037897(n), A105220(n)]` -/
def P1260323757507289481.Spec : Prop :=
  ∀ n, (P1260323757507289481.a n : ℤ) = A031944 (n + 1)

theorem P1260323757507289481.correct : P1260323757507289481.Spec := by
  intro n
  simp only [A031944, Nat.add_sub_cancel]

end A031944

/-! ## A031944.P11403533810753295968

`∩[A081605(n+1), A125293(n+1)]`
-/

namespace A031944.P11403533810753295968
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081605 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125293 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031944.P11403533810753295968

namespace A031944

/-- `∩[A081605(n+1), A125293(n+1)]` -/
def P11403533810753295968.Spec : Prop :=
  ∀ n, (P11403533810753295968.a n : ℤ) = A031944 (n + 1)

end A031944

/-! ## A031944.P13960175109313415154

`lt[2, A212193(n)]`
-/

namespace A031944.P13960175109313415154
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212193 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A031944.P13960175109313415154

namespace A031944

/-- `lt[2, A212193(n)]` -/
def P13960175109313415154.Spec : Prop :=
  ∀ n, (P13960175109313415154.a n : ℤ) = A031944 (n + 1)

end A031944

/-! ## A031944.P9678256547906330252

`eq[3, A212193(n+1)]+1`
-/

namespace A031944.P9678256547906330252
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212193 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A031944.P9678256547906330252

namespace A031944

/-- `eq[3, A212193(n+1)]+1` -/
def P9678256547906330252.Spec : Prop :=
  ∀ n, (P9678256547906330252.a n : ℤ) = A031944 (n + 1)

end A031944

/-! ## A031944.P8893485757238730662

`lt[2, A043530(A028310(n))]`
-/

namespace A031944.P8893485757238730662
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043530 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A031944.P8893485757238730662

namespace A031944

/-- `lt[2, A043530(A028310(n))]` -/
def P8893485757238730662.Spec : Prop :=
  ∀ n, (P8893485757238730662.a n : ℤ) = A031944 (n + 1)

end A031944

/-! ## A031944.P2367722642208661951

`eq[1, A043555(A319651(n))-2]`
-/

namespace A031944.P2367722642208661951
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043555 (A319651 n).toNat - 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031944.P2367722642208661951

namespace A031944

/-- `eq[1, A043555(A319651(n))-2]` -/
def P2367722642208661951.Spec : Prop :=
  ∀ n, (P2367722642208661951.a n : ℤ) = A031944 (n + 1)

end A031944

/-! ## A031944.P15693906712896084210

`eq[A157532(n+1), A212193(n)]`
-/

namespace A031944.P15693906712896084210
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157532 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212193 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A031944.P15693906712896084210

namespace A031944

/-- `eq[A157532(n+1), A212193(n)]` -/
def P15693906712896084210.Spec : Prop :=
  ∀ n, (P15693906712896084210.a n : ℤ) = A031944 (n + 1)

end A031944

/-! ## A031944.P1530978743994887624

`eq[A165024(n+1), A212193(n)]`
-/

namespace A031944.P1530978743994887624
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165024 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212193 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A031944.P1530978743994887624

namespace A031944

/-- `eq[A165024(n+1), A212193(n)]` -/
def P1530978743994887624.Spec : Prop :=
  ∀ n, (P1530978743994887624.a n : ℤ) = A031944 (n + 1)

end A031944

/-!
# A031945: Numbers in which 0,1,2,3 all occur in base 4.

The programs for A031945, there is no canonical definition to state claims against.
-/

/-! ## A031945.P973611059860410522

`lt[3, A043531(A028310(n))]`
-/

namespace A031945.P973611059860410522
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043531 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A031945.P973611059860410522

/-! ## A031945.P2742661689469740898

`A020725(eq[4, A043531(n+1)])`
-/

namespace A031945.P2742661689469740898
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043531 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A031945.P2742661689469740898

/-! ## A031945.P2302050475297870448

`A065475(eq[4, A043531(n+1)])`
-/

namespace A031945.P2302050475297870448
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043531 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065475 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A031945.P2302050475297870448

/-! ## A031945.P11374098368364279537

`A153152(eq[4, A043531(n+1)])`
-/

namespace A031945.P11374098368364279537
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043531 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153152 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A031945.P11374098368364279537

/-! ## A031945.P10913452937791042503

`eq[4, A043531(A000007(n)+n)]`
-/

namespace A031945.P10913452937791042503
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043531 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031945.P10913452937791042503

/-! ## A031945.P14134862439398496176

`eq[2, A043556(A319720(n))-2]`
-/

namespace A031945.P14134862439398496176
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043556 (A319720 n).toNat - 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031945.P14134862439398496176

/-! ## A031945.P17014283904901037284

`eq[2, A043531(A233583(n+1))-2]`
-/

namespace A031945.P17014283904901037284
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043531 (A233583 (n + 1)).toNat - 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031945.P17014283904901037284

/-!
# A031948: Numbers with exactly two distinct base-3 digits.

The programs for A031948, the canonical program `A031948.P11177612134455942008` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031948 has offset 1).

The definition of A031948 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1274 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A031948.P1681495412583731268

`eq[2, A043530(n+1)]+1`
-/

namespace A031948.P1681495412583731268
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043530 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A031948.P1681495412583731268

namespace A031948

/-- `eq[2, A043530(n+1)]+1` -/
def P1681495412583731268.Spec : Prop :=
  ∀ n, (P1681495412583731268.a n : ℤ) = A031948 (n + 1)

end A031948

/-! ## A031948.P10486399333082704300

`A344180(eq[2, A043530(A344180(n))])`
-/

namespace A031948.P10486399333082704300
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043530 (A344180 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344180 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A031948.P10486399333082704300

namespace A031948

/-- `A344180(eq[2, A043530(A344180(n))])` -/
def P10486399333082704300.Spec : Prop :=
  ∀ n, P10486399333082704300.a n = A031948 (n + 1)

end A031948

/-! ## A031948.P14118264387429911551

`eq[3, or(A037897(n), A105220(n))]`
-/

namespace A031948.P14118264387429911551
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A037897 n) (A105220 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031948.P14118264387429911551

namespace A031948

/-- `eq[3, or(A037897(n), A105220(n))]` -/
def P14118264387429911551.Spec : Prop :=
  ∀ n, (P14118264387429911551.a n : ℤ) = A031948 (n + 1)

end A031948

/-! ## A031948.P12465315401255699805

`eq[2, A043530(A028310(n))]`
-/

namespace A031948.P12465315401255699805
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043530 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031948.P12465315401255699805

namespace A031948

/-- `eq[2, A043530(A028310(n))]` -/
def P12465315401255699805.Spec : Prop :=
  ∀ n, (P12465315401255699805.a n : ℤ) = A031948 (n + 1)

end A031948

/-! ## A031948.P10683899043621019586

`eq[2, A043555(A319651(n))]`
-/

namespace A031948.P10683899043621019586
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043555 (A319651 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031948.P10683899043621019586

namespace A031948

/-- `eq[2, A043555(A319651(n))]` -/
def P10683899043621019586.Spec : Prop :=
  ∀ n, (P10683899043621019586.a n : ℤ) = A031948 (n + 1)

end A031948

/-! ## A031948.P11177612134455942008

`eq[A290825(n)+A088917(n), A189820(n+1)]`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A031948

/-- `eq[A290825(n)+A088917(n), A189820(n+1)]` -/
def P11177612134455942008.Spec : Prop :=
  ∀ n, (P11177612134455942008.a n : ℤ) = A031948 (n + 1)

theorem P11177612134455942008.correct : P11177612134455942008.Spec := by
  intro n
  simp only [A031948, Nat.add_sub_cancel]

end A031948

/-! ## A031948.P12162402117090387294

`eq[2, A043531(A023717(n+1))]+1`
-/

namespace A031948.P12162402117090387294
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043531 (A023717 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A031948.P12162402117090387294

namespace A031948

/-- `eq[2, A043531(A023717(n+1))]+1` -/
def P12162402117090387294.Spec : Prop :=
  ∀ n, (P12162402117090387294.a n : ℤ) = A031948 (n + 1)

end A031948

/-! ## A031948.P3546710481621956529

`eq[2, A043530(A233583(n+1))]`
-/

namespace A031948.P3546710481621956529
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043530 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031948.P3546710481621956529

namespace A031948

/-- `eq[2, A043530(A233583(n+1))]` -/
def P3546710481621956529.Spec : Prop :=
  ∀ n, (P3546710481621956529.a n : ℤ) = A031948 (n + 1)

end A031948

/-!
# A031949: Numbers with exactly two distinct base-4 digits.

The programs for A031949, there is no canonical definition to state claims against.
-/

/-! ## A031949.P4867574501825857699

`eq[2, A043531(1+n)]+1`
-/

namespace A031949.P4867574501825857699
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043531 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A031949.P4867574501825857699

/-! ## A031949.P15664615574419186108

`eq[2, A043531(A028310(n))]`
-/

namespace A031949.P15664615574419186108
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043531 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031949.P15664615574419186108

/-! ## A031949.P12896001317108784006

`A020725(eq[2, A043531(1+n)])`
-/

namespace A031949.P12896001317108784006
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043531 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A031949.P12896001317108784006

/-! ## A031949.P17322489602867700468

`A065475(eq[2, A043531(1+n)])`
-/

namespace A031949.P17322489602867700468
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043531 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065475 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A031949.P17322489602867700468

/-! ## A031949.P7544761867550596921

`eq[2, A043531(A000007(n)+n)]`
-/

namespace A031949.P7544761867550596921
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043531 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031949.P7544761867550596921

/-! ## A031949.P5394422292564508224

`eq[2, A043531(A065033(2*n))]`
-/

namespace A031949.P5394422292564508224
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043531 (A065033 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031949.P5394422292564508224

/-! ## A031949.P15465177827249515206

`eq[2, A043556(A319720(n))]`
-/

namespace A031949.P15465177827249515206
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043556 (A319720 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031949.P15465177827249515206

/-! ## A031949.P4176132465336646216

`eq[2, A043531(A233583(n+1))]`
-/

namespace A031949.P4176132465336646216
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043531 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031949.P4176132465336646216

/-!
# A031950: Numbers with exactly two distinct base-5 digits.

The programs for A031950, the canonical program `A031950.P1843763499609612376` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031950 has offset 1).

The definition of A031950 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 680 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A031950.P1843763499609612376

`eq[2, A043532(n+1)]+1`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A031950

/-- `eq[2, A043532(n+1)]+1` -/
def P1843763499609612376.Spec : Prop :=
  ∀ n, (P1843763499609612376.a n : ℤ) = A031950 (n + 1)

theorem P1843763499609612376.correct : P1843763499609612376.Spec := by
  intro n
  simp only [A031950, Nat.add_sub_cancel]

end A031950

/-! ## A031950.P18417109419310899052

`eq[2, A043532(ceil(abs(γ-n)))]`
-/

namespace A031950.P18417109419310899052
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043532 ⌈|Real.eulerMascheroniConstant - (n : ℝ)|⌉.toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031950.P18417109419310899052

namespace A031950

/-- `eq[2, A043532(ceil(abs(γ-n)))]` -/
def P18417109419310899052.Spec : Prop :=
  ∀ n, (P18417109419310899052.a n : ℤ) = A031950 (n + 1)

end A031950

/-! ## A031950.P13645147773464327587

`eq[4, A043532(A028310(n))²]`
-/

namespace A031950.P13645147773464327587
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043532 (A028310 n).toNat ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031950.P13645147773464327587

namespace A031950

/-- `eq[4, A043532(A028310(n))²]` -/
def P13645147773464327587.Spec : Prop :=
  ∀ n, (P13645147773464327587.a n : ℤ) = A031950 (n + 1)

end A031950

/-! ## A031950.P10783953678008791360

`A326178(eq[2, A043532(n+1)])`
-/

namespace A031950.P10783953678008791360
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043532 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326178 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A031950.P10783953678008791360

namespace A031950

/-- `A326178(eq[2, A043532(n+1)])` -/
def P10783953678008791360.Spec : Prop :=
  ∀ n, P10783953678008791360.a n = A031950 (n + 1)

end A031950

/-! ## A031950.P16040670557662895690

`eq[1, 2/A043532(A065033(2*n))]`
-/

namespace A031950.P16040670557662895690
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 / (A043532 (A065033 (2 * n)).toNat : ℚ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℚ) = f2 j) n

end

end A031950.P16040670557662895690

namespace A031950

/-- `eq[1, 2/A043532(A065033(2*n))]` -/
def P16040670557662895690.Spec : Prop :=
  ∀ n, (P16040670557662895690.a n : ℤ) = A031950 (n + 1)

end A031950

/-! ## A031950.P4903039840236473720

`eq[2, A297773(A193739(∑[n]))]`
-/

namespace A031950.P4903039840236473720
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297773 (A193739 (∑ j ∈ Finset.range (n + 1), f3 j)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031950.P4903039840236473720

namespace A031950

/-- `eq[2, A297773(A193739(∑[n]))]` -/
def P4903039840236473720.Spec : Prop :=
  ∀ n, (P4903039840236473720.a n : ℤ) = A031950 (n + 1)

end A031950

/-! ## A031950.P6428534252348287201

`eq[2, A297773(A007318(∑[n]+1))]`
-/

namespace A031950.P6428534252348287201
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297773 (A007318 (∑ j ∈ Finset.range (n + 1), f3 j + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031950.P6428534252348287201

namespace A031950

/-- `eq[2, A297773(A007318(∑[n]+1))]` -/
def P6428534252348287201.Spec : Prop :=
  ∀ n, (P6428534252348287201.a n : ℤ) = A031950 (n + 1)

end A031950

/-! ## A031950.P9449307303354012686

`eq[2, A076489(A061830(n))]`
-/

namespace A031950.P9449307303354012686
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076489 (A061830 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031950.P9449307303354012686

namespace A031950

/-- `eq[2, A076489(A061830(n))]` -/
def P9449307303354012686.Spec : Prop :=
  ∀ n, (P9449307303354012686.a n : ℤ) = A031950 (n + 1)

end A031950

/-! ## A031950.P3265924055638538514

`eq[2, A297773(A137735(n²))]`
-/

namespace A031950.P3265924055638538514
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297773 (A137735 (n ^ 2)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031950.P3265924055638538514

namespace A031950

/-- `eq[2, A297773(A137735(n²))]` -/
def P3265924055638538514.Spec : Prop :=
  ∀ n, (P3265924055638538514.a n : ℤ) = A031950 (n + 1)

end A031950

/-!
# A031951: Numbers with exactly two distinct base-6 digits.

The programs for A031951, the canonical program `A031951.P8201358240053624095` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031951 has offset 1).

The definition of A031951 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 729 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A031951.P8201358240053624095

`1+eq[2, A043533(n+1)]`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A031951

/-- `1+eq[2, A043533(n+1)]` -/
def P8201358240053624095.Spec : Prop :=
  ∀ n, (P8201358240053624095.a n : ℤ) = A031951 (n + 1)

theorem P8201358240053624095.correct : P8201358240053624095.Spec := by
  intro n
  simp only [A031951, Nat.add_sub_cancel]

end A031951

/-! ## A031951.P18067736841870457233

`eq[2, A043533(A028310(n))]`
-/

namespace A031951.P18067736841870457233
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043533 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031951.P18067736841870457233

namespace A031951

/-- `eq[2, A043533(A028310(n))]` -/
def P18067736841870457233.Spec : Prop :=
  ∀ n, (P18067736841870457233.a n : ℤ) = A031951 (n + 1)

end A031951

/-! ## A031951.P4039213234286097109

`A020725(eq[2, A043533(1+n)])`
-/

namespace A031951.P4039213234286097109
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043533 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A031951.P4039213234286097109

namespace A031951

/-- `A020725(eq[2, A043533(1+n)])` -/
def P4039213234286097109.Spec : Prop :=
  ∀ n, P4039213234286097109.a n = A031951 (n + 1)

end A031951

/-! ## A031951.P15027549150595102641

`A065475(eq[2, A043533(n+1)])`
-/

namespace A031951.P15027549150595102641
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043533 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065475 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A031951.P15027549150595102641

namespace A031951

/-- `A065475(eq[2, A043533(n+1)])` -/
def P15027549150595102641.Spec : Prop :=
  ∀ n, P15027549150595102641.a n = A031951 (n + 1)

end A031951

/-! ## A031951.P5855404045341669599

`A326178(eq[2, A043533(n+1)])`
-/

namespace A031951.P5855404045341669599
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043533 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326178 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A031951.P5855404045341669599

namespace A031951

/-- `A326178(eq[2, A043533(n+1)])` -/
def P5855404045341669599.Spec : Prop :=
  ∀ n, P5855404045341669599.a n = A031951 (n + 1)

end A031951

/-! ## A031951.P10766709023790168819

`eq[2, A043558(A319723(n))]`
-/

namespace A031951.P10766709023790168819
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043558 (A319723 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031951.P10766709023790168819

namespace A031951

/-- `eq[2, A043558(A319723(n))]` -/
def P10766709023790168819.Spec : Prop :=
  ∀ n, (P10766709023790168819.a n : ℤ) = A031951 (n + 1)

end A031951

/-! ## A031951.P13116059791898165701

`eq[2, A043533(A233583(n+1))]`
-/

namespace A031951.P13116059791898165701
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043533 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031951.P13116059791898165701

namespace A031951

/-- `eq[2, A043533(A233583(n+1))]` -/
def P13116059791898165701.Spec : Prop :=
  ∀ n, (P13116059791898165701.a n : ℤ) = A031951 (n + 1)

end A031951

/-!
# A031952: Numbers with exactly two distinct base-7 digits.

The programs for A031952, the canonical program `A031952.P1851004685123230565` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031952 has offset 1).

The definition of A031952 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 674 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A031952.P1851004685123230565

`eq[2, A043534(1+n)]+1`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A031952

/-- `eq[2, A043534(1+n)]+1` -/
def P1851004685123230565.Spec : Prop :=
  ∀ n, (P1851004685123230565.a n : ℤ) = A031952 (n + 1)

theorem P1851004685123230565.correct : P1851004685123230565.Spec := by
  intro n
  simp only [A031952, Nat.add_sub_cancel]

end A031952

/-! ## A031952.P16224998921322543948

`eq[2, A043534(A028310(n))]`
-/

namespace A031952.P16224998921322543948
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043534 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031952.P16224998921322543948

namespace A031952

/-- `eq[2, A043534(A028310(n))]` -/
def P16224998921322543948.Spec : Prop :=
  ∀ n, (P16224998921322543948.a n : ℤ) = A031952 (n + 1)

end A031952

/-! ## A031952.P13872779509675286536

`A020725(eq[2, A043534(1+n)])`
-/

namespace A031952.P13872779509675286536
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043534 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A031952.P13872779509675286536

namespace A031952

/-- `A020725(eq[2, A043534(1+n)])` -/
def P13872779509675286536.Spec : Prop :=
  ∀ n, P13872779509675286536.a n = A031952 (n + 1)

end A031952

/-! ## A031952.P6663076556671387787

`A114637(eq[2, A043534(1+n)])`
-/

namespace A031952.P6663076556671387787
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043534 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114637 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A031952.P6663076556671387787

namespace A031952

/-- `A114637(eq[2, A043534(1+n)])` -/
def P6663076556671387787.Spec : Prop :=
  ∀ n, P6663076556671387787.a n = A031952 (n + 1)

end A031952

/-! ## A031952.P10160345610765635570

`A326178(eq[2, A043534(n+1)])`
-/

namespace A031952.P10160345610765635570
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043534 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326178 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A031952.P10160345610765635570

namespace A031952

/-- `A326178(eq[2, A043534(n+1)])` -/
def P10160345610765635570.Spec : Prop :=
  ∀ n, P10160345610765635570.a n = A031952 (n + 1)

end A031952

/-! ## A031952.P386989542169891404

`eq[2, A043534(A000007(n)+n)]`
-/

namespace A031952.P386989542169891404
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043534 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031952.P386989542169891404

namespace A031952

/-- `eq[2, A043534(A000007(n)+n)]` -/
def P386989542169891404.Spec : Prop :=
  ∀ n, (P386989542169891404.a n : ℤ) = A031952 (n + 1)

end A031952

/-! ## A031952.P16088852267694911294

`eq[2, A043534(A000038(n)+n)]`
-/

namespace A031952.P16088852267694911294
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043534 (A000038 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031952.P16088852267694911294

namespace A031952

/-- `eq[2, A043534(A000038(n)+n)]` -/
def P16088852267694911294.Spec : Prop :=
  ∀ n, (P16088852267694911294.a n : ℤ) = A031952 (n + 1)

end A031952

/-! ## A031952.P550455261189524172

`eq[2, A043534(A233583(n+1))]`
-/

namespace A031952.P550455261189524172
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043534 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031952.P550455261189524172

namespace A031952

/-- `eq[2, A043534(A233583(n+1))]` -/
def P550455261189524172.Spec : Prop :=
  ∀ n, (P550455261189524172.a n : ℤ) = A031952 (n + 1)

end A031952

/-! ## A031952.P5668804867000815600

`eq[2, A297775(A003056(A133263(n)))]`
-/

namespace A031952.P5668804867000815600
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297775 (A003056 (A133263 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031952.P5668804867000815600

namespace A031952

/-- `eq[2, A297775(A003056(A133263(n)))]` -/
def P5668804867000815600.Spec : Prop :=
  ∀ n, (P5668804867000815600.a n : ℤ) = A031952 (n + 1)

end A031952

/-! ## A031952.P16891516885765321843

`eq[2, A297775(A134478(A128918(n)))]`
-/

namespace A031952.P16891516885765321843
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297775 (A134478 (A128918 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031952.P16891516885765321843

namespace A031952

/-- `eq[2, A297775(A134478(A128918(n)))]` -/
def P16891516885765321843.Spec : Prop :=
  ∀ n, (P16891516885765321843.a n : ℤ) = A031952 (n + 1)

end A031952

/-!
# A031953: Numbers with exactly two distinct base-8 digits.

The programs for A031953, the canonical program `A031953.P4139252232435056511` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031953 has offset 1).

The definition of A031953 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 717 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A031953.P4139252232435056511

`eq[2, A043535(1+n)]+1`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A031953

/-- `eq[2, A043535(1+n)]+1` -/
def P4139252232435056511.Spec : Prop :=
  ∀ n, (P4139252232435056511.a n : ℤ) = A031953 (n + 1)

theorem P4139252232435056511.correct : P4139252232435056511.Spec := by
  intro n
  simp only [A031953, Nat.add_sub_cancel]

end A031953

/-! ## A031953.P2077741432126235463

`eq[2, A043535(A028310(n))]`
-/

namespace A031953.P2077741432126235463
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043535 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031953.P2077741432126235463

namespace A031953

/-- `eq[2, A043535(A028310(n))]` -/
def P2077741432126235463.Spec : Prop :=
  ∀ n, (P2077741432126235463.a n : ℤ) = A031953 (n + 1)

end A031953

/-! ## A031953.P4360528493347707413

`A065475(eq[2, A043535(1+n)])`
-/

namespace A031953.P4360528493347707413
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043535 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065475 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A031953.P4360528493347707413

namespace A031953

/-- `A065475(eq[2, A043535(1+n)])` -/
def P4360528493347707413.Spec : Prop :=
  ∀ n, P4360528493347707413.a n = A031953 (n + 1)

end A031953

/-! ## A031953.P3881671940061331319

`eq[2, A043535(A000007(n)+n)]`
-/

namespace A031953.P3881671940061331319
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043535 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031953.P3881671940061331319

namespace A031953

/-- `eq[2, A043535(A000007(n)+n)]` -/
def P3881671940061331319.Spec : Prop :=
  ∀ n, (P3881671940061331319.a n : ℤ) = A031953 (n + 1)

end A031953

/-! ## A031953.P15654028533370448538

`eq[2, A043535(xor(n, A000007(n)))]`
-/

namespace A031953.P15654028533370448538
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043535 (Int.xor (n : ℤ) (A000007 n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031953.P15654028533370448538

namespace A031953

/-- `eq[2, A043535(xor(n, A000007(n)))]` -/
def P15654028533370448538.Spec : Prop :=
  ∀ n, (P15654028533370448538.a n : ℤ) = A031953 (n + 1)

end A031953

/-! ## A031953.P16818435545127260872

`eq[2, A043535(A123108(2*n))]`
-/

namespace A031953.P16818435545127260872
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043535 (A123108 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031953.P16818435545127260872

namespace A031953

/-- `eq[2, A043535(A123108(2*n))]` -/
def P16818435545127260872.Spec : Prop :=
  ∀ n, (P16818435545127260872.a n : ℤ) = A031953 (n + 1)

end A031953

/-! ## A031953.P16686348512556527976

`lt[1, A118759(A165090(n))]`
-/

namespace A031953.P16686348512556527976
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118759 (A165090 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A031953.P16686348512556527976

namespace A031953

/-- `lt[1, A118759(A165090(n))]` -/
def P16686348512556527976.Spec : Prop :=
  ∀ n, (P16686348512556527976.a n : ℤ) = A031953 (n + 1)

end A031953

/-! ## A031953.P7311692868395922491

`A293754(eq[2, A043535(n+1)])`
-/

namespace A031953.P7311692868395922491
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043535 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293754 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A031953.P7311692868395922491

namespace A031953

/-- `A293754(eq[2, A043535(n+1)])` -/
def P7311692868395922491.Spec : Prop :=
  ∀ n, P7311692868395922491.a n = A031953 (n + 1)

end A031953

/-!
# A031954: Numbers with exactly two distinct base-9 digits.

The programs for A031954, the canonical program `A031954.P1401159112663815538` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031954 has offset 1).

The definition of A031954 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1464 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A031954.P1401159112663815538

`eq[2, A043536(1+n)]+1`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A031954

/-- `eq[2, A043536(1+n)]+1` -/
def P1401159112663815538.Spec : Prop :=
  ∀ n, (P1401159112663815538.a n : ℤ) = A031954 (n + 1)

theorem P1401159112663815538.correct : P1401159112663815538.Spec := by
  intro n
  simp only [A031954, Nat.add_sub_cancel]

end A031954

/-! ## A031954.P1855162321576937879

`eq[2, A043536(A028310(n))]`
-/

namespace A031954.P1855162321576937879
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043536 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031954.P1855162321576937879

namespace A031954

/-- `eq[2, A043536(A028310(n))]` -/
def P1855162321576937879.Spec : Prop :=
  ∀ n, (P1855162321576937879.a n : ℤ) = A031954 (n + 1)

end A031954

/-! ## A031954.P12673368347278018165

`A020725(eq[2, A043536(1+n)])`
-/

namespace A031954.P12673368347278018165
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043536 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A031954.P12673368347278018165

namespace A031954

/-- `A020725(eq[2, A043536(1+n)])` -/
def P12673368347278018165.Spec : Prop :=
  ∀ n, P12673368347278018165.a n = A031954 (n + 1)

end A031954

/-! ## A031954.P13388384735324827421

`A065475(eq[2, A043536(n+1)])`
-/

namespace A031954.P13388384735324827421
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043536 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065475 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A031954.P13388384735324827421

namespace A031954

/-- `A065475(eq[2, A043536(n+1)])` -/
def P13388384735324827421.Spec : Prop :=
  ∀ n, P13388384735324827421.a n = A031954 (n + 1)

end A031954

/-! ## A031954.P6456376270033988216

`eq[2, A043536(A000007(n)+n)]`
-/

namespace A031954.P6456376270033988216
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043536 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031954.P6456376270033988216

namespace A031954

/-- `eq[2, A043536(A000007(n)+n)]` -/
def P6456376270033988216.Spec : Prop :=
  ∀ n, (P6456376270033988216.a n : ℤ) = A031954 (n + 1)

end A031954

/-! ## A031954.P4846431188744224661

`eq[2, A043536(A123108(2*n))]`
-/

namespace A031954.P4846431188744224661
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043536 (A123108 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031954.P4846431188744224661

namespace A031954

/-- `eq[2, A043536(A123108(2*n))]` -/
def P4846431188744224661.Spec : Prop :=
  ∀ n, (P4846431188744224661.a n : ℤ) = A031954 (n + 1)

end A031954

/-! ## A031954.P16172598694981108645

`eq[2, A043536(A233583(1+n))]`
-/

namespace A031954.P16172598694981108645
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043536 (A233583 (1 + n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031954.P16172598694981108645

namespace A031954

/-- `eq[2, A043536(A233583(1+n))]` -/
def P16172598694981108645.Spec : Prop :=
  ∀ n, (P16172598694981108645.a n : ℤ) = A031954 (n + 1)

end A031954

/-! ## A031954.P144953417606301074

`lt[1, A118759(A165110(n))]`
-/

namespace A031954.P144953417606301074
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118759 (A165110 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A031954.P144953417606301074

namespace A031954

/-- `lt[1, A118759(A165110(n))]` -/
def P144953417606301074.Spec : Prop :=
  ∀ n, (P144953417606301074.a n : ℤ) = A031954 (n + 1)

end A031954

/-! ## A031954.P12055083339207029607

`A088476(n+1)-A267142(n)`
-/

namespace A031954.P12055083339207029607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088476 (n + 1) - A267142 n

end

end A031954.P12055083339207029607

namespace A031954

/-- `A088476(n+1)-A267142(n)` -/
def P12055083339207029607.Spec : Prop :=
  ∀ n, P12055083339207029607.a n = A031954 (n + 1)

end A031954

/-!
# A031955: Numbers with exactly two distinct base-10 digits.

The programs for A031955, the canonical program `A031955.P649813737965974734` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031955 has offset 1).

The definition of A031955 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 892 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A031955.P649813737965974734

`eq[2, A043537(1+n)]+1`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A031955

/-- `eq[2, A043537(1+n)]+1` -/
def P649813737965974734.Spec : Prop :=
  ∀ n, (P649813737965974734.a n : ℤ) = A031955 (n + 1)

theorem P649813737965974734.correct : P649813737965974734.Spec := by
  intro n
  simp only [A031955, Nat.add_sub_cancel]

end A031955

/-! ## A031955.P12493658126578274691

`eq[2, A043562(A004186(n))]`
-/

namespace A031955.P12493658126578274691
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043562 (A004186 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031955.P12493658126578274691

namespace A031955

/-- `eq[2, A043562(A004186(n))]` -/
def P12493658126578274691.Spec : Prop :=
  ∀ n, (P12493658126578274691.a n : ℤ) = A031955 (n + 1)

end A031955

/-! ## A031955.P13197652123055248592

`eq[2, A043537(A028310(n))]`
-/

namespace A031955.P13197652123055248592
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043537 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031955.P13197652123055248592

namespace A031955

/-- `eq[2, A043537(A028310(n))]` -/
def P13197652123055248592.Spec : Prop :=
  ∀ n, (P13197652123055248592.a n : ℤ) = A031955 (n + 1)

end A031955

/-! ## A031955.P11446968573588827080

`eq[2, A000120(A086066(n))]`
-/

namespace A031955.P11446968573588827080
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A086066 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031955.P11446968573588827080

namespace A031955

/-- `eq[2, A000120(A086066(n))]` -/
def P11446968573588827080.Spec : Prop :=
  ∀ n, (P11446968573588827080.a n : ℤ) = A031955 (n + 1)

end A031955

/-! ## A031955.P11764422321815232468

`eq[2, A043562(A057846(n))]`
-/

namespace A031955.P11764422321815232468
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043562 (A057846 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031955.P11764422321815232468

namespace A031955

/-- `eq[2, A043562(A057846(n))]` -/
def P11764422321815232468.Spec : Prop :=
  ∀ n, (P11764422321815232468.a n : ℤ) = A031955 (n + 1)

end A031955

/-! ## A031955.P8574943982013036552

`eq[2, A055642(A137564(n))]`
-/

namespace A031955.P8574943982013036552
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 (A137564 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031955.P8574943982013036552

namespace A031955

/-- `eq[2, A055642(A137564(n))]` -/
def P8574943982013036552.Spec : Prop :=
  ∀ n, (P8574943982013036552.a n : ℤ) = A031955 (n + 1)

end A031955

/-! ## A031955.P12571048056891084189

`eq[2, A055642(A227362(n))]`
-/

namespace A031955.P12571048056891084189
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 (A227362 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031955.P12571048056891084189

namespace A031955

/-- `eq[2, A055642(A227362(n))]` -/
def P12571048056891084189.Spec : Prop :=
  ∀ n, (P12571048056891084189.a n : ℤ) = A031955 (n + 1)

end A031955

/-! ## A031955.P12430747395318583566

`eq[A107846(n)+2, A055642(n)]`
-/

namespace A031955.P12430747395318583566
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107846 n + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A031955.P12430747395318583566

namespace A031955

/-- `eq[A107846(n)+2, A055642(n)]` -/
def P12430747395318583566.Spec : Prop :=
  ∀ n, (P12430747395318583566.a n : ℤ) = A031955 (n + 1)

end A031955

/-! ## A031955.P11305907886403779349

`eq[1, A001221(A196222(n))]`
-/

namespace A031955.P11305907886403779349
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A196222 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031955.P11305907886403779349

namespace A031955

/-- `eq[1, A001221(A196222(n))]` -/
def P11305907886403779349.Spec : Prop :=
  ∀ n, (P11305907886403779349.a n : ℤ) = A031955 (n + 1)

end A031955

/-! ## A031955.P16670024994861751168

`eq[2, col(A332550(n))]`
-/

namespace A031955.P16670024994861751168
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (A332550 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A031955.P16670024994861751168

namespace A031955

/-- `eq[2, col(A332550(n))]` -/
def P16670024994861751168.Spec : Prop :=
  ∀ n, (P16670024994861751168.a n : ℤ) = A031955 (n + 1)

end A031955

/-! ## A031955.P3418963886872090447

`eq[2, A078008(A047726(n+1))]+1`
-/

namespace A031955.P3418963886872090447
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078008 (A047726 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A031955.P3418963886872090447

namespace A031955

/-- `eq[2, A078008(A047726(n+1))]+1` -/
def P3418963886872090447.Spec : Prop :=
  ∀ n, (P3418963886872090447.a n : ℤ) = A031955 (n + 1)

end A031955

/-! ## A031955.P4827232723732861911

`eq[A332550(7*A332550(n)), A332550(n)]`
-/

namespace A031955.P4827232723732861911
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332550 (7 * A332550 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332550 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A031955.P4827232723732861911

namespace A031955

/-- `eq[A332550(7*A332550(n)), A332550(n)]` -/
def P4827232723732861911.Spec : Prop :=
  ∀ n, (P4827232723732861911.a n : ℤ) = A031955 (n + 1)

end A031955

/-!
# A031956: Numbers with exactly three distinct base-4 digits.

The programs for A031956, there is no canonical definition to state claims against.
-/

/-! ## A031956.P7397142293747764417

`eq[3, A043531(1+n)]+1`
-/

namespace A031956.P7397142293747764417
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043531 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A031956.P7397142293747764417

/-! ## A031956.P17485972062180568307

`eq[3, A043531(A028310(n))]`
-/

namespace A031956.P17485972062180568307
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043531 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031956.P17485972062180568307

/-! ## A031956.P13079854039741539868

`A020725(eq[3, A043531(1+n)])`
-/

namespace A031956.P13079854039741539868
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043531 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A031956.P13079854039741539868

/-! ## A031956.P12689844051610675735

`A065475(eq[3, A043531(n+1)])`
-/

namespace A031956.P12689844051610675735
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043531 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065475 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A031956.P12689844051610675735

/-! ## A031956.P16770268555358451669

`A153152(eq[3, A043531(n+1)])`
-/

namespace A031956.P16770268555358451669
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043531 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153152 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A031956.P16770268555358451669

/-! ## A031956.P15869531549143845433

`eq[3, A043531(A000007(n)+n)]`
-/

namespace A031956.P15869531549143845433
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043531 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031956.P15869531549143845433

/-! ## A031956.P17951362729304695012

`eq[3, A043556(A319720(n))]`
-/

namespace A031956.P17951362729304695012
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043556 (A319720 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031956.P17951362729304695012

/-! ## A031956.P13429023180702088394

`eq[3, A043531(A233583(n+1))]`
-/

namespace A031956.P13429023180702088394
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043531 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031956.P13429023180702088394

/-! ## A031956.P13451301481302576827

`eq[3, A043531(A007318(A000124(n)))]`
-/

namespace A031956.P13451301481302576827
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043531 (A007318 (A000124 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031956.P13451301481302576827

/-!
# A031957: Numbers with exactly three distinct base-5 digits.

The programs for A031957, the canonical program `A031957.P14264076221791157160` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031957 has offset 1).

The definition of A031957 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3892 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A031957.P14264076221791157160

`eq[3, A043532(1+n)]+1`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A031957

/-- `eq[3, A043532(1+n)]+1` -/
def P14264076221791157160.Spec : Prop :=
  ∀ n, (P14264076221791157160.a n : ℤ) = A031957 (n + 1)

theorem P14264076221791157160.correct : P14264076221791157160.Spec := by
  intro n
  simp only [A031957, Nat.add_sub_cancel]

end A031957

/-! ## A031957.P12352164719383607465

`eq[3, A043532(ceil(abs(γ-n)))]`
-/

namespace A031957.P12352164719383607465
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043532 ⌈|Real.eulerMascheroniConstant - (n : ℝ)|⌉.toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031957.P12352164719383607465

namespace A031957

/-- `eq[3, A043532(ceil(abs(γ-n)))]` -/
def P12352164719383607465.Spec : Prop :=
  ∀ n, (P12352164719383607465.a n : ℤ) = A031957 (n + 1)

end A031957

/-! ## A031957.P7758518864781497046

`eq[9, A043532(A028310(n))²]`
-/

namespace A031957.P7758518864781497046
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043532 (A028310 n).toNat ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031957.P7758518864781497046

namespace A031957

/-- `eq[9, A043532(A028310(n))²]` -/
def P7758518864781497046.Spec : Prop :=
  ∀ n, (P7758518864781497046.a n : ℤ) = A031957 (n + 1)

end A031957

/-! ## A031957.P11466028749791587445

`A326178(eq[3, A043532(n+1)])`
-/

namespace A031957.P11466028749791587445
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043532 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326178 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A031957.P11466028749791587445

namespace A031957

/-- `A326178(eq[3, A043532(n+1)])` -/
def P11466028749791587445.Spec : Prop :=
  ∀ n, P11466028749791587445.a n = A031957 (n + 1)

end A031957

/-! ## A031957.P13633312748510633023

`eq[1, A043532(A065033(2*n))/3]`
-/

namespace A031957.P13633312748510633023
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A043532 (A065033 (2 * n)).toNat : ℚ) / 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℚ) = f2 j) n

end

end A031957.P13633312748510633023

namespace A031957

/-- `eq[1, A043532(A065033(2*n))/3]` -/
def P13633312748510633023.Spec : Prop :=
  ∀ n, (P13633312748510633023.a n : ℤ) = A031957 (n + 1)

end A031957

/-! ## A031957.P791792381408660527

`eq[3, A043536(A037468(n+1))]+1`
-/

namespace A031957.P791792381408660527
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043536 (A037468 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A031957.P791792381408660527

namespace A031957

/-- `eq[3, A043536(A037468(n+1))]+1` -/
def P791792381408660527.Spec : Prop :=
  ∀ n, (P791792381408660527.a n : ℤ) = A031957 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P791792381408660527.correct : P791792381408660527.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031957] [A031957.P791792381408660527.f1, A031957.P791792381408660527.f2, A031957.P791792381408660527.a, A031957.P14264076221791157160.f1, A031957.P14264076221791157160.f2, A031957.P14264076221791157160.a] [A037468, A037468.P8981474126117510266.a, A043532, A043532.P4674233066012776385.a, A043536, A043536.P7775098042189212776.a, A007095, A007095.P8694712654280777652.f1, A007095.P8694712654280777652.f2, A007095.P8694712654280777652.a, A037466, A037466.P5572666431852063936.f1, A037466.P5572666431852063936.f2, A037466.P5572666431852063936.a, A037475, A037475.P14542776515784587610.f1, A037475.P14542776515784587610.a, A043537, A043537.P5563663715344268017.f2, A043537.P5563663715344268017.f1, A043537.P5563663715344268017.a, A002264, A002264.P5647656940077635922.a, A102683, A102683.P15481255346739621049.f1, A102683.P15481255346739621049.a, A105186, A105186.P17403205872318283831.a, A190596, A190596.P5907297179524244657.a, A318442, A318442.P15306764883021255507.a, A037474, A037474.P6444879889403224104.f1, A037474.P6444879889403224104.f2, A037474.P6444879889403224104.a, A190597, A190597.P16179968402666617356.a, A318320, A318320.P3093360369618625706.a, A318326, A318326.P16485873540069210944.a]

end A031957

/-!
# A031958: Numbers with exactly three distinct base-6 digits.

The programs for A031958, the canonical program `A031958.P2467647764591261588` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031958 has offset 1).

The definition of A031958 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3833 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A031958.P2467647764591261588

`1+eq[3, A043533(n+1)]`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A031958

/-- `1+eq[3, A043533(n+1)]` -/
def P2467647764591261588.Spec : Prop :=
  ∀ n, (P2467647764591261588.a n : ℤ) = A031958 (n + 1)

theorem P2467647764591261588.correct : P2467647764591261588.Spec := by
  intro n
  simp only [A031958, Nat.add_sub_cancel]

end A031958

/-! ## A031958.P6845516346865494258

`eq[3, A043533(A028310(n))]`
-/

namespace A031958.P6845516346865494258
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043533 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031958.P6845516346865494258

namespace A031958

/-- `eq[3, A043533(A028310(n))]` -/
def P6845516346865494258.Spec : Prop :=
  ∀ n, (P6845516346865494258.a n : ℤ) = A031958 (n + 1)

end A031958

/-! ## A031958.P10782226005529150565

`A020725(eq[3, A043533(1+n)])`
-/

namespace A031958.P10782226005529150565
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043533 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A031958.P10782226005529150565

namespace A031958

/-- `A020725(eq[3, A043533(1+n)])` -/
def P10782226005529150565.Spec : Prop :=
  ∀ n, P10782226005529150565.a n = A031958 (n + 1)

end A031958

/-! ## A031958.P16281085912157024914

`A326178(eq[3, A043533(n+1)])`
-/

namespace A031958.P16281085912157024914
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043533 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326178 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A031958.P16281085912157024914

namespace A031958

/-- `A326178(eq[3, A043533(n+1)])` -/
def P16281085912157024914.Spec : Prop :=
  ∀ n, P16281085912157024914.a n = A031958 (n + 1)

end A031958

/-! ## A031958.P10723528604192269895

`eq[3, A043558(A319723(n))]`
-/

namespace A031958.P10723528604192269895
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043558 (A319723 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031958.P10723528604192269895

namespace A031958

/-- `eq[3, A043558(A319723(n))]` -/
def P10723528604192269895.Spec : Prop :=
  ∀ n, (P10723528604192269895.a n : ℤ) = A031958 (n + 1)

end A031958

/-! ## A031958.P11538669380466494584

`eq[3, A043533(A233583(n+1))]`
-/

namespace A031958.P11538669380466494584
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043533 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031958.P11538669380466494584

namespace A031958

/-- `eq[3, A043533(A233583(n+1))]` -/
def P11538669380466494584.Spec : Prop :=
  ∀ n, (P11538669380466494584.a n : ℤ) = A031958 (n + 1)

end A031958

/-! ## A031958.P3156535243655995649

`eq[7, A332550(A007092(n))]`
-/

namespace A031958.P3156535243655995649
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332550 (A007092 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031958.P3156535243655995649

namespace A031958

/-- `eq[7, A332550(A007092(n))]` -/
def P3156535243655995649.Spec : Prop :=
  ∀ n, (P3156535243655995649.a n : ℤ) = A031958 (n + 1)

end A031958

/-! ## A031958.P488422398978081689

`eq[7, A332550(A084984(n+1))]`
-/

namespace A031958.P488422398978081689
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332550 (A084984 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031958.P488422398978081689

namespace A031958

/-- `eq[7, A332550(A084984(n+1))]` -/
def P488422398978081689.Spec : Prop :=
  ∀ n, (P488422398978081689.a n : ℤ) = A031958 (n + 1)

end A031958

/-! ## A031958.P14686420289460408092

`eq[7, A332550(A137386(n+1))]`
-/

namespace A031958.P14686420289460408092
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332550 (A137386 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031958.P14686420289460408092

namespace A031958

/-- `eq[7, A332550(A137386(n+1))]` -/
def P14686420289460408092.Spec : Prop :=
  ∀ n, (P14686420289460408092.a n : ℤ) = A031958 (n + 1)

end A031958

/-! ## A031958.P9889830827975562655

`eq[7, A332550(A202267(n+1))]`
-/

namespace A031958.P9889830827975562655
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332550 (A202267 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031958.P9889830827975562655

namespace A031958

/-- `eq[7, A332550(A202267(n+1))]` -/
def P9889830827975562655.Spec : Prop :=
  ∀ n, (P9889830827975562655.a n : ℤ) = A031958 (n + 1)

end A031958

/-! ## A031958.P17952305732407666760

`∩[A023801(n+1), A043611(n+1)]`
-/

namespace A031958.P17952305732407666760
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023801 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043611 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031958.P17952305732407666760

namespace A031958

/-- `∩[A023801(n+1), A043611(n+1)]` -/
def P17952305732407666760.Spec : Prop :=
  ∀ n, (P17952305732407666760.a n : ℤ) = A031958 (n + 1)

end A031958

/-!
# A031959: Numbers with exactly three distinct base-7 digits.

The programs for A031959, the canonical program `A031959.P15186944383128707649` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031959 has offset 1).

The definition of A031959 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3617 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A031959.P15186944383128707649

`eq[3, A043534(1+n)]+1`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A031959

/-- `eq[3, A043534(1+n)]+1` -/
def P15186944383128707649.Spec : Prop :=
  ∀ n, (P15186944383128707649.a n : ℤ) = A031959 (n + 1)

theorem P15186944383128707649.correct : P15186944383128707649.Spec := by
  intro n
  simp only [A031959, Nat.add_sub_cancel]

end A031959

/-! ## A031959.P16624868046718691472

`eq[3, A043534(A028310(n))]`
-/

namespace A031959.P16624868046718691472
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043534 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031959.P16624868046718691472

namespace A031959

/-- `eq[3, A043534(A028310(n))]` -/
def P16624868046718691472.Spec : Prop :=
  ∀ n, (P16624868046718691472.a n : ℤ) = A031959 (n + 1)

end A031959

/-! ## A031959.P17187534561461064351

`A020725(eq[3, A043534(1+n)])`
-/

namespace A031959.P17187534561461064351
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043534 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A031959.P17187534561461064351

namespace A031959

/-- `A020725(eq[3, A043534(1+n)])` -/
def P17187534561461064351.Spec : Prop :=
  ∀ n, P17187534561461064351.a n = A031959 (n + 1)

end A031959

/-! ## A031959.P11310041328413760940

`A114637(eq[3, A043534(1+n)])`
-/

namespace A031959.P11310041328413760940
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043534 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114637 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A031959.P11310041328413760940

namespace A031959

/-- `A114637(eq[3, A043534(1+n)])` -/
def P11310041328413760940.Spec : Prop :=
  ∀ n, P11310041328413760940.a n = A031959 (n + 1)

end A031959

/-! ## A031959.P16900789468196036948

`eq[3, A043534(A000038(n)+n)]`
-/

namespace A031959.P16900789468196036948
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043534 (A000038 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031959.P16900789468196036948

namespace A031959

/-- `eq[3, A043534(A000038(n)+n)]` -/
def P16900789468196036948.Spec : Prop :=
  ∀ n, (P16900789468196036948.a n : ℤ) = A031959 (n + 1)

end A031959

/-! ## A031959.P4921990079314795641

`eq[3, A043534(A000007(n)+n)]`
-/

namespace A031959.P4921990079314795641
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043534 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031959.P4921990079314795641

namespace A031959

/-- `eq[3, A043534(A000007(n)+n)]` -/
def P4921990079314795641.Spec : Prop :=
  ∀ n, (P4921990079314795641.a n : ℤ) = A031959 (n + 1)

end A031959

/-! ## A031959.P12248743671852757665

`eq[3, A043534(A233583(n+1))]`
-/

namespace A031959.P12248743671852757665
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043534 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031959.P12248743671852757665

namespace A031959

/-- `eq[3, A043534(A233583(n+1))]` -/
def P12248743671852757665.Spec : Prop :=
  ∀ n, (P12248743671852757665.a n : ℤ) = A031959 (n + 1)

end A031959

/-! ## A031959.P17311167589481722654

`eq[7, A332550(A007093(n))]`
-/

namespace A031959.P17311167589481722654
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332550 (A007093 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031959.P17311167589481722654

namespace A031959

/-- `eq[7, A332550(A007093(n))]` -/
def P17311167589481722654.Spec : Prop :=
  ∀ n, (P17311167589481722654.a n : ℤ) = A031959 (n + 1)

end A031959

/-! ## A031959.P472314183895870366

`∩[A023802(n+1), A043618(n+1)]`
-/

namespace A031959.P472314183895870366
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023802 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043618 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031959.P472314183895870366

namespace A031959

/-- `∩[A023802(n+1), A043618(n+1)]` -/
def P472314183895870366.Spec : Prop :=
  ∀ n, (P472314183895870366.a n : ℤ) = A031959 (n + 1)

end A031959

/-!
# A031960: Numbers with exactly three distinct base-8 digits.

The programs for A031960, the canonical program `A031960.P9963446016542366370` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031960 has offset 1).

The definition of A031960 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3666 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A031960.P9963446016542366370

`eq[3, A043535(1+n)]+1`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A031960

/-- `eq[3, A043535(1+n)]+1` -/
def P9963446016542366370.Spec : Prop :=
  ∀ n, (P9963446016542366370.a n : ℤ) = A031960 (n + 1)

theorem P9963446016542366370.correct : P9963446016542366370.Spec := by
  intro n
  simp only [A031960, Nat.add_sub_cancel]

end A031960

/-! ## A031960.P3079039543659184116

`eq[3, A043535(n*a(C(2, n)))]` with `a(0)=1, a(1)=-6, a(2)=1, a(3)=1`
-/

namespace A031960.P3079039543659184116
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, -6, 1, 1] fun n f2 =>
  A043535 ((n : ℤ) * f2 (Nat.choose 2 n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031960.P3079039543659184116

namespace A031960

/-- `eq[3, A043535(n*a(C(2, n)))]` -/
def P3079039543659184116.Spec : Prop :=
  ∀ n, (P3079039543659184116.a n : ℤ) = A031960 (n + 1)

end A031960

/-! ## A031960.P17049818094588511636

`eq[3, A043535(A028310(n))]`
-/

namespace A031960.P17049818094588511636
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043535 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031960.P17049818094588511636

namespace A031960

/-- `eq[3, A043535(A028310(n))]` -/
def P17049818094588511636.Spec : Prop :=
  ∀ n, (P17049818094588511636.a n : ℤ) = A031960 (n + 1)

end A031960

/-! ## A031960.P5447340873829308848

`A065475(eq[3, A043535(1+n)])`
-/

namespace A031960.P5447340873829308848
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043535 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065475 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A031960.P5447340873829308848

namespace A031960

/-- `A065475(eq[3, A043535(1+n)])` -/
def P5447340873829308848.Spec : Prop :=
  ∀ n, P5447340873829308848.a n = A031960 (n + 1)

end A031960

/-! ## A031960.P17307336186813627274

`A153152(eq[3, A043535(n+1)])`
-/

namespace A031960.P17307336186813627274
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043535 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153152 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A031960.P17307336186813627274

namespace A031960

/-- `A153152(eq[3, A043535(n+1)])` -/
def P17307336186813627274.Spec : Prop :=
  ∀ n, P17307336186813627274.a n = A031960 (n + 1)

end A031960

/-! ## A031960.P3059767755062114042

`eq[3, A043535(A000007(n)+n)]`
-/

namespace A031960.P3059767755062114042
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043535 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031960.P3059767755062114042

namespace A031960

/-- `eq[3, A043535(A000007(n)+n)]` -/
def P3059767755062114042.Spec : Prop :=
  ∀ n, (P3059767755062114042.a n : ℤ) = A031960 (n + 1)

end A031960

/-! ## A031960.P9617317281581986850

`eq[3, A043535(xor(n, A000007(n)))]`
-/

namespace A031960.P9617317281581986850
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043535 (Int.xor (n : ℤ) (A000007 n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031960.P9617317281581986850

namespace A031960

/-- `eq[3, A043535(xor(n, A000007(n)))]` -/
def P9617317281581986850.Spec : Prop :=
  ∀ n, (P9617317281581986850.a n : ℤ) = A031960 (n + 1)

end A031960

/-! ## A031960.P73928058757189513

`eq[3, A043535(A123108(2*n))]`
-/

namespace A031960.P73928058757189513
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043535 (A123108 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031960.P73928058757189513

namespace A031960

/-- `eq[3, A043535(A123108(2*n))]` -/
def P73928058757189513.Spec : Prop :=
  ∀ n, (P73928058757189513.a n : ℤ) = A031960 (n + 1)

end A031960

/-! ## A031960.P15295715411846159432

`eq[7, A332550(A007094(n))]`
-/

namespace A031960.P15295715411846159432
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332550 (A007094 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031960.P15295715411846159432

namespace A031960

/-- `eq[7, A332550(A007094(n))]` -/
def P15295715411846159432.Spec : Prop :=
  ∀ n, (P15295715411846159432.a n : ℤ) = A031960 (n + 1)

end A031960

/-! ## A031960.P7903454411561045227

`∩[A023803(n+1), A043625(n+1)]`
-/

namespace A031960.P7903454411561045227
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023803 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043625 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031960.P7903454411561045227

namespace A031960

/-- `∩[A023803(n+1), A043625(n+1)]` -/
def P7903454411561045227.Spec : Prop :=
  ∀ n, (P7903454411561045227.a n : ℤ) = A031960 (n + 1)

end A031960

/-!
# A031961: Numbers with exactly three distinct base-9 digits.

The programs for A031961, the canonical program `A031961.P478181592898310876` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031961 has offset 1).

The definition of A031961 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A031961.P478181592898310876

`eq[3, A043536(1+n)]+1`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A031961

/-- `eq[3, A043536(1+n)]+1` -/
def P478181592898310876.Spec : Prop :=
  ∀ n, (P478181592898310876.a n : ℤ) = A031961 (n + 1)

theorem P478181592898310876.correct : P478181592898310876.Spec := by
  intro n
  simp only [A031961, Nat.add_sub_cancel]

end A031961

/-! ## A031961.P13659053954966410189

`eq[3, A043536(A028310(n))]`
-/

namespace A031961.P13659053954966410189
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043536 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031961.P13659053954966410189

namespace A031961

/-- `eq[3, A043536(A028310(n))]` -/
def P13659053954966410189.Spec : Prop :=
  ∀ n, (P13659053954966410189.a n : ℤ) = A031961 (n + 1)

end A031961

/-! ## A031961.P11776762803697527538

`A020725(eq[3, A043536(1+n)])`
-/

namespace A031961.P11776762803697527538
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043536 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A031961.P11776762803697527538

namespace A031961

/-- `A020725(eq[3, A043536(1+n)])` -/
def P11776762803697527538.Spec : Prop :=
  ∀ n, P11776762803697527538.a n = A031961 (n + 1)

end A031961

/-! ## A031961.P1580754963564732753

`eq[3, A043536(A000007(n)+n)]`
-/

namespace A031961.P1580754963564732753
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043536 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031961.P1580754963564732753

namespace A031961

/-- `eq[3, A043536(A000007(n)+n)]` -/
def P1580754963564732753.Spec : Prop :=
  ∀ n, (P1580754963564732753.a n : ℤ) = A031961 (n + 1)

end A031961

/-! ## A031961.P12870258834997020301

`eq[3, A043536(A233583(1+n))]`
-/

namespace A031961.P12870258834997020301
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043536 (A233583 (1 + n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031961.P12870258834997020301

namespace A031961

/-- `eq[3, A043536(A233583(1+n))]` -/
def P12870258834997020301.Spec : Prop :=
  ∀ n, (P12870258834997020301.a n : ℤ) = A031961 (n + 1)

end A031961

/-! ## A031961.P1935248252281687824

`eq[7, A332550(A007095(n))]`
-/

namespace A031961.P1935248252281687824
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332550 (A007095 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031961.P1935248252281687824

namespace A031961

/-- `eq[7, A332550(A007095(n))]` -/
def P1935248252281687824.Spec : Prop :=
  ∀ n, (P1935248252281687824.a n : ℤ) = A031961 (n + 1)

end A031961

/-! ## A031961.P6797870832916940159

`∩[A023804(n+1), A043632(n+1)]`
-/

namespace A031961.P6797870832916940159
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023804 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043632 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031961.P6797870832916940159

namespace A031961

/-- `∩[A023804(n+1), A043632(n+1)]` -/
def P6797870832916940159.Spec : Prop :=
  ∀ n, (P6797870832916940159.a n : ℤ) = A031961 (n + 1)

end A031961

/-!
# A031962: Numbers with exactly three distinct base-10 digits.

The programs for A031962, the canonical program `A031962.P1186995706252646812` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031962 has offset 1).

The definition of A031962 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4536 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A031962.P1186995706252646812

`eq[3, A043537(1+n)]+1`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A031962

/-- `eq[3, A043537(1+n)]+1` -/
def P1186995706252646812.Spec : Prop :=
  ∀ n, (P1186995706252646812.a n : ℤ) = A031962 (n + 1)

theorem P1186995706252646812.correct : P1186995706252646812.Spec := by
  intro n
  simp only [A031962, Nat.add_sub_cancel]

end A031962

/-! ## A031962.P4726849013322781557

`lt[A071858(A086066(n)), 1]`
-/

namespace A031962.P4726849013322781557
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071858 (A086066 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A031962.P4726849013322781557

namespace A031962

/-- `lt[A071858(A086066(n)), 1]` -/
def P4726849013322781557.Spec : Prop :=
  ∀ n, (P4726849013322781557.a n : ℤ) = A031962 (n + 1)

end A031962

/-! ## A031962.P12215978905482017422

`eq[3, A043537(A028310(n))]`
-/

namespace A031962.P12215978905482017422
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043537 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031962.P12215978905482017422

namespace A031962

/-- `eq[3, A043537(A028310(n))]` -/
def P12215978905482017422.Spec : Prop :=
  ∀ n, (P12215978905482017422.a n : ℤ) = A031962 (n + 1)

end A031962

/-! ## A031962.P14989667721724022925

`eq[1, A055642(A227362(n))-2]`
-/

namespace A031962.P14989667721724022925
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 (A227362 n).toNat - 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031962.P14989667721724022925

namespace A031962

/-- `eq[1, A055642(A227362(n))-2]` -/
def P14989667721724022925.Spec : Prop :=
  ∀ n, (P14989667721724022925.a n : ℤ) = A031962 (n + 1)

end A031962

/-! ## A031962.P15968520207750185110

`eq[1, A002265(2*val(A139337(n)², 3))]`
-/

namespace A031962.P15968520207750185110
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 (2 * SequenceMachineLib.valuation (A139337 n ^ 2).toNat 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031962.P15968520207750185110

namespace A031962

/-- `eq[1, A002265(2*val(A139337(n)², 3))]` -/
def P15968520207750185110.Spec : Prop :=
  ∀ n, (P15968520207750185110.a n : ℤ) = A031962 (n + 1)

end A031962

/-! ## A031962.P1249094717486596388

`lt[A031467(A031472(n+1)), A047842(n)]`
-/

namespace A031962.P1249094717486596388
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031467 (A031472 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047842 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A031962.P1249094717486596388

namespace A031962

/-- `lt[A031467(A031472(n+1)), A047842(n)]` -/
def P1249094717486596388.Spec : Prop :=
  ∀ n, (P1249094717486596388.a n : ℤ) = A031962 (n + 1)

end A031962

/-! ## A031962.P12118863836838103808

`lt[A031481(A157037(n+1)), A047842(n)]`
-/

namespace A031962.P12118863836838103808
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031481 (A157037 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047842 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A031962.P12118863836838103808

namespace A031962

/-- `lt[A031481(A157037(n+1)), A047842(n)]` -/
def P12118863836838103808.Spec : Prop :=
  ∀ n, (P12118863836838103808.a n : ℤ) = A031962 (n + 1)

end A031962

/-! ## A031962.P5890362017148184218

`lt[A031472(A157037(n+3)), A047842(n)]`
-/

namespace A031962.P5890362017148184218
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031472 (A157037 (n + 3)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047842 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A031962.P5890362017148184218

namespace A031962

/-- `lt[A031472(A157037(n+3)), A047842(n)]` -/
def P5890362017148184218.Spec : Prop :=
  ∀ n, (P5890362017148184218.a n : ℤ) = A031962 (n + 1)

end A031962

/-! ## A031962.P1439243729140804081

`eq[7, A332550(n)]`
-/

namespace A031962.P1439243729140804081
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332550 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031962.P1439243729140804081

namespace A031962

/-- `eq[7, A332550(n)]` -/
def P1439243729140804081.Spec : Prop :=
  ∀ n, (P1439243729140804081.a n : ℤ) = A031962 (n + 1)

end A031962

/-! ## A031962.P9574294430315221278

`eq[3, A139337(n)%18]`
-/

namespace A031962.P9574294430315221278
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A139337 n) 18

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031962.P9574294430315221278

namespace A031962

/-- `eq[3, A139337(n)%18]` -/
def P9574294430315221278.Spec : Prop :=
  ∀ n, (P9574294430315221278.a n : ℤ) = A031962 (n + 1)

end A031962

/-! ## A031962.P504906109896095435

`eq[2, A025444(A139337(n))]`
-/

namespace A031962.P504906109896095435
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025444 (A139337 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031962.P504906109896095435

namespace A031962

/-- `eq[2, A025444(A139337(n))]` -/
def P504906109896095435.Spec : Prop :=
  ∀ n, (P504906109896095435.a n : ℤ) = A031962 (n + 1)

end A031962

/-! ## A031962.P561911917610757406

`filter[A043639(n+1), A178788(#)]`
-/

namespace A031962.P561911917610757406
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043639 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A178788 (f1 j).toNat = 1) n)

end

end A031962.P561911917610757406

namespace A031962

/-- `filter[A043639(n+1), A178788(#)]` -/
def P561911917610757406.Spec : Prop :=
  ∀ n, P561911917610757406.a n = A031962 (n + 1)

end A031962

/-! ## A031962.P12907987459929005834

`∩[A010784(n+1), A043639(n+1)]`
-/

namespace A031962.P12907987459929005834
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010784 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043639 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031962.P12907987459929005834

namespace A031962

/-- `∩[A010784(n+1), A043639(n+1)]` -/
def P12907987459929005834.Spec : Prop :=
  ∀ n, (P12907987459929005834.a n : ℤ) = A031962 (n + 1)

end A031962

/-! ## A031962.P4843814368037014698

`lt[A017281(A017281(n)), A137564(n)²]`
-/

namespace A031962.P4843814368037014698
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017281 (A017281 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137564 n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A031962.P4843814368037014698

namespace A031962

/-- `lt[A017281(A017281(n)), A137564(n)²]` -/
def P4843814368037014698.Spec : Prop :=
  ∀ n, (P4843814368037014698.a n : ℤ) = A031962 (n + 1)

end A031962

/-! ## A031962.P11240940666799154997

`lt[A332550(n), A054055(A332550(n)²)]`
-/

namespace A031962.P11240940666799154997
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332550 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054055 (A332550 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A031962.P11240940666799154997

namespace A031962

/-- `lt[A332550(n), A054055(A332550(n)²)]` -/
def P11240940666799154997.Spec : Prop :=
  ∀ n, (P11240940666799154997.a n : ℤ) = A031962 (n + 1)

end A031962

/-! ## A031962.P771380510388196407

`lt[A332567(A332550(n)), A332558(n+1)]`
-/

namespace A031962.P771380510388196407
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332567 (A332550 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332558 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A031962.P771380510388196407

namespace A031962

/-- `lt[A332567(A332550(n)), A332558(n+1)]` -/
def P771380510388196407.Spec : Prop :=
  ∀ n, (P771380510388196407.a n : ℤ) = A031962 (n + 1)

end A031962

/-! ## A031962.P3686900825617928266

`A303504(n+1)%A077408(n)`
-/

namespace A031962.P3686900825617928266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A303504 (n + 1)) (A077408 n)

end

end A031962.P3686900825617928266

namespace A031962

/-- `A303504(n+1)%A077408(n)` -/
def P3686900825617928266.Spec : Prop :=
  ∀ n, P3686900825617928266.a n = A031962 (n + 1)

end A031962

/-! ## A031962.P8027394338140700726

`A303504(n+1)%A006960(n)`
-/

namespace A031962.P8027394338140700726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A303504 (n + 1)) (A006960 n)

end

end A031962.P8027394338140700726

namespace A031962

/-- `A303504(n+1)%A006960(n)` -/
def P8027394338140700726.Spec : Prop :=
  ∀ n, P8027394338140700726.a n = A031962 (n + 1)

end A031962

/-! ## A031962.P3242327326758210596

`A303504(n+1)%A003539(n)`
-/

namespace A031962.P3242327326758210596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A303504 (n + 1)) (A003539 n)

end

end A031962.P3242327326758210596

namespace A031962

/-- `A303504(n+1)%A003539(n)` -/
def P3242327326758210596.Spec : Prop :=
  ∀ n, P3242327326758210596.a n = A031962 (n + 1)

end A031962

/-! ## A031962.P330597695954335738

`A303504(n+1)+A052036(A002113(n+1))`
-/

namespace A031962.P330597695954335738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303504 (n + 1) + A052036 (A002113 (n + 1)).toNat

end

end A031962.P330597695954335738

namespace A031962

/-- `A303504(n+1)+A052036(A002113(n+1))` -/
def P330597695954335738.Spec : Prop :=
  ∀ n, P330597695954335738.a n = A031962 (n + 1)

end A031962

/-!
# A031964: Numbers with exactly four distinct base-5 digits.

The programs for A031964, the canonical program `A031964.P2739650612997612692` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031964 has offset 1).

The definition of A031964 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4506 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A031964.P2739650612997612692

`eq[4, A043532(A028310(n))]`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A031964

/-- `eq[4, A043532(A028310(n))]` -/
def P2739650612997612692.Spec : Prop :=
  ∀ n, (P2739650612997612692.a n : ℤ) = A031964 (n + 1)

theorem P2739650612997612692.correct : P2739650612997612692.Spec := by
  intro n
  simp only [A031964, Nat.add_sub_cancel]

end A031964

/-! ## A031964.P5200203132284059437

`A326178(eq[2, A043532(n+1)-2])`
-/

namespace A031964.P5200203132284059437
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043532 (n + 1) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326178 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A031964.P5200203132284059437

namespace A031964

/-- `A326178(eq[2, A043532(n+1)-2])` -/
def P5200203132284059437.Spec : Prop :=
  ∀ n, P5200203132284059437.a n = A031964 (n + 1)

end A031964

/-! ## A031964.P8338866179486666822

`eq[4, A043532(A065033(2*n))]`
-/

namespace A031964.P8338866179486666822
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043532 (A065033 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031964.P8338866179486666822

namespace A031964

/-- `eq[4, A043532(A065033(2*n))]` -/
def P8338866179486666822.Spec : Prop :=
  ∀ n, (P8338866179486666822.a n : ℤ) = A031964 (n + 1)

end A031964

/-! ## A031964.P17412996481014024633

`eq[4, A043532(A233583(n+1))]`
-/

namespace A031964.P17412996481014024633
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043532 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031964.P17412996481014024633

namespace A031964

/-- `eq[4, A043532(A233583(n+1))]` -/
def P17412996481014024633.Spec : Prop :=
  ∀ n, (P17412996481014024633.a n : ℤ) = A031964 (n + 1)

end A031964

/-! ## A031964.P12419948487616717125

`A059995(lcm(4, A031946(n+1)))`
-/

namespace A031964.P12419948487616717125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059995 (Int.lcm 4 (A031946 (n + 1)))

end

end A031964.P12419948487616717125

namespace A031964

/-- `A059995(lcm(4, A031946(n+1)))` -/
def P12419948487616717125.Spec : Prop :=
  ∀ n, P12419948487616717125.a n = A031964 (n + 1)

end A031964

/-! ## A031964.P17136248806536132862

`A002266(A049356(n+1))`
-/

namespace A031964.P17136248806536132862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002266 (A049356 (n + 1)).toNat

end

end A031964.P17136248806536132862

namespace A031964

/-- `A002266(A049356(n+1))` -/
def P17136248806536132862.Spec : Prop :=
  ∀ n, P17136248806536132862.a n = A031964 (n + 1)

end A031964

/-! ## A031964.P3976473066837861562

`eq[6, A332550(A007091(n))]`
-/

namespace A031964.P3976473066837861562
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332550 (A007091 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031964.P3976473066837861562

namespace A031964

/-- `eq[6, A332550(A007091(n))]` -/
def P3976473066837861562.Spec : Prop :=
  ∀ n, (P3976473066837861562.a n : ℤ) = A031964 (n + 1)

end A031964

/-! ## A031964.P2964995413353619721

`A059995(2*A049356(n+1))`
-/

namespace A031964.P2964995413353619721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059995 (2 * A049356 (n + 1)).toNat

end

end A031964.P2964995413353619721

namespace A031964

/-- `A059995(2*A049356(n+1))` -/
def P2964995413353619721.Spec : Prop :=
  ∀ n, P2964995413353619721.a n = A031964 (n + 1)

end A031964

/-! ## A031964.P7215082631668165749

`∩[A023800(n+1), A043604(n+1)]`
-/

namespace A031964.P7215082631668165749
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023800 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043604 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031964.P7215082631668165749

namespace A031964

/-- `∩[A023800(n+1), A043604(n+1)]` -/
def P7215082631668165749.Spec : Prop :=
  ∀ n, (P7215082631668165749.a n : ℤ) = A031964 (n + 1)

end A031964

/-!
# A031965: Numbers with exactly four distinct base-6 digits.

The programs for A031965, the canonical program `A031965.P13517804940984479571` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031965 has offset 1).

The definition of A031965 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4374 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A031965.P13517804940984479571

`eq[4, A043533(n+1)]+1`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A031965

/-- `eq[4, A043533(n+1)]+1` -/
def P13517804940984479571.Spec : Prop :=
  ∀ n, (P13517804940984479571.a n : ℤ) = A031965 (n + 1)

theorem P13517804940984479571.correct : P13517804940984479571.Spec := by
  intro n
  simp only [A031965, Nat.add_sub_cancel]

end A031965

/-! ## A031965.P3592072468153212323

`eq[4, A043533(A028310(n))]`
-/

namespace A031965.P3592072468153212323
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043533 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031965.P3592072468153212323

namespace A031965

/-- `eq[4, A043533(A028310(n))]` -/
def P3592072468153212323.Spec : Prop :=
  ∀ n, (P3592072468153212323.a n : ℤ) = A031965 (n + 1)

end A031965

/-! ## A031965.P11365770294926922974

`A020725(eq[4, A043533(n+1)])`
-/

namespace A031965.P11365770294926922974
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043533 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A031965.P11365770294926922974

namespace A031965

/-- `A020725(eq[4, A043533(n+1)])` -/
def P11365770294926922974.Spec : Prop :=
  ∀ n, P11365770294926922974.a n = A031965 (n + 1)

end A031965

/-! ## A031965.P16170582365268082017

`A065475(eq[4, A043533(n+1)])`
-/

namespace A031965.P16170582365268082017
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043533 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065475 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A031965.P16170582365268082017

namespace A031965

/-- `A065475(eq[4, A043533(n+1)])` -/
def P16170582365268082017.Spec : Prop :=
  ∀ n, P16170582365268082017.a n = A031965 (n + 1)

end A031965

/-! ## A031965.P16860785369366017191

`eq[4, A043558(A319723(n))]`
-/

namespace A031965.P16860785369366017191
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043558 (A319723 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031965.P16860785369366017191

namespace A031965

/-- `eq[4, A043558(A319723(n))]` -/
def P16860785369366017191.Spec : Prop :=
  ∀ n, (P16860785369366017191.a n : ℤ) = A031965 (n + 1)

end A031965

/-! ## A031965.P2056808402632602474

`eq[6, A332550(A007092(n))]`
-/

namespace A031965.P2056808402632602474
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332550 (A007092 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031965.P2056808402632602474

namespace A031965

/-- `eq[6, A332550(A007092(n))]` -/
def P2056808402632602474.Spec : Prop :=
  ∀ n, (P2056808402632602474.a n : ℤ) = A031965 (n + 1)

end A031965

/-! ## A031965.P17459929515377992812

`∩[A023801(n+1), A043612(n+1)]`
-/

namespace A031965.P17459929515377992812
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023801 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043612 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031965.P17459929515377992812

namespace A031965

/-- `∩[A023801(n+1), A043612(n+1)]` -/
def P17459929515377992812.Spec : Prop :=
  ∀ n, (P17459929515377992812.a n : ℤ) = A031965 (n + 1)

end A031965

/-! ## A031965.P3967863565448952413

`lt[A157263(2*(n+1)), A047842(A007092(n))]`
-/

namespace A031965.P3967863565448952413
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157263 (2 * (n + 1))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047842 (A007092 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A031965.P3967863565448952413

namespace A031965

/-- `lt[A157263(2*(n+1)), A047842(A007092(n))]` -/
def P3967863565448952413.Spec : Prop :=
  ∀ n, (P3967863565448952413.a n : ℤ) = A031965 (n + 1)

end A031965

/-! ## A031965.P14442364370861782141

`eq[4, A043533(A233583(n+1))]`
-/

namespace A031965.P14442364370861782141
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043533 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031965.P14442364370861782141

namespace A031965

/-- `eq[4, A043533(A233583(n+1))]` -/
def P14442364370861782141.Spec : Prop :=
  ∀ n, (P14442364370861782141.a n : ℤ) = A031965 (n + 1)

end A031965

/-! ## A031965.P569504211169972415

`eq[6, A332550(A137386(n+1))]`
-/

namespace A031965.P569504211169972415
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332550 (A137386 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031965.P569504211169972415

namespace A031965

/-- `eq[6, A332550(A137386(n+1))]` -/
def P569504211169972415.Spec : Prop :=
  ∀ n, (P569504211169972415.a n : ℤ) = A031965 (n + 1)

end A031965

/-!
# A031966: Numbers with exactly four distinct base-7 digits.

The programs for A031966, the canonical program `A031966.P14962911430947669827` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031966 has offset 1).

The definition of A031966 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4530 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A031966.P14962911430947669827

`eq[4, A043534(A028310(n))]`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A031966

/-- `eq[4, A043534(A028310(n))]` -/
def P14962911430947669827.Spec : Prop :=
  ∀ n, (P14962911430947669827.a n : ℤ) = A031966 (n + 1)

theorem P14962911430947669827.correct : P14962911430947669827.Spec := by
  intro n
  simp only [A031966, Nat.add_sub_cancel]

end A031966

/-! ## A031966.P6846239325774771441

`A020725(eq[4, A043534(n+1)])`
-/

namespace A031966.P6846239325774771441
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043534 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A031966.P6846239325774771441

namespace A031966

/-- `A020725(eq[4, A043534(n+1)])` -/
def P6846239325774771441.Spec : Prop :=
  ∀ n, P6846239325774771441.a n = A031966 (n + 1)

end A031966

/-! ## A031966.P12446399062466359643

`A114637(eq[4, A043534(n+1)])`
-/

namespace A031966.P12446399062466359643
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043534 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114637 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A031966.P12446399062466359643

namespace A031966

/-- `A114637(eq[4, A043534(n+1)])` -/
def P12446399062466359643.Spec : Prop :=
  ∀ n, P12446399062466359643.a n = A031966 (n + 1)

end A031966

/-! ## A031966.P7657159851359234114

`A326178(eq[4, A043534(n+1)])`
-/

namespace A031966.P7657159851359234114
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043534 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326178 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A031966.P7657159851359234114

namespace A031966

/-- `A326178(eq[4, A043534(n+1)])` -/
def P7657159851359234114.Spec : Prop :=
  ∀ n, P7657159851359234114.a n = A031966 (n + 1)

end A031966

/-! ## A031966.P2981520503431778243

`eq[6, A332550(A007093(n))]`
-/

namespace A031966.P2981520503431778243
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332550 (A007093 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031966.P2981520503431778243

namespace A031966

/-- `eq[6, A332550(A007093(n))]` -/
def P2981520503431778243.Spec : Prop :=
  ∀ n, (P2981520503431778243.a n : ℤ) = A031966 (n + 1)

end A031966

/-! ## A031966.P5217653575966463993

`∩[A023802(n+1), A043619(n+1)]`
-/

namespace A031966.P5217653575966463993
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023802 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043619 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031966.P5217653575966463993

namespace A031966

/-- `∩[A023802(n+1), A043619(n+1)]` -/
def P5217653575966463993.Spec : Prop :=
  ∀ n, (P5217653575966463993.a n : ℤ) = A031966 (n + 1)

end A031966

/-! ## A031966.P2108735462179051566

`lt[3, A043534(A233583(n+1))]`
-/

namespace A031966.P2108735462179051566
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043534 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A031966.P2108735462179051566

namespace A031966

/-- `lt[3, A043534(A233583(n+1))]` -/
def P2108735462179051566.Spec : Prop :=
  ∀ n, (P2108735462179051566.a n : ℤ) = A031966 (n + 1)

end A031966

/-!
# A031967: Numbers with exactly four distinct base-8 digits.

The programs for A031967, the canonical program `A031967.P5954372983966849332` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031967 has offset 1).

The definition of A031967 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4459 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A031967.P5954372983966849332

`eq[4, A043535(A028310(n))]`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A031967

/-- `eq[4, A043535(A028310(n))]` -/
def P5954372983966849332.Spec : Prop :=
  ∀ n, (P5954372983966849332.a n : ℤ) = A031967 (n + 1)

theorem P5954372983966849332.correct : P5954372983966849332.Spec := by
  intro n
  simp only [A031967, Nat.add_sub_cancel]

end A031967

/-! ## A031967.P12135705119641404460

`A153152(eq[4, A043535(n+1)])`
-/

namespace A031967.P12135705119641404460
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043535 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153152 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A031967.P12135705119641404460

namespace A031967

/-- `A153152(eq[4, A043535(n+1)])` -/
def P12135705119641404460.Spec : Prop :=
  ∀ n, P12135705119641404460.a n = A031967 (n + 1)

end A031967

/-!
# A031968: Numbers with exactly four distinct base-9 digits.

The programs for A031968, the canonical program `A031968.P14585432749285651485` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031968 has offset 1).

The definition of A031968 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4429 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A031968.P14585432749285651485

`eq[4, A043536(A028310(n))]`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A031968

/-- `eq[4, A043536(A028310(n))]` -/
def P14585432749285651485.Spec : Prop :=
  ∀ n, (P14585432749285651485.a n : ℤ) = A031968 (n + 1)

theorem P14585432749285651485.correct : P14585432749285651485.Spec := by
  intro n
  simp only [A031968, Nat.add_sub_cancel]

end A031968

/-! ## A031968.P3145728102301556401

`eq[6, A332550(A007095(n))]`
-/

namespace A031968.P3145728102301556401
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332550 (A007095 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031968.P3145728102301556401

namespace A031968

/-- `eq[6, A332550(A007095(n))]` -/
def P3145728102301556401.Spec : Prop :=
  ∀ n, (P3145728102301556401.a n : ℤ) = A031968 (n + 1)

end A031968

/-! ## A031968.P5942681547328190477

`eq[4, A043536(A233583(n+1))]`
-/

namespace A031968.P5942681547328190477
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043536 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031968.P5942681547328190477

namespace A031968

/-- `eq[4, A043536(A233583(n+1))]` -/
def P5942681547328190477.Spec : Prop :=
  ∀ n, (P5942681547328190477.a n : ℤ) = A031968 (n + 1)

end A031968

/-!
# A031969: Numbers with exactly four distinct base-10 digits.

The programs for A031969, the canonical program `A031969.P10447734272585646546` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031969 has offset 1).

The definition of A031969 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4536 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A031969.P293513902801050537

`eq[6, A332550(n)]`
-/

namespace A031969.P293513902801050537
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332550 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031969.P293513902801050537

namespace A031969

/-- `eq[6, A332550(n)]` -/
def P293513902801050537.Spec : Prop :=
  ∀ n, (P293513902801050537.a n : ℤ) = A031969 (n + 1)

end A031969

/-! ## A031969.P10842373396473035128

`eq[3, A275150(A139337(n))]`
-/

namespace A031969.P10842373396473035128
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275150 (A139337 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031969.P10842373396473035128

namespace A031969

/-- `eq[3, A275150(A139337(n))]` -/
def P10842373396473035128.Spec : Prop :=
  ∀ n, (P10842373396473035128.a n : ℤ) = A031969 (n + 1)

end A031969

/-! ## A031969.P3413160354082526038

`lt[3, A043562(A004186(n))]`
-/

namespace A031969.P3413160354082526038
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043562 (A004186 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A031969.P3413160354082526038

namespace A031969

/-- `lt[3, A043562(A004186(n))]` -/
def P3413160354082526038.Spec : Prop :=
  ∀ n, (P3413160354082526038.a n : ℤ) = A031969 (n + 1)

end A031969

/-! ## A031969.P10447734272585646546

`lt[3, A043537(A028310(n))]`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A031969

/-- `lt[3, A043537(A028310(n))]` -/
def P10447734272585646546.Spec : Prop :=
  ∀ n, (P10447734272585646546.a n : ℤ) = A031969 (n + 1)

theorem P10447734272585646546.correct : P10447734272585646546.Spec := by
  intro n
  simp only [A031969, Nat.add_sub_cancel]

end A031969

/-! ## A031969.P14007096399818290686

`lt[3, A000120(A086066(n))]`
-/

namespace A031969.P14007096399818290686
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A086066 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A031969.P14007096399818290686

namespace A031969

/-- `lt[3, A000120(A086066(n))]` -/
def P14007096399818290686.Spec : Prop :=
  ∀ n, (P14007096399818290686.a n : ℤ) = A031969 (n + 1)

end A031969

/-! ## A031969.P8151057262966301406

`lt[3, A055642(A137564(n))]`
-/

namespace A031969.P8151057262966301406
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 (A137564 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A031969.P8151057262966301406

namespace A031969

/-- `lt[3, A055642(A137564(n))]` -/
def P8151057262966301406.Spec : Prop :=
  ∀ n, (P8151057262966301406.a n : ℤ) = A031969 (n + 1)

end A031969

/-! ## A031969.P3085846202319853215

`lt[3, A055642(A320486(n))]`
-/

namespace A031969.P3085846202319853215
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 (A320486 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A031969.P3085846202319853215

namespace A031969

/-- `lt[3, A055642(A320486(n))]` -/
def P3085846202319853215.Spec : Prop :=
  ∀ n, (P3085846202319853215.a n : ℤ) = A031969 (n + 1)

end A031969

/-! ## A031969.P9121326297568504657

`filter[A043640(n+1), A178788(#)]`
-/

namespace A031969.P9121326297568504657
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043640 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A178788 (f1 j).toNat = 1) n)

end

end A031969.P9121326297568504657

namespace A031969

/-- `filter[A043640(n+1), A178788(#)]` -/
def P9121326297568504657.Spec : Prop :=
  ∀ n, P9121326297568504657.a n = A031969 (n + 1)

end A031969

/-!
# A031970: Tennis ball problem: Balls 1 and 2 are thrown into a room; you throw one on lawn; then balls 3 and 4 are thrown in and you throw any of the 3 balls onto the lawn; then balls 5 and 6 are thrown in and you throw one of the 4 balls onto the lawn; after n turns, consider all possible collections on lawn and add all the values.

The programs for A031970, the canonical program `A031970.P14969414584206227146` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031970 has offset 0).

The definition of A031970 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A031970.P4702567809354362487

`∑{#}[n-1, (4*n-4*#-1)*A028364(C(n+1, 2)+#)]`
-/

namespace A031970.P4702567809354362487
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, ((4 * n : ℤ) - (4 * k : ℤ) - 1) * A028364 (Nat.choose (n + 1) 2 + k)

end

end A031970.P4702567809354362487

namespace A031970

/-- `∑{#}[n-1, (4*n-4*#-1)*A028364(C(n+1, 2)+#)]` -/
def P4702567809354362487.Spec : Prop :=
  ∀ n, P4702567809354362487.a n = A031970 n

end A031970

/-! ## A031970.P14969414584206227146

`(2*n²+5*n+4)*C(2*n+1, n)/(n+2)-2^(2*n+1)`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A031970

/-- `(2*n²+5*n+4)*C(2*n+1, n)/(n+2)-2^(2*n+1)` -/
def P14969414584206227146.Spec : Prop :=
  ∀ n, P14969414584206227146.a n = (A031970 n : ℚ)

end A031970

/-! ## A031970.P4457834882514493906

`∏[2/(n+1)+4]/2-2*4^n-A001791(n+1)`
-/

namespace A031970.P4457834882514493906
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 / (n + 1 : ℚ) + 4

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (∏ j ∈ Finset.range (n + 1), f1 j) / 2 - (2 * 4 ^ n : ℚ) - (A001791 (n + 1) : ℚ)

end

end A031970.P4457834882514493906

namespace A031970

/-- `∏[2/(n+1)+4]/2-2*4^n-A001791(n+1)` -/
def P4457834882514493906.Spec : Prop :=
  ∀ n, P4457834882514493906.a n = (A031970 n : ℚ)

end A031970

/-! ## A031970.P4447835889416143480

`A065982(n+1)-Δ[A001700(n)]`
-/

namespace A031970.P4447835889416143480
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001700 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065982 (n + 1) - (f1 (n + 1) - f1 n)

end

end A031970.P4447835889416143480

namespace A031970

/-- `A065982(n+1)-Δ[A001700(n)]` -/
def P4447835889416143480.Spec : Prop :=
  ∀ n, P4447835889416143480.a n = A031970 n

end A031970

/-! ## A031970.P5475120355290564461

`A296771(n+1)-A001700(n+1)`
-/

namespace A031970.P5475120355290564461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296771 (n + 1) - A001700 (n + 1)

end

end A031970.P5475120355290564461

namespace A031970

/-- `A296771(n+1)-A001700(n+1)` -/
def P5475120355290564461.Spec : Prop :=
  ∀ n, P5475120355290564461.a n = A031970 n

end A031970

/-! ## A031970.P10646332706775620421

`A065982(n+1)-A024482(n+2)`
-/

namespace A031970.P10646332706775620421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065982 (n + 1) - A024482 (n + 2)

end

end A031970.P10646332706775620421

namespace A031970

/-- `A065982(n+1)-A024482(n+2)` -/
def P10646332706775620421.Spec : Prop :=
  ∀ n, P10646332706775620421.a n = A031970 n

end A031970

/-! ## A031970.P16426183550128537138

`A000531(n+1)-A026023(2*n)`
-/

namespace A031970.P16426183550128537138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000531 (n + 1) - A026023 (2 * n)

end

end A031970.P16426183550128537138

namespace A031970

/-- `A000531(n+1)-A026023(2*n)` -/
def P16426183550128537138.Spec : Prop :=
  ∀ n, P16426183550128537138.a n = A031970 n

end A031970

/-! ## A031970.P7111642400028128684

`A340568(2*n+3)-A000531(n+1)`
-/

namespace A031970.P7111642400028128684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340568 (2 * n + 3) - A000531 (n + 1)

end

end A031970.P7111642400028128684

namespace A031970

/-- `A340568(2*n+3)-A000531(n+1)` -/
def P7111642400028128684.Spec : Prop :=
  ∀ n, P7111642400028128684.a n = A031970 n

end A031970

/-! ## A031970.P13414206360327712440

`(n+1)*A001791(n+1)-A000346(n)`
-/

namespace A031970.P13414206360327712440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A001791 (n + 1) - A000346 n

end

end A031970.P13414206360327712440

namespace A031970

/-- `(n+1)*A001791(n+1)-A000346(n)` -/
def P13414206360327712440.Spec : Prop :=
  ∀ n, P13414206360327712440.a n = A031970 n

end A031970

/-! ## A031970.P11283062277156078113

`(n+1)²*A000108(n+1)-A000346(n)`
-/

namespace A031970.P11283062277156078113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) * A000108 (n + 1) - A000346 n

end

end A031970.P11283062277156078113

namespace A031970

/-- `(n+1)²*A000108(n+1)-A000346(n)` -/
def P11283062277156078113.Spec : Prop :=
  ∀ n, P11283062277156078113.a n = A031970 n

end A031970

/-! ## A031970.P177713400434032397

`A340568(2*(n+1))-A037955(2*n+1)`
-/

namespace A031970.P177713400434032397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340568 (2 * (n + 1)) - A037955 (2 * n + 1)

end

end A031970.P177713400434032397

namespace A031970

/-- `A340568(2*(n+1))-A037955(2*n+1)` -/
def P177713400434032397.Spec : Prop :=
  ∀ n, P177713400434032397.a n = A031970 n

end A031970

/-! ## A031970.P4168470669088413438

`A027305(2*n+1)-A001405(2*n+3)`
-/

namespace A031970.P4168470669088413438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027305 (2 * n + 1) - A001405 (2 * n + 3)

end

end A031970.P4168470669088413438

namespace A031970

/-- `A027305(2*n+1)-A001405(2*n+3)` -/
def P4168470669088413438.Spec : Prop :=
  ∀ n, P4168470669088413438.a n = A031970 n

end A031970

/-! ## A031970.P15080146449187380801

`A107373(2*n+3)-A037952(2*(n+1))`
-/

namespace A031970.P15080146449187380801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107373 (2 * n + 3) - A037952 (2 * (n + 1))

end

end A031970.P15080146449187380801

namespace A031970

/-- `A107373(2*n+3)-A037952(2*(n+1))` -/
def P15080146449187380801.Spec : Prop :=
  ∀ n, P15080146449187380801.a n = A031970 n

end A031970

/-! ## A031970.P12892960979121608866

`A340568(2*n+3)-A107373(2*n+3)`
-/

namespace A031970.P12892960979121608866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340568 (2 * n + 3) - A107373 (2 * n + 3)

end

end A031970.P12892960979121608866

namespace A031970

/-- `A340568(2*n+3)-A107373(2*n+3)` -/
def P12892960979121608866.Spec : Prop :=
  ∀ n, P12892960979121608866.a n = A031970 n

end A031970

/-! ## A031970.P601557110452004887

`A296771(n+1)-A001405(A005408(n+1))`
-/

namespace A031970.P601557110452004887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296771 (n + 1) - A001405 (A005408 (n + 1)).toNat

end

end A031970.P601557110452004887

namespace A031970

/-- `A296771(n+1)-A001405(A005408(n+1))` -/
def P601557110452004887.Spec : Prop :=
  ∀ n, P601557110452004887.a n = A031970 n

end A031970

/-! ## A031970.P8171612353635409102

`A296771(n+1)-A001405(A144396(n+1))`
-/

namespace A031970.P8171612353635409102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296771 (n + 1) - A001405 (A144396 (n + 1)).toNat

end

end A031970.P8171612353635409102

namespace A031970

/-- `A296771(n+1)-A001405(A144396(n+1))` -/
def P8171612353635409102.Spec : Prop :=
  ∀ n, P8171612353635409102.a n = A031970 n

end A031970

/-! ## A031970.P1544989020512794241

`A139262(n+1)+A002457(n)-A001791(n+1)`
-/

namespace A031970.P1544989020512794241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139262 (n + 1) + (A002457 n - A001791 (n + 1))

end

end A031970.P1544989020512794241

namespace A031970

/-- `A139262(n+1)+A002457(n)-A001791(n+1)` -/
def P1544989020512794241.Spec : Prop :=
  ∀ n, P1544989020512794241.a n = A031970 n

end A031970

/-! ## A031970.P13510562645619024366

`A000108(n+1)+A000531(n+1)-A000984(n+1)`
-/

namespace A031970.P13510562645619024366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000108 (n + 1) + (A000531 (n + 1) - A000984 (n + 1))

end

end A031970.P13510562645619024366

namespace A031970

/-- `A000108(n+1)+A000531(n+1)-A000984(n+1)` -/
def P13510562645619024366.Spec : Prop :=
  ∀ n, P13510562645619024366.a n = A031970 n

end A031970

/-! ## A031970.P327302470974910229

`A000531(n+1)+A000984(n+1)-A001700(n+1)`
-/

namespace A031970.P327302470974910229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000531 (n + 1) + (A000984 (n + 1) - A001700 (n + 1))

end

end A031970.P327302470974910229

namespace A031970

/-- `A000531(n+1)+A000984(n+1)-A001700(n+1)` -/
def P327302470974910229.Spec : Prop :=
  ∀ n, P327302470974910229.a n = A031970 n

end A031970

/-!
# A031971: a(n) = Sum_{k=1..n} k^n.

The programs for A031971, the canonical program `A031971.P17707893280538155285` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031971 has offset 1).

The definition of A031971 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, (#+1)^(n+1)]` (program `A031971.P17707893280538155285`, by `A031971.P17707893280538155285.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A031971.P17707893280538155285

`∑{#}[n, (#+1)^(n+1)]`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A031971

/-- `∑{#}[n, (#+1)^(n+1)]` -/
def P17707893280538155285.Spec : Prop :=
  ∀ n, (P17707893280538155285.a n : ℤ) = A031971 (n + 1)

theorem P17707893280538155285.correct : P17707893280538155285.Spec := by
  intro n
  simp only [A031971, Nat.add_sub_cancel]

end A031971

/-! ## A031971.P13896780114447402863

`A215083(∑[2+n])`
-/

namespace A031971.P13896780114447402863
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215083 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A031971.P13896780114447402863

namespace A031971

/-- `A215083(∑[2+n])` -/
def P13896780114447402863.Spec : Prop :=
  ∀ n, P13896780114447402863.a n = A031971 (n + 1)

end A031971

/-! ## A031971.P3611221105060705717

`A391310(∑[n]+2*(n+2))`
-/

namespace A031971.P3611221105060705717
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391310 (∑ j ∈ Finset.range (n + 1), f1 j + 2 * (n + 2))

end

end A031971.P3611221105060705717

namespace A031971

/-- `A391310(∑[n]+2*(n+2))` -/
def P3611221105060705717.Spec : Prop :=
  ∀ n, P3611221105060705717.a n = A031971 (n + 1)

end A031971

/-! ## A031971.P9704232920014623590

`A121706(n+1)+(n+1)^(n+1)`
-/

namespace A031971.P9704232920014623590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121706 (n + 1) + ((n + 1) ^ (n + 1) : ℤ)

end

end A031971.P9704232920014623590

namespace A031971

/-- `A121706(n+1)+(n+1)^(n+1)` -/
def P9704232920014623590.Spec : Prop :=
  ∀ n, P9704232920014623590.a n = A031971 (n + 1)

end A031971

/-! ## A031971.P13016748627032196836

`record[A391310(n)+A091884(n)]`
-/

namespace A031971.P13016748627032196836
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391310 n + A091884 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A031971.P13016748627032196836

namespace A031971

/-- `record[A391310(n)+A091884(n)]` -/
def P13016748627032196836.Spec : Prop :=
  ∀ n, P13016748627032196836.a n = A031971 (n + 1)

end A031971

/-! ## A031971.P2877385197627737589

`record[A391310(n)+A174551(n)]`
-/

namespace A031971.P2877385197627737589
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391310 n + A174551 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A031971.P2877385197627737589

namespace A031971

/-- `record[A391310(n)+A174551(n)]` -/
def P2877385197627737589.Spec : Prop :=
  ∀ n, P2877385197627737589.a n = A031971 (n + 1)

end A031971

/-! ## A031971.P14937479416856700174

`A000169(n+2)-A191686(n+2)`
-/

namespace A031971.P14937479416856700174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000169 (n + 2) - A191686 (n + 2)

end

end A031971.P14937479416856700174

namespace A031971

/-- `A000169(n+2)-A191686(n+2)` -/
def P14937479416856700174.Spec : Prop :=
  ∀ n, P14937479416856700174.a n = A031971 (n + 1)

end A031971

/-! ## A031971.P6599249800454408223

`A341331(n+1)+A121706(n+1)+A121706(n+1)`
-/

namespace A031971.P6599249800454408223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341331 (n + 1) + A121706 (n + 1) + A121706 (n + 1)

end

end A031971.P6599249800454408223

namespace A031971

/-- `A341331(n+1)+A121706(n+1)+A121706(n+1)` -/
def P6599249800454408223.Spec : Prop :=
  ∀ n, P6599249800454408223.a n = A031971 (n + 1)

end A031971

/-! ## A031971.P10286075055734645890

`A215078(∑[n+2])`
-/

namespace A031971.P10286075055734645890
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215078 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A031971.P10286075055734645890

namespace A031971

/-- `A215078(∑[n+2])` -/
def P10286075055734645890.Spec : Prop :=
  ∀ n, P10286075055734645890.a n = A031971 (n + 1)

end A031971

/-!
# A031972: a(n) = Sum_{k=1..n} n^k.

The programs for A031972, the canonical program `A031972.P13618220790735220375` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031972 has offset 0).

The definition of A031972 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n-1, n^(#+1)]` (program `A031972.P13618220790735220375`, by `A031972.P13618220790735220375.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A031972.P13618220790735220375

`∑{#}[n-1, n^(#+1)]`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A031972

/-- `∑{#}[n-1, n^(#+1)]` -/
def P13618220790735220375.Spec : Prop :=
  ∀ n, (P13618220790735220375.a n : ℤ) = A031972 n

theorem P13618220790735220375.correct : P13618220790735220375.Spec := by
  intro n
  simp only [A031972]

end A031972

/-! ## A031972.P6632819154519919442

`A031973(n)-1`
-/

namespace A031972.P6632819154519919442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031973 n - 1

end

end A031972.P6632819154519919442

namespace A031972

/-- `A031973(n)-1` -/
def P6632819154519919442.Spec : Prop :=
  ∀ n, P6632819154519919442.a n = A031972 n

end A031972

/-! ## A031972.P235309300596761282

`n*A023037(n)`
-/

namespace A031972.P235309300596761282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A023037 n

end

end A031972.P235309300596761282

namespace A031972

/-- `n*A023037(n)` -/
def P235309300596761282.Spec : Prop :=
  ∀ n, P235309300596761282.a n = A031972 n

end A031972

/-! ## A031972.P560340913335665393

`n^n-1+A023037(n)`
-/

namespace A031972.P560340913335665393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ n : ℤ) - 1 + A023037 n

end

end A031972.P560340913335665393

namespace A031972

/-- `n^n-1+A023037(n)` -/
def P560340913335665393.Spec : Prop :=
  ∀ n, P560340913335665393.a n = A031972 n

end A031972

/-! ## A031972.P15331705726836068229

`∑{#}[n, n^#]-1`
-/

namespace A031972.P15331705726836068229
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ k ∈ Finset.range (f1 n + 1), n ^ k : ℕ) : ℤ) - 1

end

end A031972.P15331705726836068229

namespace A031972

/-- `∑{#}[n, n^#]-1` -/
def P15331705726836068229.Spec : Prop :=
  ∀ n, P15331705726836068229.a n = A031972 n

end A031972

/-! ## A031972.P1652481186601432841

`lcm(n, A023037(A028310(n)))`
-/

namespace A031972.P1652481186601432841
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (n : ℤ) (A023037 (A028310 n).toNat)

end

end A031972.P1652481186601432841

namespace A031972

/-- `lcm(n, A023037(A028310(n)))` -/
def P1652481186601432841.Spec : Prop :=
  ∀ n, (P1652481186601432841.a n : ℤ) = A031972 n

end A031972

/-! ## A031972.P12092423599677292253

`lcm(log2(A000079(n)), A023037(n))`
-/

namespace A031972.P12092423599677292253
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (SequenceMachineLib.roundAway (Real.logb 2 (A000079 n : ℝ))) (A023037 n)

end

end A031972.P12092423599677292253

namespace A031972

/-- `lcm(log2(A000079(n)), A023037(n))` -/
def P12092423599677292253.Spec : Prop :=
  ∀ n, (P12092423599677292253.a n : ℤ) = A031972 n

end A031972

/-! ## A031972.P62516619418226448

`A000312(n)+A023037(n)-1`
-/

namespace A031972.P62516619418226448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000312 n + (A023037 n - 1)

end

end A031972.P62516619418226448

namespace A031972

/-- `A000312(n)+A023037(n)-1` -/
def P62516619418226448.Spec : Prop :=
  ∀ n, P62516619418226448.a n = A031972 n

end A031972

/-! ## A031972.P17843121113797199674

`A014566(n)+A023037(n)-2`
-/

namespace A031972.P17843121113797199674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014566 n + (A023037 n - 2)

end

end A031972.P17843121113797199674

namespace A031972

/-- `A014566(n)+A023037(n)-2` -/
def P17843121113797199674.Spec : Prop :=
  ∀ n, P17843121113797199674.a n = A031972 n

end A031972

/-! ## A031972.P8342657936702001700

`A068475(n)+A023811(A028310(n))`
-/

namespace A031972.P8342657936702001700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068475 n + A023811 (A028310 n).toNat

end

end A031972.P8342657936702001700

namespace A031972

/-- `A068475(n)+A023811(A028310(n))` -/
def P8342657936702001700.Spec : Prop :=
  ∀ n, P8342657936702001700.a n = A031972 n

end A031972

/-!
# A031973: a(n) = Sum_{k=0..n} n^k.

The programs for A031973, the canonical program `A031973.P7186585604665946356` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031973 has offset 0).

The definition of A031973 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, n^#]` (program `A031973.P7186585604665946356`, by `A031973.P7186585604665946356.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A031973.P7186585604665946356

`∑{#}[n, n^#]`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A031973

/-- `∑{#}[n, n^#]` -/
def P7186585604665946356.Spec : Prop :=
  ∀ n, (P7186585604665946356.a n : ℤ) = A031973 n

theorem P7186585604665946356.correct : P7186585604665946356.Spec := by
  intro n
  simp only [A031973]

end A031973

/-! ## A031973.P2585598186770802097

`A031972(n)+1`
-/

namespace A031973.P2585598186770802097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031972 n + 1

end

end A031973.P2585598186770802097

namespace A031973

/-- `A031972(n)+1` -/
def P2585598186770802097.Spec : Prop :=
  ∀ n, P2585598186770802097.a n = A031973 n

end A031973

/-! ## A031973.P9029558772870060957

`A023037(n)+A000312(n)`
-/

namespace A031973.P9029558772870060957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023037 n + A000312 n

end

end A031973.P9029558772870060957

namespace A031973

/-- `A023037(n)+A000312(n)` -/
def P9029558772870060957.Spec : Prop :=
  ∀ n, P9029558772870060957.a n = A031973 n

end A031973

/-! ## A031973.P5797621105749443023

`A104878(C(2*n+1, 2)+n)`
-/

namespace A031973.P5797621105749443023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104878 (Nat.choose (2 * n + 1) 2 + n)

end

end A031973.P5797621105749443023

namespace A031973

/-- `A104878(C(2*n+1, 2)+n)` -/
def P5797621105749443023.Spec : Prop :=
  ∀ n, P5797621105749443023.a n = A031973 n

end A031973

/-! ## A031973.P8885486706050570449

`n*A023037(n)+1`
-/

namespace A031973.P8885486706050570449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A023037 n + 1

end

end A031973.P8885486706050570449

namespace A031973

/-- `n*A023037(n)+1` -/
def P8885486706050570449.Spec : Prop :=
  ∀ n, P8885486706050570449.a n = A031973 n

end A031973

/-! ## A031973.P14420217269535168619

`A014566(n)+A023037(n)-1`
-/

namespace A031973.P14420217269535168619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014566 n + (A023037 n - 1)

end

end A031973.P14420217269535168619

namespace A031973

/-- `A014566(n)+A023037(n)-1` -/
def P14420217269535168619.Spec : Prop :=
  ∀ n, P14420217269535168619.a n = A031973 n

end A031973

/-! ## A031973.P17301862628557414326

`A189001(n)-n*A068475(n)`
-/

namespace A031973.P17301862628557414326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189001 n - (n : ℤ) * A068475 n

end

end A031973.P17301862628557414326

namespace A031973

/-- `A189001(n)-n*A068475(n)` -/
def P17301862628557414326.Spec : Prop :=
  ∀ n, P17301862628557414326.a n = A031973 n

end A031973

/-! ## A031973.P4568035996369495056

`A068475(n)+A058128(A028310(n))`
-/

namespace A031973.P4568035996369495056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068475 n + A058128 (A028310 n).toNat

end

end A031973.P4568035996369495056

namespace A031973

/-- `A068475(n)+A058128(A028310(n))` -/
def P4568035996369495056.Spec : Prop :=
  ∀ n, P4568035996369495056.a n = A031973 n

end A031973

/-! ## A031973.P6590215811350310379

`A062813(A028310(n))+A062805(n)+1`
-/

namespace A031973.P6590215811350310379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062813 (A028310 n).toNat + (A062805 n + 1)

end

end A031973.P6590215811350310379

namespace A031973

/-- `A062813(A028310(n))+A062805(n)+1` -/
def P6590215811350310379.Spec : Prop :=
  ∀ n, P6590215811350310379.a n = A031973 n

end A031973

/-!
# A031974: 1 repeated prime(n) times.

The programs for A031974, the canonical program `A031974.P16913744868793363443` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031974 has offset 1).

The definition of A031974 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A031974.P16913744868793363443

`(10^A000040(n+1)-1)/9`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A031974

/-- `(10^A000040(n+1)-1)/9` -/
def P16913744868793363443.Spec : Prop :=
  ∀ n, P16913744868793363443.a n = (A031974 (n + 1) : ℚ)

end A031974

/-! ## A031974.P465528140901855555

`Δ[A097708(n)]`
-/

namespace A031974.P465528140901855555
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097708 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A031974.P465528140901855555

namespace A031974

/-- `Δ[A097708(n)]` -/
def P465528140901855555.Spec : Prop :=
  ∀ n, P465528140901855555.a n = A031974 (n + 1)

end A031974

/-! ## A031974.P10181908300773747442

`record[A063671(n+1)]`
-/

namespace A031974.P10181908300773747442
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063671 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A031974.P10181908300773747442

namespace A031974

/-- `record[A063671(n+1)]` -/
def P10181908300773747442.Spec : Prop :=
  ∀ n, P10181908300773747442.a n = A031974 (n + 1)

end A031974

/-! ## A031974.P12186606540231672303

`A002275(Δ[A007504(n)])`
-/

namespace A031974.P12186606540231672303
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002275 (f1 (n + 1) - f1 n).toNat

end

end A031974.P12186606540231672303

namespace A031974

/-- `A002275(Δ[A007504(n)])` -/
def P12186606540231672303.Spec : Prop :=
  ∀ n, P12186606540231672303.a n = A031974 (n + 1)

end A031974

/-! ## A031974.P17870645276126365842

`A000042(A000040(n+1))`
-/

namespace A031974.P17870645276126365842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000042 (A000040 (n + 1)).toNat

end

end A031974.P17870645276126365842

namespace A031974

/-- `A000042(A000040(n+1))` -/
def P17870645276126365842.Spec : Prop :=
  ∀ n, P17870645276126365842.a n = A031974 (n + 1)

end A031974

/-!
# A031979: Smallest digit of n concatenated with largest digit of n is prime.

The programs for A031979, there is no canonical definition to state claims against.
-/

/-! ## A031979.P5882417347592604781

`eq[A032741(A004185(n)²), A055642(n)]`
-/

namespace A031979.P5882417347592604781
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032741 (A004185 n ^ 2).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A031979.P5882417347592604781

/-! ## A031979.P850219424508337450

`eq[A032741(A004185(n)²), A262190(n)]`
-/

namespace A031979.P850219424508337450
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032741 (A004185 n ^ 2).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262190 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A031979.P850219424508337450

/-! ## A031979.P16162554083361338093

`eq[A053204(A004185(n)), A276502(n+1)]`
-/

namespace A031979.P16162554083361338093
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053204 (A004185 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276502 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A031979.P16162554083361338093

/-! ## A031979.P14514246981683234773

`eq[A032741(A004185(n)²), A276502(n+1)]`
-/

namespace A031979.P14514246981683234773
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032741 (A004185 n ^ 2).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276502 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A031979.P14514246981683234773

/-! ## A031979.P14330469727897499291

`A359381(n+5)+A086011(A350257(n+2))`
-/

namespace A031979.P14330469727897499291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359381 (n + 5) + A086011 (A350257 (n + 2)).toNat

end

end A031979.P14330469727897499291

/-!
# A031980: a(n) is the smallest number >= 1 not occurring earlier and not the sum of cubes of two distinct earlier terms.

The programs for A031980, there is no canonical definition to state claims against.
-/

/-! ## A031980.P8327754862654347071

`eq[A023533(A064555(n+1)), A025468(n)]`
-/

namespace A031980.P8327754862654347071
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023533 (A064555 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025468 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A031980.P8327754862654347071

/-! ## A031980.P3287273580060968975

`eq[A025468(n), A166260(A051225(n+1))]`
-/

namespace A031980.P3287273580060968975
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025468 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166260 (A051225 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A031980.P3287273580060968975

/-! ## A031980.P10696938939825078999

`eq[A007814(A038884(n+1)), A025468(n)]`
-/

namespace A031980.P10696938939825078999
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007814 (A038884 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025468 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A031980.P10696938939825078999

/-! ## A031980.P13971118567650673416

`eq[1, A048766(A048766(n))+A025468(n)]`
-/

namespace A031980.P13971118567650673416
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048766 (A048766 n).toNat + A025468 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031980.P13971118567650673416

/-! ## A031980.P2435758482461682042

`eq[A023531(A000217(n)), A025468(n)]`
-/

namespace A031980.P2435758482461682042
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023531 (A000217 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025468 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A031980.P2435758482461682042

/-! ## A031980.P14524232002243178437

`lt[A025468(n), n/A295000(n+1)]`
-/

namespace A031980.P14524232002243178437
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025468 n

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (A295000 (n + 1) : ℚ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℚ) < f2 j) n

end

end A031980.P14524232002243178437

/-! ## A031980.P11383137620129959033

`lt[A025468(n)*A295000(n+1), A074206(n)]`
-/

namespace A031980.P11383137620129959033
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025468 n * A295000 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074206 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A031980.P11383137620129959033

/-! ## A031980.P1961518385461457093

`lt[A025468(n)*A219722(3*(n+1)), A074206(n)]`
-/

namespace A031980.P1961518385461457093
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025468 n * A219722 (3 * (n + 1))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074206 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A031980.P1961518385461457093

/-! ## A031980.P13454325491239348212

`eq[A025468(n), A063524(A006995(2*(n+1)))]`
-/

namespace A031980.P13454325491239348212
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025468 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063524 (A006995 (2 * (n + 1))).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A031980.P13454325491239348212

/-! ## A031980.P13309693068094945499

`eq[A025468(n), A303709(n²+1)]`
-/

namespace A031980.P13309693068094945499
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025468 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303709 (n ^ 2 + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A031980.P13309693068094945499

/-! ## A031980.P16601026825280502359

`eq[A025468(n), A063524(A002522(n))]`
-/

namespace A031980.P16601026825280502359
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025468 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063524 (A002522 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A031980.P16601026825280502359

/-! ## A031980.P4306020938317610048

`eq[A010057(32*n), A280618(n)]`
-/

namespace A031980.P4306020938317610048
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010057 (32 * n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280618 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A031980.P4306020938317610048

/-! ## A031980.P977742451874314882

`eq[A025468(n), A068600(A053194(n+1))]`
-/

namespace A031980.P977742451874314882
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025468 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068600 (A053194 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A031980.P977742451874314882

/-! ## A031980.P17401269646118564460

`eq[A025468(n), A100995(A055999(2*(n+1)))]`
-/

namespace A031980.P17401269646118564460
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025468 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100995 (A055999 (2 * (n + 1))).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A031980.P17401269646118564460

/-! ## A031980.P4597671977441298844

`eq[A039963(A331845(n)), A178334(n)]`
-/

namespace A031980.P4597671977441298844
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039963 (A331845 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178334 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A031980.P4597671977441298844

/-!
# A031981: a(1) = 1, a(2) = 2, a(n) = smallest number not the sum of cubes of >= 1 distinct earlier terms.

The programs for A031981, there is no canonical definition to state claims against.
-/

/-! ## A031981.P14091447214322548996

`record[gcd(n, A279329(n))]`
-/

namespace A031981.P14091447214322548996
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n : ℤ) (A279329 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A031981.P14091447214322548996

/-! ## A031981.P10069763991296134993

`lt[A331845(n), acot(n-1)]`
-/

namespace A031981.P10069763991296134993
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331845 n

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.acot ((n : ℤ) - 1 : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℝ) < f2 j) n

end

end A031981.P10069763991296134993

/-! ## A031981.P3781921612827143848

`A001476(n)+T(-1, 1)` with `a(0)=1`
-/

namespace A031981.P3781921612827143848
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A001476 n + SequenceMachineLib.triAt a (-1) 1

end

end A031981.P3781921612827143848

/-! ## A031981.P303882733558482577

`eq[0, A331845(C(3, n)+n)]`
-/

namespace A031981.P303882733558482577
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331845 (Nat.choose 3 n + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031981.P303882733558482577

/-! ## A031981.P3052082544395768429

`eq[A063524(n), A279329(n)]`
-/

namespace A031981.P3052082544395768429
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063524 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279329 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A031981.P3052082544395768429

/-! ## A031981.P6557225734778752504

`eq[A063524(n), A331845(n)]`
-/

namespace A031981.P6557225734778752504
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063524 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331845 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A031981.P6557225734778752504

/-! ## A031981.P5151938010046954296

`∪[A000156(n), A001476(n+1)]`
-/

namespace A031981.P5151938010046954296
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000156 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001476 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A031981.P5151938010046954296

/-! ## A031981.P12263890845904509411

`A000007(n)+comp[A003997(n+1)]`
-/

namespace A031981.P12263890845904509411
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003997 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℤ)

end

end A031981.P12263890845904509411

/-! ## A031981.P13144051495170997651

`eq[1, A002265(a(A279329(n))²)]` with `a(0)=2, a(1)=1`
-/

namespace A031981.P13144051495170997651
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2, 1] fun n f2 =>
  A002265 (f2 (A279329 n).toNat ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031981.P13144051495170997651

/-! ## A031981.P13547924774952354605

`A028310(comp[A003997(n+1)])`
-/

namespace A031981.P13547924774952354605
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003997 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A031981.P13547924774952354605

/-! ## A031981.P6849483886185857805

`eq[A033322(n+1), A279329(n)]`
-/

namespace A031981.P6849483886185857805
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033322 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279329 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A031981.P6849483886185857805

/-! ## A031981.P10214769606564674837

`eq[A033322(n+1), A331845(n)]`
-/

namespace A031981.P10214769606564674837
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033322 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331845 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A031981.P10214769606564674837

/-! ## A031981.P17916052221201209927

`eq[A000007(xor(1, n)), A279329(n)]`
-/

namespace A031981.P17916052221201209927
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 (Nat.xor 1 n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279329 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A031981.P17916052221201209927

/-! ## A031981.P2684712381720290291

`eq[char[A331837(n+1)²], A331845(n)]`
-/

namespace A031981.P2684712381720290291
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331837 (n + 1) ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331845 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A031981.P2684712381720290291

/-! ## A031981.P10978181462313911852

`eq[char[A331837(2*n+1)], A331845(n)]`
-/

namespace A031981.P10978181462313911852
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331837 (2 * n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331845 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A031981.P10978181462313911852

/-! ## A031981.P18035631316291058764

`lt[A331845(n), A014963(A048764(n+1))]`
-/

namespace A031981.P18035631316291058764
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331845 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A048764 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A031981.P18035631316291058764

/-! ## A031981.P4656964699536843160

`A000007(n)+eq[A000007(n), A279329(n)]`
-/

namespace A031981.P4656964699536843160
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279329 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + (SequenceMachineLib.nth (fun j => f1 j = f2 j) n : ℤ)

end

end A031981.P4656964699536843160

/-! ## A031981.P6547094927781828801

`A000007(n)+eq[A000007(n), A331845(n)]`
-/

namespace A031981.P6547094927781828801
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331845 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + (SequenceMachineLib.nth (fun j => f1 j = f2 j) n : ℤ)

end

end A031981.P6547094927781828801

/-! ## A031981.P7171585731289089669

`lt[A331845(n), A014963(A331828(n+1))]`
-/

namespace A031981.P7171585731289089669
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331845 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A331828 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A031981.P7171585731289089669

/-! ## A031981.P1753784182415382509

`lt[A331845(n), A014963(A331820(n+1))]`
-/

namespace A031981.P1753784182415382509
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331845 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A331820 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A031981.P1753784182415382509

/-!
# A031982: a(n) = 1(01)^(2*n+1).

The programs for A031982, there is no canonical definition to state claims against.
-/

/-! ## A031982.P8196840429140781712

`(10^(4*n+4)-1)/99`
-/

namespace A031982.P8196840429140781712
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((10 ^ (4 * n + 4) : ℤ) - 1 : ℚ) / 99

end

end A031982.P8196840429140781712

/-! ## A031982.P16090589408305581751

`A094028(Δ[n²])`
-/

namespace A031982.P16090589408305581751
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094028 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A031982.P16090589408305581751

/-! ## A031982.P16586505925564866522

`record[A094028(xor(1, n))]`
-/

namespace A031982.P16586505925564866522
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094028 (Nat.xor 1 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A031982.P16586505925564866522

/-! ## A031982.P17895844833234444436

`A153500(2*(n+1))`
-/

namespace A031982.P17895844833234444436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153500 (2 * (n + 1))

end

end A031982.P17895844833234444436

/-! ## A031982.P16736693291927190796

`A279028(4*n+2)`
-/

namespace A031982.P16736693291927190796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279028 (4 * n + 2)

end

end A031982.P16736693291927190796

/-!
# A031983: Numbers with exactly five distinct base-6 digits.

The programs for A031983, there is no canonical definition to state claims against.
-/

/-! ## A031983.P18121266430450392065

`floor(record[A049357(A038568(n))]/6)`
-/

namespace A031983.P18121266430450392065
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049357 (A038568 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℚ) / 6⌋

end

end A031983.P18121266430450392065

/-! ## A031983.P13251630497995749908

`floor(record[A049357(A000267(lcm(4, n)/4))]/6)`
-/

namespace A031983.P13251630497995749908
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049357 (A000267 (SequenceMachineLib.roundAway ((Nat.lcm 4 n : ℚ) / 4)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℚ) / 6⌋

end

end A031983.P13251630497995749908

/-! ## A031983.P128949681998415488

`floor(record[A049357(A028920(n))]/6)`
-/

namespace A031983.P128949681998415488
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049357 (A028920 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℚ) / 6⌋

end

end A031983.P128949681998415488

/-! ## A031983.P5469007895357188974

`A152467(A031947(n+1))`
-/

namespace A031983.P5469007895357188974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152467 (A031947 (n + 1)).toNat

end

end A031983.P5469007895357188974

/-! ## A031983.P3717501411361550435

`A230197(A049357(n+1))`
-/

namespace A031983.P3717501411361550435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230197 (A049357 (n + 1)).toNat

end

end A031983.P3717501411361550435

/-!
# A031999: Numbers whose base-4 digits are in nonincreasing order.

The programs for A031999, there is no canonical definition to state claims against.
-/

/-! ## A031999.P13621784796742757687

`A023760(2+n)`
-/

namespace A031999.P13621784796742757687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023760 (2 + n)

end

end A031999.P13621784796742757687

/-! ## A031999.P7759922191159743219

`record[A023760(A286378(A016825(n)))]`
-/

namespace A031999.P7759922191159743219
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023760 (A286378 (A016825 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A031999.P7759922191159743219

/-! ## A031999.P5445513670624070284

`record[A023760(A133310(A133310(n)))]`
-/

namespace A031999.P5445513670624070284
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023760 (A133310 (A133310 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A031999.P5445513670624070284

/-! ## A031999.P12138700199893242068

`record[A023760(A286378(A008611(n)))]`
-/

namespace A031999.P12138700199893242068
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023760 (A286378 (A008611 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A031999.P12138700199893242068

/-! ## A031999.P5825408338851529048

`record[A023760(A286378(A008620(n)))]`
-/

namespace A031999.P5825408338851529048
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023760 (A286378 (A008620 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A031999.P5825408338851529048

/-! ## A031999.P15339107703149108055

`eq[A055949(n+1), A165012(n+1)]+1`
-/

namespace A031999.P15339107703149108055
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055949 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165012 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A031999.P15339107703149108055

/-! ## A031999.P600046203077353057

`eq[0, A037802(n+1)]+1`
-/

namespace A031999.P600046203077353057
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037802 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A031999.P600046203077353057

/-! ## A031999.P666115364301746890

`eq[n, A319720(A028310(n))]`
-/

namespace A031999.P666115364301746890
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319720 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031999.P666115364301746890

/-! ## A031999.P12809323734775015925

`eq[2, A032860(a(A037845(n)))]` with `a(0)=3`
-/

namespace A031999.P12809323734775015925
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [3] fun n f2 =>
  A032860 (f2 (A037845 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031999.P12809323734775015925

/-! ## A031999.P17609863347952760385

`eq[A030103(n+1), A319652(n+1)]+1`
-/

namespace A031999.P17609863347952760385
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030103 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319652 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A031999.P17609863347952760385

/-! ## A031999.P4072202735808213390

`eq[1, char[A319720(n+1)]]`
-/

namespace A031999.P4072202735808213390
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319720 (n + 1)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A031999.P4072202735808213390

/-! ## A031999.P12391661549856240877

`lt[0, char[A319720(ceil(n/6)+1)]]`
-/

namespace A031999.P12391661549856240877
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319720 (⌈(n : ℚ) / 6⌉ + 1).toNat

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A031999.P12391661549856240877

/-! ## A031999.P12407039490411979733

`lt[1, char[A319720(n)]*A276036(n+1)]`
-/

namespace A031999.P12407039490411979733
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319720 n

open Classical in
def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f3 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A276036 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A031999.P12407039490411979733

/-! ## A031999.P9952851653551599595

`eq[A036044(2*n+1), A036044(A319720(n))]`
-/

namespace A031999.P9952851653551599595
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036044 (2 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036044 (A319720 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A031999.P9952851653551599595

/-! ## A031999.P4039925571942188757

`lt[1, char[A319720(n)]*A029749(n)]`
-/

namespace A031999.P4039925571942188757
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319720 n

open Classical in
def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f3 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A029749 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A031999.P4039925571942188757

