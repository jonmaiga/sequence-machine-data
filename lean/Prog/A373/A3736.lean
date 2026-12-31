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
import Seq.B000.C011
import Seq.B000.C012
import Seq.B000.C013
import Seq.B000.C015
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
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C033
import Seq.B000.C035
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C041
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C048
import Seq.B000.C049
import Seq.B000.C050
import Seq.B000.C051
import Seq.B000.C052
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C010
import Seq.B001.C012
import Seq.B001.C013
import Seq.B001.C014
import Seq.B001.C015
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C007
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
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
import Seq.Opaque.C016
import Seq.Opaque.C017
import Seq.Opaque.C019
import Seq.Opaque.C020
import Seq.Opaque.C021
import Seq.Opaque.C022
import Seq.Opaque.C023
import Seq.Opaque.C024
import SequenceMachineLib.Triangle
import Tactics.Generated.bitwise_constants_references
import Tactics.Generated.keepers_merged_references
import Tactics.Generated.offset_window_closers
import Tactics.Generated.unfold_grind_references
import Tactics.generating_function
import Tactics.recursion_induction
import Tactics.unfold_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A373600: a(n) is the sum of prime factors (with multiplicity) in A276086(n), where A276086 is the primorial base exp-function.

The programs for A373600, the canonical program `A373600.P8915145664239715331` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373600 has offset 0).

The definition of A373600 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A373600.P8915145664239715331

`A001414(A276086(n))`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A373600

/-- `A001414(A276086(n))` -/
def P8915145664239715331.Spec : Prop :=
  ∀ n, P8915145664239715331.a n = A373600 n

theorem P8915145664239715331.correct : P8915145664239715331.Spec := by
  intro n
  simp only [A373600]

end A373600

/-! ## A373600.P4087033471164674126

`A053669(n)+a(A276151(n))` with `a(0)=0`
-/

namespace A373600.P4087033471164674126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A053669 n + a (A276151 n).toNat

end

end A373600.P4087033471164674126

namespace A373600

/-- `A053669(n)+a(A276151(n))` -/
def P4087033471164674126.Spec : Prop :=
  ∀ n, P4087033471164674126.a n = A373600 n

end A373600

/-! ## A373600.P14727087847231513036

`A263042(A049345(n))`
-/

namespace A373600.P14727087847231513036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263042 (A049345 n).toNat

end

end A373600.P14727087847231513036

namespace A373600

/-- `A263042(A049345(n))` -/
def P14727087847231513036.Spec : Prop :=
  ∀ n, P14727087847231513036.a n = A373600 n

end A373600

/-! ## A373600.P6708583303242024106

`A373149(A328834(n+1))`
-/

namespace A373600.P6708583303242024106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373149 (A328834 (n + 1)).toNat

end

end A373600.P6708583303242024106

namespace A373600

/-- `A373149(A328834(n+1))` -/
def P6708583303242024106.Spec : Prop :=
  ∀ n, P6708583303242024106.a n = A373600 n

end A373600

/-!
# A373601: a(n) = 1 if the sum of prime factors (with multiplicity) of A276086(n) is a multiple of 3, otherwise 0, where A276086 is the primorial base exp-function.

The programs for A373601, the canonical program `A373601.P4232963300260812751` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373601 has offset 0).

The definition of A373601 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A373601.P4232963300260812751

`A079978(A373600(n))`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A373601

/-- `A079978(A373600(n))` -/
def P4232963300260812751.Spec : Prop :=
  ∀ n, P4232963300260812751.a n = A373601 n

theorem P4232963300260812751.correct : P4232963300260812751.Spec := by
  intro n
  simp only [A373601]

end A373601

/-! ## A373601.P10705745973155280191

`A373371(A276086(n))`
-/

namespace A373601.P10705745973155280191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373371 (A276086 n).toNat

end

end A373601.P10705745973155280191

namespace A373601

/-- `A373371(A276086(n))` -/
def P10705745973155280191.Spec : Prop :=
  ∀ n, P10705745973155280191.a n = A373601 n

end A373601

/-! ## A373601.P1164805201968406638

`A079978(A001414(A276086(n)))`
-/

namespace A373601.P1164805201968406638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079978 (A001414 (A276086 n).toNat).toNat

end

end A373601.P1164805201968406638

namespace A373601

/-- `A079978(A001414(A276086(n)))` -/
def P1164805201968406638.Spec : Prop :=
  ∀ n, P1164805201968406638.a n = A373601 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P1164805201968406638.correct : P1164805201968406638.Spec := by
  sequence_tactic Tactics.offset_window_closers [A373601] [A373601.P1164805201968406638.a, A373601.P4232963300260812751.a] []

end A373601

/-! ## A373601.P5790708117130259647

`char[A373602(1+n)]`
-/

namespace A373601.P5790708117130259647
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373602 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A373601.P5790708117130259647

namespace A373601

/-- `char[A373602(1+n)]` -/
def P5790708117130259647.Spec : Prop :=
  ∀ n, (P5790708117130259647.a n : ℤ) = A373601 n

end A373601

/-! ## A373601.P17547788061761882072

`A373604(A373600(n)%A373617(n+1))`
-/

namespace A373601.P17547788061761882072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373604 (Int.tmod (A373600 n) (A373617 (n + 1))).toNat

end

end A373601.P17547788061761882072

namespace A373601

/-- `A373604(A373600(n)%A373617(n+1))` -/
def P17547788061761882072.Spec : Prop :=
  ∀ n, P17547788061761882072.a n = A373601 n

end A373601

/-!
# A373602: Numbers k such that the sum of prime factors (with multiplicity) of A276086(k) is a multiple of 3, where A276086 is the primorial base exp-function.

The programs for A373602, the canonical program `A373602.P1354447199892951728` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373602 has offset 1).

The definition of A373602 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A373602.P1354447199892951728

`lt[0, A373601(n)]`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A373602

/-- `lt[0, A373601(n)]` -/
def P1354447199892951728.Spec : Prop :=
  ∀ n, (P1354447199892951728.a n : ℤ) = A373602 (n + 1)

theorem P1354447199892951728.correct : P1354447199892951728.Spec := by
  intro n
  simp only [A373602, Nat.add_sub_cancel]

end A373602

/-! ## A373602.P17651052929830779172

`record[(n+1)*A373601(n+1)]`
-/

namespace A373602.P17651052929830779172
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A373601 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A373602.P17651052929830779172

namespace A373602

/-- `record[(n+1)*A373601(n+1)]` -/
def P17651052929830779172.Spec : Prop :=
  ∀ n, P17651052929830779172.a n = A373602 (n + 1)

end A373602

/-! ## A373602.P5381658193071752534

`filter[A376919(n), A373601(#)]`
-/

namespace A373602.P5381658193071752534
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376919 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373601 (f1 j).toNat = 1) n)

end

end A373602.P5381658193071752534

namespace A373602

/-- `filter[A376919(n), A373601(#)]` -/
def P5381658193071752534.Spec : Prop :=
  ∀ n, P5381658193071752534.a n = A373602 (n + 1)

end A373602

/-! ## A373602.P3679644319029151791

`filter[A004442(n), A373601(#)]`
-/

namespace A373602.P3679644319029151791
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004442 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373601 (f1 j).toNat = 1) n)

end

end A373602.P3679644319029151791

namespace A373602

/-- `filter[A004442(n), A373601(#)]` -/
def P3679644319029151791.Spec : Prop :=
  ∀ n, P3679644319029151791.a n = A373602 (n + 1)

end A373602

/-! ## A373602.P17991413841422530842

`filter[A165754(n), A373601(#)]`
-/

namespace A373602.P17991413841422530842
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165754 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373601 (f1 j).toNat = 1) n)

end

end A373602.P17991413841422530842

namespace A373602

/-- `filter[A165754(n), A373601(#)]` -/
def P17991413841422530842.Spec : Prop :=
  ∀ n, P17991413841422530842.a n = A373602 (n + 1)

end A373602

/-! ## A373602.P9306588887857739279

`filter[A168195(n+1), A373601(#)]`
-/

namespace A373602.P9306588887857739279
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168195 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373601 (f1 j).toNat = 1) n)

end

end A373602.P9306588887857739279

namespace A373602

/-- `filter[A168195(n+1), A373601(#)]` -/
def P9306588887857739279.Spec : Prop :=
  ∀ n, P9306588887857739279.a n = A373602 (n + 1)

end A373602

/-! ## A373602.P12277296416574672295

`filter[A064429(n), A373601(#)]`
-/

namespace A373602.P12277296416574672295
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064429 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373601 (f1 j).toNat = 1) n)

end

end A373602.P12277296416574672295

namespace A373602

/-- `filter[A064429(n), A373601(#)]` -/
def P12277296416574672295.Spec : Prop :=
  ∀ n, P12277296416574672295.a n = A373602 (n + 1)

end A373602

/-! ## A373602.P1237722373525928541

`filter[A143579(n), A373601(#)]`
-/

namespace A373602.P1237722373525928541
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143579 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373601 (f1 j).toNat = 1) n)

end

end A373602.P1237722373525928541

namespace A373602

/-- `filter[A143579(n), A373601(#)]` -/
def P1237722373525928541.Spec : Prop :=
  ∀ n, P1237722373525928541.a n = A373602 (n + 1)

end A373602

/-! ## A373602.P11166825838388586049

`filter[A160017(n), A373601(#)]`
-/

namespace A373602.P11166825838388586049
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160017 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373601 (f1 j).toNat = 1) n)

end

end A373602.P11166825838388586049

namespace A373602

/-- `filter[A160017(n), A373601(#)]` -/
def P11166825838388586049.Spec : Prop :=
  ∀ n, P11166825838388586049.a n = A373602 (n + 1)

end A373602

/-! ## A373602.P403884510725306522

`eq[A373565(n), A373601(n)]`
-/

namespace A373602.P403884510725306522
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373565 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373601 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A373602.P403884510725306522

namespace A373602

/-- `eq[A373565(n), A373601(n)]` -/
def P403884510725306522.Spec : Prop :=
  ∀ n, (P403884510725306522.a n : ℤ) = A373602 (n + 1)

end A373602

/-! ## A373602.P2853901049795215899

`eq[A121273(n+1), A373601(n)]`
-/

namespace A373602.P2853901049795215899
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121273 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373601 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A373602.P2853901049795215899

namespace A373602

/-- `eq[A121273(n+1), A373601(n)]` -/
def P2853901049795215899.Spec : Prop :=
  ∀ n, (P2853901049795215899.a n : ℤ) = A373602 (n + 1)

end A373602

/-! ## A373602.P13214043499220556996

`eq[A352177(n+1), A373601(n)]`
-/

namespace A373602.P13214043499220556996
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352177 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373601 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A373602.P13214043499220556996

namespace A373602

/-- `eq[A352177(n+1), A373601(n)]` -/
def P13214043499220556996.Spec : Prop :=
  ∀ n, (P13214043499220556996.a n : ℤ) = A373602 (n + 1)

end A373602

/-! ## A373602.P16598558538198700317

`filter[A236348(n), A373601(#)]`
-/

namespace A373602.P16598558538198700317
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236348 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373601 (f1 j).toNat = 1) n)

end

end A373602.P16598558538198700317

namespace A373602

/-- `filter[A236348(n), A373601(#)]` -/
def P16598558538198700317.Spec : Prop :=
  ∀ n, P16598558538198700317.a n = A373602 (n + 1)

end A373602

/-! ## A373602.P2111802500150910910

`filter[A139179(n+1), A373601(#)]`
-/

namespace A373602.P2111802500150910910
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139179 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373601 (f1 j).toNat = 1) n)

end

end A373602.P2111802500150910910

namespace A373602

/-- `filter[A139179(n+1), A373601(#)]` -/
def P2111802500150910910.Spec : Prop :=
  ∀ n, P2111802500150910910.a n = A373602 (n + 1)

end A373602

/-! ## A373602.P11326630501124278260

`filter[A092942(n), A373601(#)]`
-/

namespace A373602.P11326630501124278260
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092942 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373601 (f1 j).toNat = 1) n)

end

end A373602.P11326630501124278260

namespace A373602

/-- `filter[A092942(n), A373601(#)]` -/
def P11326630501124278260.Spec : Prop :=
  ∀ n, P11326630501124278260.a n = A373602 (n + 1)

end A373602

/-! ## A373602.P11782549953320359894

`filter[A057979(n), A373601(#)]`
-/

namespace A373602.P11782549953320359894
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057979 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373601 (f1 j).toNat = 1) n)

end

end A373602.P11782549953320359894

namespace A373602

/-- `filter[A057979(n), A373601(#)]` -/
def P11782549953320359894.Spec : Prop :=
  ∀ n, P11782549953320359894.a n = A373602 (n + 1)

end A373602

/-! ## A373602.P4996760480823483813

`filter[A174571(2*n), A373601(#)]`
-/

namespace A373602.P4996760480823483813
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174571 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373601 (f1 j).toNat = 1) n)

end

end A373602.P4996760480823483813

namespace A373602

/-- `filter[A174571(2*n), A373601(#)]` -/
def P4996760480823483813.Spec : Prop :=
  ∀ n, P4996760480823483813.a n = A373602 (n + 1)

end A373602

/-! ## A373602.P12846372151419258906

`filter[A018840(3*n), A373601(#)]`
-/

namespace A373602.P12846372151419258906
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018840 (3 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373601 (f1 j).toNat = 1) n)

end

end A373602.P12846372151419258906

namespace A373602

/-- `filter[A018840(3*n), A373601(#)]` -/
def P12846372151419258906.Spec : Prop :=
  ∀ n, P12846372151419258906.a n = A373602 (n + 1)

end A373602

/-!
# A373604: a(n) = 1 if the primorial base representation of 6*n has alternating digit sum (A373605) that is a multiple of 3, otherwise 0.

The programs for A373604, the canonical program `A373604.P3187310618205716567` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373604 has offset 0).

The definition of A373604 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A373830, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A373604.P3187310618205716567

`A373830(6*n)`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A373604

/-- `A373830(6*n)` -/
def P3187310618205716567.Spec : Prop :=
  ∀ n, P3187310618205716567.a n = A373604 n

theorem P3187310618205716567.correct : P3187310618205716567.Spec := by
  intro n
  simp only [A373604]

end A373604

/-! ## A373604.P6832328887241812545

`A369653(6*n)`
-/

namespace A373604.P6832328887241812545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369653 (6 * n)

end

end A373604.P6832328887241812545

namespace A373604

/-- `A369653(6*n)` -/
def P6832328887241812545.Spec : Prop :=
  ∀ n, P6832328887241812545.a n = A373604 n

end A373604

/-! ## A373604.P1507943213566074453

`A373598(6*n)`
-/

namespace A373604.P1507943213566074453
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373598 (6 * n)

end

end A373604.P1507943213566074453

namespace A373604

/-- `A373598(6*n)` -/
def P1507943213566074453.Spec : Prop :=
  ∀ n, P1507943213566074453.a n = A373604 n

end A373604

/-! ## A373604.P8673349945347491763

`A373601(6*n)`
-/

namespace A373604.P8673349945347491763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373601 (6 * n)

end

end A373604.P8673349945347491763

namespace A373604

/-- `A373601(6*n)` -/
def P8673349945347491763.Spec : Prop :=
  ∀ n, P8673349945347491763.a n = A373604 n

end A373604

/-! ## A373604.P10362985549459302232

`A079978(A373831(2*(n+1)))`
-/

namespace A373604.P10362985549459302232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079978 (A373831 (2 * (n + 1))).toNat

end

end A373604.P10362985549459302232

namespace A373604

/-- `A079978(A373831(2*(n+1)))` -/
def P10362985549459302232.Spec : Prop :=
  ∀ n, P10362985549459302232.a n = A373604 n

end A373604

/-! ## A373604.P15884475244375415889

`A078979(A348575(n+2))`
-/

namespace A373604.P15884475244375415889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078979 (A348575 (n + 2)).toNat

end

end A373604.P15884475244375415889

namespace A373604

/-- `A078979(A348575(n+2))` -/
def P15884475244375415889.Spec : Prop :=
  ∀ n, P15884475244375415889.a n = A373604 n

end A373604

/-! ## A373604.P308175883698865123

`A163584(A018824(n+2))`
-/

namespace A373604.P308175883698865123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163584 (A018824 (n + 2)).toNat

end

end A373604.P308175883698865123

namespace A373604

/-- `A163584(A018824(n+2))` -/
def P308175883698865123.Spec : Prop :=
  ∀ n, P308175883698865123.a n = A373604 n

end A373604

/-!
# A373605: Sum of the even-indexed digits minus the sum of the odd-indexed digits in the primorial base representation (A049345) of n.

The programs for A373605, the canonical program `A373605.P8586287855566647772` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373605 has offset 0).

The definition of A373605 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A373605.P13018044872614740789

`A373606(n)-A373607(n)`
-/

namespace A373605.P13018044872614740789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373606 n - A373607 n

end

end A373605.P13018044872614740789

namespace A373605

/-- `A373606(n)-A373607(n)` -/
def P13018044872614740789.Spec : Prop :=
  ∀ n, P13018044872614740789.a n = A373605 n

end A373605

/-! ## A373605.P8586287855566647772

`A195017(A276086(n))`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A373605

/-- `A195017(A276086(n))` -/
def P8586287855566647772.Spec : Prop :=
  ∀ n, P8586287855566647772.a n = A373605 n

theorem P8586287855566647772.correct : P8586287855566647772.Spec := by
  intro n
  simp only [A373605]

end A373605

/-! ## A373605.P11462146618377579680

`2*A373606(n)-A276150(n)`
-/

namespace A373605.P11462146618377579680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A373606 n - A276150 n

end

end A373605.P11462146618377579680

namespace A373605

/-- `2*A373606(n)-A276150(n)` -/
def P11462146618377579680.Spec : Prop :=
  ∀ n, P11462146618377579680.a n = A373605 n

end A373605

/-! ## A373605.P11145617723305425570

`A276150(n)-2*A373607(n)`
-/

namespace A373605.P11145617723305425570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276150 n - 2 * A373607 n

end

end A373605.P11145617723305425570

namespace A373605

/-- `A276150(n)-2*A373607(n)` -/
def P11145617723305425570.Spec : Prop :=
  ∀ n, P11145617723305425570.a n = A373605 n

end A373605

/-! ## A373605.P3639418652162076566

`A373606(n)-A373606(A276154(n))`
-/

namespace A373605.P3639418652162076566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373606 n - A373606 (A276154 n).toNat

end

end A373605.P3639418652162076566

namespace A373605

/-- `A373606(n)-A373606(A276154(n))` -/
def P3639418652162076566.Spec : Prop :=
  ∀ n, P3639418652162076566.a n = A373605 n

end A373605

/-! ## A373605.P12141401922765478635

`A055017(A049345(n))`
-/

namespace A373605.P12141401922765478635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055017 (A049345 n).toNat

end

end A373605.P12141401922765478635

namespace A373605

/-- `A055017(A049345(n))` -/
def P12141401922765478635.Spec : Prop :=
  ∀ n, P12141401922765478635.a n = A373605 n

end A373605

/-! ## A373605.P17499382576971689536

`A004718(A277022(n))`
-/

namespace A373605.P17499382576971689536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004718 (A277022 n).toNat

end

end A373605.P17499382576971689536

namespace A373605

/-- `A004718(A277022(n))` -/
def P17499382576971689536.Spec : Prop :=
  ∀ n, P17499382576971689536.a n = A373605 n

end A373605

/-!
# A373606: Sum of the even-indexed digits in the primorial base representation (A049345) of n.

The programs for A373606, the canonical program `A373606.P5998390692024116640` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373606 has offset 0).

The definition of A373606 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A373606.P18294955947703026012

`A373605(n)+A373607(n)`
-/

namespace A373606.P18294955947703026012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373605 n + A373607 n

end

end A373606.P18294955947703026012

namespace A373606

/-- `A373605(n)+A373607(n)` -/
def P18294955947703026012.Spec : Prop :=
  ∀ n, P18294955947703026012.a n = A373606 n

end A373606

/-! ## A373606.P9126489182045436477

`A276150(n)-A373607(n)`
-/

namespace A373606.P9126489182045436477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276150 n - A373607 n

end

end A373606.P9126489182045436477

namespace A373606

/-- `A276150(n)-A373607(n)` -/
def P9126489182045436477.Spec : Prop :=
  ∀ n, P9126489182045436477.a n = A373606 n

/-- Found by the tactic `unfold_references`. -/
theorem P9126489182045436477.correct : P9126489182045436477.Spec := by
  sequence_tactic Tactics.unfold_references [A373606] [A373606.P9126489182045436477.a, A373606.P5998390692024116640.a] [A276150, A276150.P11723566750596417578.a, A348949, A348949.P12293856470781191875.a, A373607, A373607.P9808312703453020639.a, A003959, A003959.P4118819690015594160.f1, A003959.P4118819690015594160.a, A260188, A260188.P14430406115504159420.f2, A260188.P14430406115504159420.f1, A260188.P14430406115504159420.a, A276086, A276086.P2628529171982043184.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A002110, A002110.P13704446489392701398.a, A014963, A014963.P5975177236000282614.a, A053669, A053669.P10326959857469451860.f1, A053669.P10326959857469451860.a, A276084, A276084.P15799807898370521007.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, A257993, A257993.P18260690725132556195.a] {features := ["zpow"]}

end A373606

/-! ## A373606.P5998390692024116640

`val(A348949(n), 3)`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A373606

/-- `val(A348949(n), 3)` -/
def P5998390692024116640.Spec : Prop :=
  ∀ n, (P5998390692024116640.a n : ℤ) = A373606 n

theorem P5998390692024116640.correct : P5998390692024116640.Spec := by
  intro n
  simp only [A373606]

end A373606

/-! ## A373606.P16933383415284417903

`A373607(A276154(n))`
-/

namespace A373606.P16933383415284417903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373607 (A276154 n).toNat

end

end A373606.P16933383415284417903

namespace A373606

/-- `A373607(A276154(n))` -/
def P16933383415284417903.Spec : Prop :=
  ∀ n, P16933383415284417903.a n = A373606 n

end A373606

/-! ## A373606.P17520583903704900569

`A343029(A277022(n))`
-/

namespace A373606.P17520583903704900569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343029 (A277022 n).toNat

end

end A373606.P17520583903704900569

namespace A373606

/-- `A343029(A277022(n))` -/
def P17520583903704900569.Spec : Prop :=
  ∀ n, P17520583903704900569.a n = A373606 n

end A373606

/-! ## A373606.P10618508036706671089

`A373592(A276086(n))`
-/

namespace A373606.P10618508036706671089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373592 (A276086 n).toNat

end

end A373606.P10618508036706671089

namespace A373606

/-- `A373592(A276086(n))` -/
def P10618508036706671089.Spec : Prop :=
  ∀ n, P10618508036706671089.a n = A373606 n

end A373606

/-! ## A373606.P10471270528434252048

`A257991(A276086(n))`
-/

namespace A373606.P10471270528434252048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257991 (A276086 n).toNat

end

end A373606.P10471270528434252048

namespace A373606

/-- `A257991(A276086(n))` -/
def P10471270528434252048.Spec : Prop :=
  ∀ n, P10471270528434252048.a n = A373606 n

end A373606

/-! ## A373606.P16069374281904418866

`A087436(A348949(n))`
-/

namespace A373606.P16069374281904418866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087436 (A348949 n).toNat

end

end A373606.P16069374281904418866

namespace A373606

/-- `A087436(A348949(n))` -/
def P16069374281904418866.Spec : Prop :=
  ∀ n, P16069374281904418866.a n = A373606 n

end A373606

/-!
# A373607: Sum of the odd-indexed digits in the primorial base representation (A049345) of n.

The programs for A373607, the canonical program `A373607.P9808312703453020639` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373607 has offset 0).

The definition of A373607 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A276150, A373606, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A373607.P9808312703453020639

`A276150(n)-A373606(n)`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A373607

/-- `A276150(n)-A373606(n)` -/
def P9808312703453020639.Spec : Prop :=
  ∀ n, P9808312703453020639.a n = A373607 n

theorem P9808312703453020639.correct : P9808312703453020639.Spec := by
  intro n
  simp only [A373607]

end A373607

/-! ## A373607.P9439293972431918096

`A373606(n)-A373605(n)`
-/

namespace A373607.P9439293972431918096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373606 n - A373605 n

end

end A373607.P9439293972431918096

namespace A373607

/-- `A373606(n)-A373605(n)` -/
def P9439293972431918096.Spec : Prop :=
  ∀ n, P9439293972431918096.a n = A373607 n

end A373607

/-! ## A373607.P10224439069817383891

`A328630(A328626(n))-A373606(n)`
-/

namespace A373607.P10224439069817383891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328630 (A328626 n).toNat - A373606 n

end

end A373607.P10224439069817383891

namespace A373607

/-- `A328630(A328626(n))-A373606(n)` -/
def P10224439069817383891.Spec : Prop :=
  ∀ n, P10224439069817383891.a n = A373607 n

end A373607

/-! ## A373607.P10193096085882218332

`∑{digits}[A049345(n), #]-A373606(n)`
-/

namespace A373607.P10193096085882218332
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049345 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum : ℕ) : ℤ) - A373606 n

end

end A373607.P10193096085882218332

namespace A373607

/-- `∑{digits}[A049345(n), #]-A373606(n)` -/
def P10193096085882218332.Spec : Prop :=
  ∀ n, P10193096085882218332.a n = A373607 n

end A373607

/-! ## A373607.P1478581596677326689

`A056239(A328835(n))-A373606(n)`
-/

namespace A373607.P1478581596677326689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056239 (A328835 n).toNat - A373606 n

end

end A373607.P1478581596677326689

namespace A373607

/-- `A056239(A328835(n))-A373606(n)` -/
def P1478581596677326689.Spec : Prop :=
  ∀ n, P1478581596677326689.a n = A373607 n

end A373607

/-! ## A373607.P11817754148879697217

`A341513(n)%A175426(A341513(n+3))-A373606(n)`
-/

namespace A373607.P11817754148879697217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A341513 n) (A175426 (A341513 (n + 3)).toNat) - A373606 n

end

end A373607.P11817754148879697217

namespace A373607

/-- `A341513(n)%A175426(A341513(n+3))-A373606(n)` -/
def P11817754148879697217.Spec : Prop :=
  ∀ n, P11817754148879697217.a n = A373607 n

end A373607

/-! ## A373607.P15838076944720357875

`A373606(A276154(n))`
-/

namespace A373607.P15838076944720357875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373606 (A276154 n).toNat

end

end A373607.P15838076944720357875

namespace A373607

/-- `A373606(A276154(n))` -/
def P15838076944720357875.Spec : Prop :=
  ∀ n, P15838076944720357875.a n = A373607 n

end A373607

/-! ## A373607.P6580124828991980169

`A343030(A277022(n))`
-/

namespace A373607.P6580124828991980169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343030 (A277022 n).toNat

end

end A373607.P6580124828991980169

namespace A373607

/-- `A343030(A277022(n))` -/
def P6580124828991980169.Spec : Prop :=
  ∀ n, P6580124828991980169.a n = A373607 n

end A373607

/-! ## A373607.P7118728812384865596

`A257992(A276086(n))`
-/

namespace A373607.P7118728812384865596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257992 (A276086 n).toNat

end

end A373607.P7118728812384865596

namespace A373607

/-- `A257992(A276086(n))` -/
def P7118728812384865596.Spec : Prop :=
  ∀ n, P7118728812384865596.a n = A373607 n

end A373607

/-!
# A373609: List of repeated terms in A351903.

The programs for A373609, there is no canonical definition to state claims against.
-/

/-! ## A373609.P10980652764784528062

`filter[A279102(n+2), A267142(#)]`
-/

namespace A373609.P10980652764784528062
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279102 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267142 (f1 j).toNat = 1) n)

end

end A373609.P10980652764784528062

/-! ## A373609.P5781523663531283459

`∩[A245094(n), A279102(n+1)]`
-/

namespace A373609.P5781523663531283459
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245094 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279102 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A373609.P5781523663531283459

/-!
# A373614: a(n) = Fibonacci(n)^2 * Catalan(n).

The programs for A373614, the canonical program `A373614.P4665718954882026582` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373614 has offset 0).

The definition of A373614 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000045(n)²*A000108(n)` (program `A373614.P4665718954882026582`, by `A373614.P4665718954882026582.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A373614.P13726783927910491980

`A007598(n)*A000108(n)`
-/

namespace A373614.P13726783927910491980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007598 n * A000108 n

end

end A373614.P13726783927910491980

namespace A373614

/-- `A007598(n)*A000108(n)` -/
def P13726783927910491980.Spec : Prop :=
  ∀ n, P13726783927910491980.a n = A373614 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P13726783927910491980.correct : P13726783927910491980.Spec := by
  sequence_tactic Tactics.offset_window_closers [A373614] [A373614.P13726783927910491980.a, A373614.P4665718954882026582.a] []

end A373614

/-! ## A373614.P4665718954882026582

`A000045(n)²*A000108(n)`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A373614

/-- `A000045(n)²*A000108(n)` -/
def P4665718954882026582.Spec : Prop :=
  ∀ n, P4665718954882026582.a n = A373614 n

theorem P4665718954882026582.correct : P4665718954882026582.Spec := by
  intro n
  simp only [A373614]

end A373614

/-! ## A373614.P2342017578544785847

`C(2*n, n)/(n+1)*A000045(n)²`
-/

namespace A373614.P2342017578544785847
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (2 * n) n : ℚ) / (n + 1 : ℚ) * (A000045 n ^ 2 : ℚ)

end

end A373614.P2342017578544785847

namespace A373614

/-- `C(2*n, n)/(n+1)*A000045(n)²` -/
def P2342017578544785847.Spec : Prop :=
  ∀ n, P2342017578544785847.a n = (A373614 n : ℚ)

end A373614

/-! ## A373614.P17582104098939166720

`C(2*n, n)/(n+1)*A333378(n)²`
-/

namespace A373614.P17582104098939166720
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (2 * n) n : ℚ) / (n + 1 : ℚ) * (A333378 n ^ 2 : ℚ)

end

end A373614.P17582104098939166720

namespace A373614

/-- `C(2*n, n)/(n+1)*A333378(n)²` -/
def P17582104098939166720.Spec : Prop :=
  ∀ n, P17582104098939166720.a n = (A373614 n : ℚ)

end A373614

/-! ## A373614.P1499541382298857575

`C(2*n, n)/(n+1)*A212804(n+1)²`
-/

namespace A373614.P1499541382298857575
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (2 * n) n : ℚ) / (n + 1 : ℚ) * (A212804 (n + 1) ^ 2 : ℚ)

end

end A373614.P1499541382298857575

namespace A373614

/-- `C(2*n, n)/(n+1)*A212804(n+1)²` -/
def P1499541382298857575.Spec : Prop :=
  ∀ n, P1499541382298857575.a n = (A373614 n : ℚ)

end A373614

/-! ## A373614.P56359717636452135

`C(2*n, n)/(n+1)*(A157726(n)-3)²`
-/

namespace A373614.P56359717636452135
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (2 * n) n : ℚ) / (n + 1 : ℚ) * ((A157726 n - 3) ^ 2 : ℚ)

end

end A373614.P56359717636452135

namespace A373614

/-- `C(2*n, n)/(n+1)*(A157726(n)-3)²` -/
def P56359717636452135.Spec : Prop :=
  ∀ n, P56359717636452135.a n = (A373614 n : ℚ)

end A373614

/-! ## A373614.P17978728537545354885

`A236191(n)²*∑{#}[floor(n/2), ((n-2*#+1)*C(n, n-#)/(n-#+1))²]`
-/

namespace A373614.P17978728537545354885
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A236191 n ^ 2 : ℚ) * (∑ k ∈ Finset.range (f1 n + 1).toNat, ((((n : ℤ) - (2 * k : ℤ) + 1) * (Nat.choose n ((n : ℤ) - (k : ℤ)).toNat : ℤ) : ℚ) / ((n : ℤ) - (k : ℤ) + 1 : ℚ)) ^ 2)

end

end A373614.P17978728537545354885

namespace A373614

/-- `A236191(n)²*∑{#}[floor(n/2), ((n-2*#+1)*C(n, n-#)/(n-#+1))²]` -/
def P17978728537545354885.Spec : Prop :=
  ∀ n, P17978728537545354885.a n = (A373614 n : ℚ)

end A373614

/-! ## A373614.P3349215786326968336

`A236191(n)²*A000108(n)`
-/

namespace A373614.P3349215786326968336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236191 n ^ 2 * A000108 n

end

end A373614.P3349215786326968336

namespace A373614

/-- `A236191(n)²*A000108(n)` -/
def P3349215786326968336.Spec : Prop :=
  ∀ n, P3349215786326968336.a n = A373614 n

end A373614

/-! ## A373614.P15638221200462383626

`abs(A000045(n)²*A168491(n))`
-/

namespace A373614.P15638221200462383626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A000045 n ^ 2 * A168491 n|

end

end A373614.P15638221200462383626

namespace A373614

/-- `abs(A000045(n)²*A168491(n))` -/
def P15638221200462383626.Spec : Prop :=
  ∀ n, P15638221200462383626.a n = A373614 n

end A373614

/-! ## A373614.P11896121455653814815

`A000045(n)²*Δ[A155587(n)]`
-/

namespace A373614.P11896121455653814815
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155587 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n ^ 2 * (f1 (n + 1) - f1 n)

end

end A373614.P11896121455653814815

namespace A373614

/-- `A000045(n)²*Δ[A155587(n)]` -/
def P11896121455653814815.Spec : Prop :=
  ∀ n, P11896121455653814815.a n = A373614 n

end A373614

/-! ## A373614.P16204151517787754991

`A212804(n+1)²*A126120(2*n)`
-/

namespace A373614.P16204151517787754991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 (n + 1) ^ 2 * A126120 (2 * n)

end

end A373614.P16204151517787754991

namespace A373614

/-- `A212804(n+1)²*A126120(2*n)` -/
def P16204151517787754991.Spec : Prop :=
  ∀ n, P16204151517787754991.a n = A373614 n

end A373614

/-! ## A373614.P8400438819227339112

`A103609(2*n)²*A126120(2*n)`
-/

namespace A373614.P8400438819227339112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103609 (2 * n) ^ 2 * A126120 (2 * n)

end

end A373614.P8400438819227339112

namespace A373614

/-- `A103609(2*n)²*A126120(2*n)` -/
def P8400438819227339112.Spec : Prop :=
  ∀ n, P8400438819227339112.a n = A373614 n

end A373614

/-! ## A373614.P8529271487059727593

`A007598(n)*A008313(n²)`
-/

namespace A373614.P8529271487059727593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007598 n * A008313 (n ^ 2)

end

end A373614.P8529271487059727593

namespace A373614

/-- `A007598(n)*A008313(n²)` -/
def P8529271487059727593.Spec : Prop :=
  ∀ n, P8529271487059727593.a n = A373614 n

end A373614

/-!
# A373619: Expansion of e.g.f. exp(x / (1 - x^2)^(3/2)).

The programs for A373619, there is no canonical definition to state claims against.
-/

/-! ## A373619.P7316467404466335319

`A012150(n)+A004526(A373620(n))`
-/

namespace A373619.P7316467404466335319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012150 n + A004526 (A373620 n).toNat

end

end A373619.P7316467404466335319

/-! ## A373619.P16057561838460244148

`A260672(A103295(n)^4)`
-/

namespace A373619.P16057561838460244148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260672 (A103295 n ^ 4).toNat

end

end A373619.P16057561838460244148

/-!
# A373620: Expansion of e.g.f. exp(x / (1 - x^2)^2).

The programs for A373620, there is no canonical definition to state claims against.
-/

/-! ## A373620.P16368490055113891885

`A139642(A134168(n))`
-/

namespace A373620.P16368490055113891885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139642 (A134168 n).toNat

end

end A373620.P16368490055113891885

/-! ## A373620.P7397005177049430199

`A333780(A362472(n))`
-/

namespace A373620.P7397005177049430199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333780 (A362472 n).toNat

end

end A373620.P7397005177049430199

/-!
# A373621: Expansion of 1 / ( (1 - 25*x^5) * (1 - x/(1 - 25*x^5)^(1/5)) ).

The programs for A373621, there is no canonical definition to state claims against.
-/

/-! ## A373621.P7219916837104613401

`(5*n+1)^floor(n/5)^(n+3)`
-/

namespace A373621.P7219916837104613401
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (5 * n + 1 : ℚ) ^ (⌊(n : ℚ) / 5⌋ ^ (n + 3) : ℤ)

end

end A373621.P7219916837104613401

/-! ## A373621.P18299876372493474625

`A016861(n%A054962(n))`
-/

namespace A373621.P18299876372493474625
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016861 (Int.tmod (n : ℤ) (A054962 n)).toNat

end

end A373621.P18299876372493474625

/-! ## A373621.P8636170061467867303

`gcd(A010815(A006067(n+1)), A301678(n))`
-/

namespace A373621.P8636170061467867303
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A010815 (A006067 (n + 1)).toNat) (A301678 n)

end

end A373621.P8636170061467867303

/-!
# A373622: a(n) = A000032(n)*A000045(n)*A000108(n).

The programs for A373622, the canonical program `A373622.P5649308913863551623` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373622 has offset 0).

The definition of A373622 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000032(n)*A000045(n)*A000108(n)` (program `A373622.P5649308913863551623`, by `A373622.P5649308913863551623.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A373622.P5649308913863551623

`A000032(n)*A000045(n)*A000108(n)`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A373622

/-- `A000032(n)*A000045(n)*A000108(n)` -/
def P5649308913863551623.Spec : Prop :=
  ∀ n, P5649308913863551623.a n = A373622 n

theorem P5649308913863551623.correct : P5649308913863551623.Spec := by
  intro n
  simp only [A373622]

end A373622

/-! ## A373622.P10291939626441435455

`C(2*n, n)/(n+1)*A001906(n)`
-/

namespace A373622.P10291939626441435455
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (2 * n) n : ℚ) / (n + 1 : ℚ) * (A001906 n : ℚ)

end

end A373622.P10291939626441435455

namespace A373622

/-- `C(2*n, n)/(n+1)*A001906(n)` -/
def P10291939626441435455.Spec : Prop :=
  ∀ n, P10291939626441435455.a n = (A373622 n : ℚ)

end A373622

/-! ## A373622.P5511741438796645505

`C(2*n, n)/(n+1)*sqrt(A049684(n))`
-/

namespace A373622.P5511741438796645505
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((Nat.choose (2 * n) n : ℚ) / (n + 1 : ℚ) : ℝ) * Real.sqrt (A049684 n : ℝ)

end

end A373622.P5511741438796645505

namespace A373622

/-- `C(2*n, n)/(n+1)*sqrt(A049684(n))` -/
def P5511741438796645505.Spec : Prop :=
  ∀ n, P5511741438796645505.a n = (A373622 n : ℝ)

end A373622

/-! ## A373622.P4685570768066341338

`C(2*n, n)/(n+1)*A000045(2*n)`
-/

namespace A373622.P4685570768066341338
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (2 * n) n : ℚ) / (n + 1 : ℚ) * (A000045 (2 * n) : ℚ)

end

end A373622.P4685570768066341338

namespace A373622

/-- `C(2*n, n)/(n+1)*A000045(2*n)` -/
def P4685570768066341338.Spec : Prop :=
  ∀ n, P4685570768066341338.a n = (A373622 n : ℚ)

end A373622

/-! ## A373622.P15676136855083720943

`∑{#}[n-1, C(2*n-1-#, #)]*A000108(n)`
-/

namespace A373622.P15676136855083720943
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose ((2 * n : ℤ) - 1 - (k : ℤ)).toNat k : ℕ) : ℤ) * A000108 n

end

end A373622.P15676136855083720943

namespace A373622

/-- `∑{#}[n-1, C(2*n-1-#, #)]*A000108(n)` -/
def P15676136855083720943.Spec : Prop :=
  ∀ n, P15676136855083720943.a n = A373622 n

end A373622

/-! ## A373622.P6140155822382639884

`A000108(n)*A001906(n)`
-/

namespace A373622.P6140155822382639884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000108 n * A001906 n

end

end A373622.P6140155822382639884

namespace A373622

/-- `A000108(n)*A001906(n)` -/
def P6140155822382639884.Spec : Prop :=
  ∀ n, P6140155822382639884.a n = A373622 n

end A373622

/-! ## A373622.P6035772020021682246

`abs(A168491(n))*A001906(n)`
-/

namespace A373622.P6035772020021682246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A168491 n| * A001906 n

end

end A373622.P6035772020021682246

namespace A373622

/-- `abs(A168491(n))*A001906(n)` -/
def P6035772020021682246.Spec : Prop :=
  ∀ n, P6035772020021682246.a n = A373622 n

end A373622

/-! ## A373622.P13707353686988696360

`Δ[A001519(n)]*A000108(n)`
-/

namespace A373622.P13707353686988696360
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001519 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A000108 n

end

end A373622.P13707353686988696360

namespace A373622

/-- `Δ[A001519(n)]*A000108(n)` -/
def P13707353686988696360.Spec : Prop :=
  ∀ n, P13707353686988696360.a n = A373622 n

end A373622

/-! ## A373622.P6489020823294959205

`record[A000045(n)*A126120(n)]`
-/

namespace A373622.P6489020823294959205
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n * A126120 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A373622.P6489020823294959205

namespace A373622

/-- `record[A000045(n)*A126120(n)]` -/
def P6489020823294959205.Spec : Prop :=
  ∀ n, P6489020823294959205.a n = A373622 n

end A373622

/-! ## A373622.P1989105746390368648

`(A055588(n)-1)*A000108(n)`
-/

namespace A373622.P1989105746390368648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A055588 n - 1) * A000108 n

end

end A373622.P1989105746390368648

namespace A373622

/-- `(A055588(n)-1)*A000108(n)` -/
def P1989105746390368648.Spec : Prop :=
  ∀ n, P1989105746390368648.a n = A373622 n

end A373622

/-! ## A373622.P7121949511715964547

`A000045(2*n)*A000108(n)`
-/

namespace A373622.P7121949511715964547
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (2 * n) * A000108 n

end

end A373622.P7121949511715964547

namespace A373622

/-- `A000045(2*n)*A000108(n)` -/
def P7121949511715964547.Spec : Prop :=
  ∀ n, P7121949511715964547.a n = A373622 n

end A373622

/-! ## A373622.P2079541350416781357

`A000108(n)*A005013(2*n)`
-/

namespace A373622.P2079541350416781357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000108 n * A005013 (2 * n)

end

end A373622.P2079541350416781357

namespace A373622

/-- `A000108(n)*A005013(2*n)` -/
def P2079541350416781357.Spec : Prop :=
  ∀ n, P2079541350416781357.a n = A373622 n

end A373622

/-! ## A373622.P17353479438314695046

`abs(A236191(2*n))*A000108(n)`
-/

namespace A373622.P17353479438314695046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A236191 (2 * n)| * A000108 n

end

end A373622.P17353479438314695046

namespace A373622

/-- `abs(A236191(2*n))*A000108(n)` -/
def P17353479438314695046.Spec : Prop :=
  ∀ n, P17353479438314695046.a n = A373622 n

end A373622

/-! ## A373622.P7708520501414329683

`A000045(2*n)*A120588(n+1)`
-/

namespace A373622.P7708520501414329683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (2 * n) * A120588 (n + 1)

end

end A373622.P7708520501414329683

namespace A373622

/-- `A000045(2*n)*A120588(n+1)` -/
def P7708520501414329683.Spec : Prop :=
  ∀ n, P7708520501414329683.a n = A373622 n

end A373622

/-! ## A373622.P5395287195576850832

`A000108(n)*A212804(2*n+1)`
-/

namespace A373622.P5395287195576850832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000108 n * A212804 (2 * n + 1)

end

end A373622.P5395287195576850832

namespace A373622

/-- `A000108(n)*A212804(2*n+1)` -/
def P5395287195576850832.Spec : Prop :=
  ∀ n, P5395287195576850832.a n = A373622 n

end A373622

/-! ## A373622.P10690369566548366693

`A000045(2*n)*A028303(2*n)`
-/

namespace A373622.P10690369566548366693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (2 * n) * A028303 (2 * n)

end

end A373622.P10690369566548366693

namespace A373622

/-- `A000045(2*n)*A028303(2*n)` -/
def P10690369566548366693.Spec : Prop :=
  ∀ n, P10690369566548366693.a n = A373622 n

end A373622

/-! ## A373622.P15276300668230881310

`A000045(2*n)*A028304(2*n)`
-/

namespace A373622.P15276300668230881310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (2 * n) * A028304 (2 * n)

end

end A373622.P15276300668230881310

namespace A373622

/-- `A000045(2*n)*A028304(2*n)` -/
def P15276300668230881310.Spec : Prop :=
  ∀ n, P15276300668230881310.a n = A373622 n

end A373622

/-! ## A373622.P8312881382986866920

`A000045(2*n)*A057977(2*n)`
-/

namespace A373622.P8312881382986866920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (2 * n) * A057977 (2 * n)

end

end A373622.P8312881382986866920

namespace A373622

/-- `A000045(2*n)*A057977(2*n)` -/
def P8312881382986866920.Spec : Prop :=
  ∀ n, P8312881382986866920.a n = A373622 n

end A373622

/-! ## A373622.P17976552991440881398

`A000045(2*n)*A126120(2*n)`
-/

namespace A373622.P17976552991440881398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (2 * n) * A126120 (2 * n)

end

end A373622.P17976552991440881398

namespace A373622

/-- `A000045(2*n)*A126120(2*n)` -/
def P17976552991440881398.Spec : Prop :=
  ∀ n, P17976552991440881398.a n = A373622 n

end A373622

/-! ## A373622.P10895982409627952706

`A000045(2*n)*A126324(2*n)`
-/

namespace A373622.P10895982409627952706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (2 * n) * A126324 (2 * n)

end

end A373622.P10895982409627952706

namespace A373622

/-- `A000045(2*n)*A126324(2*n)` -/
def P10895982409627952706.Spec : Prop :=
  ∀ n, P10895982409627952706.a n = A373622 n

end A373622

/-!
# A373625: Sum of all entries in character table of the hyperoctahedral group B_n.

The programs for A373625, there is no canonical definition to state claims against.
-/

/-! ## A373625.P10803991920320781744

`A061017(∑[A020639(n+1)]*A149068(n))`
-/

namespace A373625.P10803991920320781744
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061017 ((∑ j ∈ Finset.range (n + 1), f1 j) * A149068 n).toNat

end

end A373625.P10803991920320781744

/-! ## A373625.P11930827395743759015

`A113463(A067128(2*(n+2)))-A095684(2*n+3)`
-/

namespace A373625.P11930827395743759015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113463 (A067128 (2 * (n + 2))).toNat - A095684 (2 * n + 3)

end

end A373625.P11930827395743759015

/-!
# A373627: Expansion of 1 / ( (1 - 8*x^4) * (1 - x/(1 - 8*x^4)^(1/4)) ).

The programs for A373627, there is no canonical definition to state claims against.
-/

/-! ## A373627.P12564856015149652672

`∑[A365437(n)*A341602(A212807(2*(n+2))+1)]*n+1`
-/

namespace A373627.P12564856015149652672
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365437 n * A341602 (A212807 (2 * (n + 2)) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * (n : ℤ) + 1

end

end A373627.P12564856015149652672

/-!
# A373628: Triangle read by rows: T(n,k) is the number of occurrences of the periodic substring (0011)^k in the periodic string (000111)^n.

The programs for A373628, there is no canonical definition to state claims against.
-/

/-! ## A373628.P1221272548998982752

`A000027(C(A080292(n), A084938(n)))`
-/

namespace A373628.P1221272548998982752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (Nat.choose (A080292 n).toNat (A084938 n).toNat)

end

end A373628.P1221272548998982752

/-! ## A373628.P11467030880474722067

`A065639(C(A080292(n), A084938(n)))`
-/

namespace A373628.P11467030880474722067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065639 (Nat.choose (A080292 n).toNat (A084938 n).toNat)

end

end A373628.P11467030880474722067

/-!
# A373629: a(n) = sum of all numbers whose binary expansion is n bits long, starts and ends with a 1 bit, and contains no 00 bit pairs.

The programs for A373629, the canonical program `A373629.P12414916286381927164` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373629 has offset 1).

The definition of A373629 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A373629.P17098654743071681217

`ogf(1/(1-3x-3x^2+6x^3+4x^4))`
-/

namespace A373629.P17098654743071681217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -3, -3, 6, 4] n

end

end A373629.P17098654743071681217

namespace A373629

/-- `ogf(1/(1-3x-3x^2+6x^3+4x^4))` -/
def P17098654743071681217.Spec : Prop :=
  ∀ n, P17098654743071681217.a n = A373629 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P17098654743071681217.correct : P17098654743071681217.Spec := by
  sequence_tactic Tactics.generating_function [A373629] [A373629.P17098654743071681217.a, A373629.P12414916286381927164.a] [] {numerator := [1], denominator := [1, -3, -3, 6, 4], expansion := "program", seeds := 4, shifts := [1, 2, 3, 4], features := []}

end A373629

/-! ## A373629.P12414916286381927164

`3*a(n-1)+3*a(n-2)-6*a(n-3)-4*a(n-4)` with `a(0)=1, a(1)=3, a(2)=12, a(3)=39`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A373629

/-- `3*a(n-1)+3*a(n-2)-6*a(n-3)-4*a(n-4)` -/
def P12414916286381927164.Spec : Prop :=
  ∀ n, P12414916286381927164.a n = A373629 (n + 1)

theorem P12414916286381927164.correct : P12414916286381927164.Spec := by
  intro n
  simp only [A373629, Nat.add_sub_cancel]

end A373629

/-! ## A373629.P13289365911886958237

`a(n-1)+a(n-2)+A000045(n+1)*2^n` with `a(0)=1, a(1)=3`
-/

namespace A373629.P13289365911886958237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  a (n - 1) + a (n - 2) + A000045 (n + 1) * (2 ^ n : ℤ)

end

end A373629.P13289365911886958237

namespace A373629

/-- `a(n-1)+a(n-2)+A000045(n+1)*2^n` -/
def P13289365911886958237.Spec : Prop :=
  ∀ n, P13289365911886958237.a n = A373629 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13289365911886958237.correct : P13289365911886958237.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A373629] [A373629.P13289365911886958237.a, A373629.P12414916286381927164.a] [A000045, A000045.P1633355882836688186.a]

end A373629

/-! ## A373629.P11445656228219903739

`∑{#}[A000045(n+3)-1-A000045(n+2), A247648(#+A000045(n+2))]`
-/

namespace A373629.P11445656228219903739
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 3) - 1 - A000045 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, A247648 ((k : ℤ) + A000045 (n + 2)).toNat

end

end A373629.P11445656228219903739

namespace A373629

/-- `∑{#}[A000045(n+3)-1-A000045(n+2), A247648(#+A000045(n+2))]` -/
def P11445656228219903739.Spec : Prop :=
  ∀ n, P11445656228219903739.a n = A373629 (n + 1)

end A373629

/-!
# A373630: a(n) is the n-th semiprime after the n-th prime.

The programs for A373630, the canonical program `A373630.P3373974476114109022` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373630 has offset 1).

The definition of A373630 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A001358, A072000, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A373630.P3373974476114109022

`A001358(n+1+A072000(A000040(n+1)))`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A373630

/-- `A001358(n+1+A072000(A000040(n+1)))` -/
def P3373974476114109022.Spec : Prop :=
  ∀ n, P3373974476114109022.a n = A373630 (n + 1)

theorem P3373974476114109022.correct : P3373974476114109022.Spec := by
  intro n
  simp only [A373630, Nat.add_sub_cancel]

end A373630

/-! ## A373630.P1263889996017737836

`A001358(A111457(n+1)+n+1)`
-/

namespace A373630.P1263889996017737836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001358 (A111457 (n + 1) + (n + 1 : ℤ)).toNat

end

end A373630.P1263889996017737836

namespace A373630

/-- `A001358(A111457(n+1)+n+1)` -/
def P1263889996017737836.Spec : Prop :=
  ∀ n, P1263889996017737836.a n = A373630 (n + 1)

end A373630

/-!
# A373631: Least prime p that for some integer k there exist at least n positive primes of the form q!-p for n consecutive integers q belonging to {k,k+1,k+2,...,k+n-1}.

The programs for A373631, there is no canonical definition to state claims against.
-/

/-! ## A373631.P5195915427414330712

`p?[A297789(n+3)]`
-/

namespace A373631.P5195915427414330712
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297789 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A373631.P5195915427414330712

/-!
# A373632: Number of (binary) heaps where n is the sum of their length and the size of the element set [k].

The programs for A373632, there is no canonical definition to state claims against.
-/

/-! ## A373632.P14905770595356769164

`∑{#}[floor(n/2), A373451(C(n-#+1, 2)+#)]`
-/

namespace A373632.P14905770595356769164
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, A373451 (Nat.choose ((n : ℤ) - (k : ℤ) + 1).toNat 2 + k)

end

end A373632.P14905770595356769164

/-! ## A373632.P15699618578702838676

`A051889(A370316(n))`
-/

namespace A373632.P15699618578702838676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051889 (A370316 n).toNat

end

end A373632.P15699618578702838676

/-! ## A373632.P7871315829185599840

`A060016(C(∑[A333497(n)], 2)+2)`
-/

namespace A373632.P7871315829185599840
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333497 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060016 (Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j).toNat 2 + 2)

end

end A373632.P7871315829185599840

/-! ## A373632.P16332656616378160998

`A121900(A165773(2^(n-1)-a(n-1)))` with `a(0)=1, a(1)=0`
-/

namespace A373632.P16332656616378160998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  A121900 (A165773 (SequenceMachineLib.roundAway ((2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) - (a (n - 1) : ℚ))).toNat).toNat

end

end A373632.P16332656616378160998

/-!
# A373636: Number of free n-celled (planar) polyhexes to which two inequivalent cells can be adjoined such that the two resulting free (n+1)-celled polyhexes are identical.

The programs for A373636, there is no canonical definition to state claims against.
-/

/-! ## A373636.P2652689013853242274

`A095370(a(n-3)+1)*(n+1)` with `a(0)=0, a(1)=0, a(2)=0, a(3)=1, a(4)=1`
-/

namespace A373636.P2652689013853242274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 0, 1, 1] fun n a =>
  A095370 (a (n - 3) + 1).toNat * (n + 1 : ℤ)

end

end A373636.P2652689013853242274

/-! ## A373636.P9738784360346902567

`A398528(1+a(n-3))*(n+1)` with `a(0)=0, a(1)=0, a(2)=0, a(3)=1, a(4)=1`
-/

namespace A373636.P9738784360346902567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 0, 1, 1] fun n a =>
  A398528 (1 + a (n - 3)).toNat * (n + 1 : ℤ)

end

end A373636.P9738784360346902567

/-! ## A373636.P12193353610775885316

`A041792(n)%A035054(n)`
-/

namespace A373636.P12193353610775885316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A041792 n) (A035054 n)

end

end A373636.P12193353610775885316

/-! ## A373636.P7018060629404872471

`and(A026564(n), A131090(n))`
-/

namespace A373636.P7018060629404872471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A026564 n) (A131090 n)

end

end A373636.P7018060629404872471

/-! ## A373636.P12544134683575938737

`and(A041293(n), A376884(n))`
-/

namespace A373636.P12544134683575938737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A041293 n) (A376884 n)

end

end A373636.P12544134683575938737

/-!
# A373638: a(n) = Sum_{k=0..floor(n/2)} binomial(3*n-5*k,k).

The programs for A373638, the canonical program `A373638.P6137951355291997308` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373638 has offset 0).

The definition of A373638 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/2), C(3*n-5*#, #)]` (program `A373638.P6137951355291997308`, by `A373638.P6137951355291997308.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A373638.P4766831304121002445

`ogf((1-2x^2+x^4)/(1-x-3x^2+3x^4-x^6))`
-/

namespace A373638.P4766831304121002445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -2, 0, 1] [1, -1, -3, 0, 3, 0, -1] n

end

end A373638.P4766831304121002445

namespace A373638

/-- `ogf((1-2x^2+x^4)/(1-x-3x^2+3x^4-x^6))` -/
def P4766831304121002445.Spec : Prop :=
  ∀ n, P4766831304121002445.a n = A373638 n

end A373638

/-! ## A373638.P9380321383657144857

`a(n-1)+3*a(n-2)-3*a(n-4)+a(n-6)` with `a(0)=1, a(1)=1, a(2)=2, a(3)=5, a(4)=9, a(5)=21`
-/

namespace A373638.P9380321383657144857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2, 5, 9, 21] fun n a =>
  a (n - 1) + 3 * a (n - 2) - 3 * a (n - 4) + a (n - 6)

end

end A373638.P9380321383657144857

namespace A373638

/-- `a(n-1)+3*a(n-2)-3*a(n-4)+a(n-6)` -/
def P9380321383657144857.Spec : Prop :=
  ∀ n, P9380321383657144857.a n = A373638 n

end A373638

/-! ## A373638.P6137951355291997308

`∑{#}[floor(n/2), C(3*n-5*#, #)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A373638

/-- `∑{#}[floor(n/2), C(3*n-5*#, #)]` -/
def P6137951355291997308.Spec : Prop :=
  ∀ n, (P6137951355291997308.a n : ℤ) = A373638 n

theorem P6137951355291997308.correct : P6137951355291997308.Spec := by
  intro n
  simp only [A373638]

end A373638

/-! ## A373638.P15269918741969194541

`A005708(3*n)`
-/

namespace A373638.P15269918741969194541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005708 (3 * n)

end

end A373638.P15269918741969194541

namespace A373638

/-- `A005708(3*n)` -/
def P15269918741969194541.Spec : Prop :=
  ∀ n, P15269918741969194541.a n = A373638 n

end A373638

/-! ## A373638.P5544405333504828611

`A017900(3*(n+2))`
-/

namespace A373638.P5544405333504828611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017900 (3 * (n + 2))

end

end A373638.P5544405333504828611

namespace A373638

/-- `A017900(3*(n+2))` -/
def P5544405333504828611.Spec : Prop :=
  ∀ n, P5544405333504828611.a n = A373638 n

end A373638

/-!
# A373639: a(n) = Sum_{k=0..floor(n/3)} binomial(2*n-5*k,k).

The programs for A373639, the canonical program `A373639.P7294184528881489772` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373639 has offset 0).

The definition of A373639 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/3), C(2*n-5*#, #)]` (program `A373639.P7294184528881489772`, by `A373639.P7294184528881489772.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A373639.P4901636525260886559

`ogf((1-x^3)/(1-x-2x^3+x^6))`
-/

namespace A373639.P4901636525260886559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 0, -1] [1, -1, 0, -2, 0, 0, 1] n

end

end A373639.P4901636525260886559

namespace A373639

/-- `ogf((1-x^3)/(1-x-2x^3+x^6))` -/
def P4901636525260886559.Spec : Prop :=
  ∀ n, P4901636525260886559.a n = A373639 n

end A373639

/-! ## A373639.P5479053953122826303

`a(n-1)+2*a(n-3)-a(n-6)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=2, a(4)=4, a(5)=6`
-/

namespace A373639.P5479053953122826303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1, 2, 4, 6] fun n a =>
  a (n - 1) + 2 * a (n - 3) - a (n - 6)

end

end A373639.P5479053953122826303

namespace A373639

/-- `a(n-1)+2*a(n-3)-a(n-6)` -/
def P5479053953122826303.Spec : Prop :=
  ∀ n, P5479053953122826303.a n = A373639 n

end A373639

/-! ## A373639.P7294184528881489772

`∑{#}[floor(n/3), C(2*n-5*#, #)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A373639

/-- `∑{#}[floor(n/3), C(2*n-5*#, #)]` -/
def P7294184528881489772.Spec : Prop :=
  ∀ n, (P7294184528881489772.a n : ℤ) = A373639 n

theorem P7294184528881489772.correct : P7294184528881489772.Spec := by
  intro n
  simp only [A373639]

end A373639

/-! ## A373639.P1172692534942240752

`A005708(2*n)`
-/

namespace A373639.P1172692534942240752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005708 (2 * n)

end

end A373639.P1172692534942240752

namespace A373639

/-- `A005708(2*n)` -/
def P1172692534942240752.Spec : Prop :=
  ∀ n, P1172692534942240752.a n = A373639 n

end A373639

/-! ## A373639.P6787661329409227502

`A017900(2*(n+3))`
-/

namespace A373639.P6787661329409227502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017900 (2 * (n + 3))

end

end A373639.P6787661329409227502

namespace A373639

/-- `A017900(2*(n+3))` -/
def P6787661329409227502.Spec : Prop :=
  ∀ n, P6787661329409227502.a n = A373639 n

end A373639

/-! ## A373639.P9191768095082425734

`sqrt(A224812(4*n))`
-/

namespace A373639.P9191768095082425734
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A224812 (4 * n) : ℝ)

end

end A373639.P9191768095082425734

namespace A373639

/-- `sqrt(A224812(4*n))` -/
def P9191768095082425734.Spec : Prop :=
  ∀ n, P9191768095082425734.a n = (A373639 n : ℝ)

end A373639

/-! ## A373639.P12445032232066622372

`A193518(A299017(n+2))`
-/

namespace A373639.P12445032232066622372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193518 (A299017 (n + 2)).toNat

end

end A373639.P12445032232066622372

namespace A373639

/-- `A193518(A299017(n+2))` -/
def P12445032232066622372.Spec : Prop :=
  ∀ n, P12445032232066622372.a n = A373639 n

end A373639

/-!
# A373640: a(n) = Sum_{k=0..floor(n/3)} binomial(3*n-8*k,k).

The programs for A373640, the canonical program `A373640.P606149100753672950` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373640 has offset 0).

The definition of A373640 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/3), C(3*n-8*#, #)]` (program `A373640.P606149100753672950`, by `A373640.P606149100753672950.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A373640.P881260010698598433

`ogf((1-2x^3+x^6)/(1-x-3x^3+3x^6-x^9))`
-/

namespace A373640.P881260010698598433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 0, -2, 0, 0, 1] [1, -1, 0, -3, 0, 0, 3, 0, 0, -1] n

end

end A373640.P881260010698598433

namespace A373640

/-- `ogf((1-2x^3+x^6)/(1-x-3x^3+3x^6-x^9))` -/
def P881260010698598433.Spec : Prop :=
  ∀ n, P881260010698598433.a n = A373640 n

end A373640

/-! ## A373640.P8954848575006297178

`a(n-1)+3*a(n-3)-3*a(n-6)+a(n-9)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=2, a(4)=5, a(5)=8, a(6)=12, a(7)=24, a(8)=45`
-/

namespace A373640.P8954848575006297178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1, 2, 5, 8, 12, 24, 45] fun n a =>
  a (n - 1) + 3 * a (n - 3) - 3 * a (n - 6) + a (n - 9)

end

end A373640.P8954848575006297178

namespace A373640

/-- `a(n-1)+3*a(n-3)-3*a(n-6)+a(n-9)` -/
def P8954848575006297178.Spec : Prop :=
  ∀ n, P8954848575006297178.a n = A373640 n

end A373640

/-! ## A373640.P606149100753672950

`∑{#}[floor(n/3), C(3*n-8*#, #)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A373640

/-- `∑{#}[floor(n/3), C(3*n-8*#, #)]` -/
def P606149100753672950.Spec : Prop :=
  ∀ n, (P606149100753672950.a n : ℤ) = A373640 n

theorem P606149100753672950.correct : P606149100753672950.Spec := by
  intro n
  simp only [A373640]

end A373640

/-! ## A373640.P9400259671380109895

`A017903(3*(n+3))`
-/

namespace A373640.P9400259671380109895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017903 (3 * (n + 3))

end

end A373640.P9400259671380109895

namespace A373640

/-- `A017903(3*(n+3))` -/
def P9400259671380109895.Spec : Prop :=
  ∀ n, P9400259671380109895.a n = A373640 n

end A373640

/-! ## A373640.P3645599616534957532

`A005711(comp[2*(n+1)]+n)`
-/

namespace A373640.P3645599616534957532
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005711 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + n)

end

end A373640.P3645599616534957532

namespace A373640

/-- `A005711(comp[2*(n+1)]+n)` -/
def P3645599616534957532.Spec : Prop :=
  ∀ n, P3645599616534957532.a n = A373640 n

end A373640

/-!
# A373643: Number of k between consecutive primes such that k is neither squarefree nor prime powers.

The programs for A373643, the canonical program `A373643.P3675062936320699717` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373643 has offset 1).

The definition of A373643 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A080101, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A373643.P3675062936320699717

`A001223(n+1)-A061398(n+1)-A080101(n+1)-1`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A373643

/-- `A001223(n+1)-A061398(n+1)-A080101(n+1)-1` -/
def P3675062936320699717.Spec : Prop :=
  ∀ n, P3675062936320699717.a n = A373643 (n + 1)

theorem P3675062936320699717.correct : P3675062936320699717.Spec := by
  intro n
  simp only [A373643, Nat.add_sub_cancel]

end A373643

/-! ## A373643.P2692762040990638594

`A061399(1+n)-A080101(n+1)`
-/

namespace A373643.P2692762040990638594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061399 (1 + n) - A080101 (n + 1)

end

end A373643.P2692762040990638594

namespace A373643

/-- `A061399(1+n)-A080101(n+1)` -/
def P2692762040990638594.Spec : Prop :=
  ∀ n, P2692762040990638594.a n = A373643 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2692762040990638594.correct : P2692762040990638594.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A373643] [A373643.P2692762040990638594.a, A373643.P3675062936320699717.a] [A001223, A001223.P5034056745985311719.a, A061398, A061398.P14693318756630178419.a, A061399, A061399.P875585814381713750.a, A080101, A080101.P17293988866175764959.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A013928, A013928.P10879382919085182663.f1, A013928.P10879382919085182663.a, A046933, A046933.P9479947770746769512.a, A366833, A366833.P5308282873906407344.f1, A366833.P5308282873906407344.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A024620, A024620.P8536977387799856667.a, A065515, A065515.P15129427044826637405.a]

end A373643

/-! ## A373643.P9271072654359641546

`A368748(1+n)-A061398(n+1)`
-/

namespace A373643.P9271072654359641546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368748 (1 + n) - A061398 (n + 1)

end

end A373643.P9271072654359641546

namespace A373643

/-- `A368748(1+n)-A061398(n+1)` -/
def P9271072654359641546.Spec : Prop :=
  ∀ n, P9271072654359641546.a n = A373643 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9271072654359641546.correct : P9271072654359641546.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A373643] [A373643.P9271072654359641546.a, A373643.P3675062936320699717.a] [A001223, A001223.P5034056745985311719.a, A061398, A061398.P14693318756630178419.a, A080101, A080101.P17293988866175764959.a, A368748, A368748.P2060391924120103936.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A013928, A013928.P10879382919085182663.f1, A013928.P10879382919085182663.a, A366833, A366833.P5308282873906407344.f1, A366833.P5308282873906407344.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A024620, A024620.P8536977387799856667.a, A065515, A065515.P15129427044826637405.a]

end A373643

/-! ## A373643.P91776092432305361

`A061399(n+1)+1-A366833(n+1)`
-/

namespace A373643.P91776092432305361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061399 (n + 1) + 1 - A366833 (n + 1)

end

end A373643.P91776092432305361

namespace A373643

/-- `A061399(n+1)+1-A366833(n+1)` -/
def P91776092432305361.Spec : Prop :=
  ∀ n, P91776092432305361.a n = A373643 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P91776092432305361.correct : P91776092432305361.Spec := by
  sequence_tactic Tactics.unfold_references [A373643] [A373643.P91776092432305361.a, A373643.P3675062936320699717.a] [A001223, A001223.P5034056745985311719.a, A061398, A061398.P14693318756630178419.a, A061399, A061399.P875585814381713750.a, A080101, A080101.P17293988866175764959.a, A366833, A366833.P5308282873906407344.f1, A366833.P5308282873906407344.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A013928, A013928.P10879382919085182663.f1, A013928.P10879382919085182663.a, A024620, A024620.P8536977387799856667.a, A046933, A046933.P9479947770746769512.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A065515, A065515.P15129427044826637405.a, A025528, A025528.P16801658268274976616.f1, A025528.P16801658268274976616.a] {features := []}

end A373643

/-! ## A373643.P236213205810959962

`A001223(n+1)-(A366833(n+1)+A061398(n+1))`
-/

namespace A373643.P236213205810959962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001223 (n + 1) - (A366833 (n + 1) + A061398 (n + 1))

end

end A373643.P236213205810959962

namespace A373643

/-- `A001223(n+1)-(A366833(n+1)+A061398(n+1))` -/
def P236213205810959962.Spec : Prop :=
  ∀ n, P236213205810959962.a n = A373643 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P236213205810959962.correct : P236213205810959962.Spec := by
  sequence_tactic Tactics.unfold_references [A373643] [A373643.P236213205810959962.a, A373643.P3675062936320699717.a] [A001223, A001223.P5034056745985311719.a, A061398, A061398.P14693318756630178419.a, A080101, A080101.P17293988866175764959.a, A366833, A366833.P5308282873906407344.f1, A366833.P5308282873906407344.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A013928, A013928.P10879382919085182663.f1, A013928.P10879382919085182663.a, A024620, A024620.P8536977387799856667.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A065515, A065515.P15129427044826637405.a, A025528, A025528.P16801658268274976616.f1, A025528.P16801658268274976616.a] {features := []}

end A373643

/-!
# A373644: a(n) = Sum_{k=0..floor(n/4)} binomial(2*n-7*k,k).

The programs for A373644, the canonical program `A373644.P4198307233784054715` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373644 has offset 0).

The definition of A373644 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/4), C(2*n-7*#, #)]` (program `A373644.P4198307233784054715`, by `A373644.P4198307233784054715.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A373644.P13890481679187564249

`ogf((1-x^4)/(1-x-2x^4+x^8))`
-/

namespace A373644.P13890481679187564249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 0, 0, -1] [1, -1, 0, 0, -2, 0, 0, 0, 1] n

end

end A373644.P13890481679187564249

namespace A373644

/-- `ogf((1-x^4)/(1-x-2x^4+x^8))` -/
def P13890481679187564249.Spec : Prop :=
  ∀ n, P13890481679187564249.a n = A373644 n

end A373644

/-! ## A373644.P5335394817926422001

`a(n-1)+2*a(n-4)-a(n-8)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1, a(4)=2, a(5)=4, a(6)=6, a(7)=8`
-/

namespace A373644.P5335394817926422001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1, 1, 2, 4, 6, 8] fun n a =>
  a (n - 1) + 2 * a (n - 4) - a (n - 8)

end

end A373644.P5335394817926422001

namespace A373644

/-- `a(n-1)+2*a(n-4)-a(n-8)` -/
def P5335394817926422001.Spec : Prop :=
  ∀ n, P5335394817926422001.a n = A373644 n

end A373644

/-! ## A373644.P4198307233784054715

`∑{#}[floor(n/4), C(2*n-7*#, #)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A373644

/-- `∑{#}[floor(n/4), C(2*n-7*#, #)]` -/
def P4198307233784054715.Spec : Prop :=
  ∀ n, (P4198307233784054715.a n : ℤ) = A373644 n

theorem P4198307233784054715.correct : P4198307233784054715.Spec := by
  intro n
  simp only [A373644]

end A373644

/-! ## A373644.P5184095973844866051

`A005710(2*n)`
-/

namespace A373644.P5184095973844866051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005710 (2 * n)

end

end A373644.P5184095973844866051

namespace A373644

/-- `A005710(2*n)` -/
def P5184095973844866051.Spec : Prop :=
  ∀ n, P5184095973844866051.a n = A373644 n

end A373644

/-! ## A373644.P16735269489643699247

`A017902(2*(n+4))`
-/

namespace A373644.P16735269489643699247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017902 (2 * (n + 4))

end

end A373644.P16735269489643699247

namespace A373644

/-- `A017902(2*(n+4))` -/
def P16735269489643699247.Spec : Prop :=
  ∀ n, P16735269489643699247.a n = A373644 n

end A373644

/-!
# A373648: Integers k such that there are i groups of order k+i up to isomorphism, for i=1,2.

The programs for A373648, the canonical program `A373648.P4935592686855343092` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373648 has offset 1).

The definition of A373648 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 500 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A373648.P4935592686855343092

`A296023(1+n)-1`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A373648

/-- `A296023(1+n)-1` -/
def P4935592686855343092.Spec : Prop :=
  ∀ n, P4935592686855343092.a n = A373648 (n + 1)

theorem P4935592686855343092.correct : P4935592686855343092.Spec := by
  intro n
  simp only [A373648, Nat.add_sub_cancel]

end A373648

/-! ## A373648.P16448818443724500326

`xor(1, A296023(n+1))`
-/

namespace A373648.P16448818443724500326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A296023 (n + 1))

end

end A373648.P16448818443724500326

namespace A373648

/-- `xor(1, A296023(n+1))` -/
def P16448818443724500326.Spec : Prop :=
  ∀ n, P16448818443724500326.a n = A373648 (n + 1)

/-- Found by the tactic `bitwise_constants_references`. -/
theorem P16448818443724500326.correct : P16448818443724500326.Spec := by
  sequence_tactic Tactics.bitwise_constants_references [A373648] [A373648.P16448818443724500326.a, A373648.P4935592686855343092.a] [A296023, A296023.P3653154413069258971.f1, A296023.P3653154413069258971.f2, A296023.P3653154413069258971.a, A000010, A000010.P4673923239450215316.a, A054024, A054024.P118057642486655144.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a]

end A373648

/-! ## A373648.P15040540401410887031

`abs(1-A296023(Δ[n²]-n))`
-/

namespace A373648.P15040540401410887031
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - A296023 ((f1 (n + 1) : ℤ) - (f1 n : ℤ) - (n : ℤ)).toNat|

end

end A373648.P15040540401410887031

namespace A373648

/-- `abs(1-A296023(Δ[n²]-n))` -/
def P15040540401410887031.Spec : Prop :=
  ∀ n, P15040540401410887031.a n = A373648 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P15040540401410887031.correct : P15040540401410887031.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A373648] [A373648.P15040540401410887031.f1, A373648.P15040540401410887031.a, A373648.P4935592686855343092.a] [A296023, A296023.P3653154413069258971.f1, A296023.P3653154413069258971.f2, A296023.P3653154413069258971.a, A000010, A000010.P4673923239450215316.a, A054024, A054024.P118057642486655144.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a]

end A373648

/-! ## A373648.P6516946573982848566

`∩[A003277(n+1), A186621(n+1)]-1`
-/

namespace A373648.P6516946573982848566
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003277 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186621 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℤ) - 1

end

end A373648.P6516946573982848566

namespace A373648

/-- `∩[A003277(n+1), A186621(n+1)]-1` -/
def P6516946573982848566.Spec : Prop :=
  ∀ n, P6516946573982848566.a n = A373648 (n + 1)

end A373648

/-! ## A373648.P11245903919020493392

`A004442(A296023(n+1))`
-/

namespace A373648.P11245903919020493392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004442 (A296023 (n + 1)).toNat

end

end A373648.P11245903919020493392

namespace A373648

/-- `A004442(A296023(n+1))` -/
def P11245903919020493392.Spec : Prop :=
  ∀ n, P11245903919020493392.a n = A373648 (n + 1)

end A373648

/-! ## A373648.P5836476059630805561

`A124625(A296023(1+n))`
-/

namespace A373648.P5836476059630805561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124625 (A296023 (1 + n)).toNat

end

end A373648.P5836476059630805561

namespace A373648

/-- `A124625(A296023(1+n))` -/
def P5836476059630805561.Spec : Prop :=
  ∀ n, P5836476059630805561.a n = A373648 (n + 1)

end A373648

/-! ## A373648.P15808871402742761085

`eq[A085710(n+1), A297086(n+1)]`
-/

namespace A373648.P15808871402742761085
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085710 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297086 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A373648.P15808871402742761085

namespace A373648

/-- `eq[A085710(n+1), A297086(n+1)]` -/
def P15808871402742761085.Spec : Prop :=
  ∀ n, (P15808871402742761085.a n : ℤ) = A373648 (n + 1)

end A373648

/-! ## A373648.P14623584825417853776

`eq[A074792(n+1), A131016(n+1)]`
-/

namespace A373648.P14623584825417853776
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074792 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131016 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A373648.P14623584825417853776

namespace A373648

/-- `eq[A074792(n+1), A131016(n+1)]` -/
def P14623584825417853776.Spec : Prop :=
  ∀ n, (P14623584825417853776.a n : ℤ) = A373648 (n + 1)

end A373648

/-! ## A373648.P14038166740280707223

`eq[A083503(n+1), A131016(n+1)]`
-/

namespace A373648.P14038166740280707223
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083503 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131016 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A373648.P14038166740280707223

namespace A373648

/-- `eq[A083503(n+1), A131016(n+1)]` -/
def P14038166740280707223.Spec : Prop :=
  ∀ n, (P14038166740280707223.a n : ℤ) = A373648 (n + 1)

end A373648

/-!
# A373649: Integers k such that there are i groups of order k+i up to isomorphism, for i=1,2,3.

The programs for A373649, there is no canonical definition to state claims against.
-/

/-! ## A373649.P2397563279793966589

`A296024(1+n)-1`
-/

namespace A373649.P2397563279793966589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296024 (1 + n) - 1

end

end A373649.P2397563279793966589

/-! ## A373649.P1006925900389842607

`xor(1, A296024(n+1))`
-/

namespace A373649.P1006925900389842607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A296024 (n + 1))

end

end A373649.P1006925900389842607

/-! ## A373649.P843913754458754831

`abs(1-A296024(Δ[n²]-n))`
-/

namespace A373649.P843913754458754831
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - A296024 ((f1 (n + 1) : ℤ) - (f1 n : ℤ) - (n : ℤ)).toNat|

end

end A373649.P843913754458754831

/-! ## A373649.P12076339164730735784

`record[A296024(A193592(n))-1]`
-/

namespace A373649.P12076339164730735784
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296024 (A193592 n).toNat - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A373649.P12076339164730735784

/-! ## A373649.P15870798085581124527

`A185048(A296024(n+1))`
-/

namespace A373649.P15870798085581124527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185048 (A296024 (n + 1)).toNat

end

end A373649.P15870798085581124527

/-!
# A373651: Expansion of (1 - 2*x + 3*x^2)/(1 - 2*x - 3*x^2)^(5/2).

The programs for A373651, the canonical program `A373651.P4625024407428226436` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373651 has offset 0).

The definition of A373651 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A373651.P5058538461410744903

`C(n+2, 2)*∑{#}[n, C(n, #)*C(#, n-#)]`
-/

namespace A373651.P5058538461410744903
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 2) 2 * (∑ k ∈ Finset.range (f1 n + 1), Nat.choose n k * Nat.choose k ((n : ℤ) - (k : ℤ)).toNat)

end

end A373651.P5058538461410744903

namespace A373651

/-- `C(n+2, 2)*∑{#}[n, C(n, #)*C(#, n-#)]` -/
def P5058538461410744903.Spec : Prop :=
  ∀ n, (P5058538461410744903.a n : ℤ) = A373651 n

end A373651

/-! ## A373651.P4625024407428226436

`C(n+2, 2)*A002426(n)`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A373651

/-- `C(n+2, 2)*A002426(n)` -/
def P4625024407428226436.Spec : Prop :=
  ∀ n, P4625024407428226436.a n = A373651 n

theorem P4625024407428226436.correct : P4625024407428226436.Spec := by
  intro n
  simp only [A373651]

end A373651

/-! ## A373651.P4187282548839141780

`(n+2)/n²*((2*n-1)*a(n-1)+3*(n+1)*a(n-2))` with `a(0)=1, a(1)=3`
-/

namespace A373651.P4187282548839141780
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 3] fun n a =>
  (n + 2 : ℚ) / (n ^ 2 : ℚ) * (((2 * n : ℤ) - 1 : ℚ) * a (n - 1) + (3 * (n + 1) : ℚ) * a (n - 2))

end

end A373651.P4187282548839141780

namespace A373651

/-- `(n+2)/n²*((2*n-1)*a(n-1)+3*(n+1)*a(n-2))` -/
def P4187282548839141780.Spec : Prop :=
  ∀ n, P4187282548839141780.a n = (A373651 n : ℚ)

end A373651

/-! ## A373651.P7317554213004170416

`∑[n+1]*∑{#}[n, C(n, #)*C(#, n-#)]`
-/

namespace A373651.P7317554213004170416
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * (∑ k ∈ Finset.range (f2 n + 1), Nat.choose n k * Nat.choose k ((n : ℤ) - (k : ℤ)).toNat)

end

end A373651.P7317554213004170416

namespace A373651

/-- `∑[n+1]*∑{#}[n, C(n, #)*C(#, n-#)]` -/
def P7317554213004170416.Spec : Prop :=
  ∀ n, (P7317554213004170416.a n : ℤ) = A373651 n

end A373651

/-! ## A373651.P16828353022240247666

`∑[n+1]*A002426(n)`
-/

namespace A373651.P16828353022240247666
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) * A002426 n

end

end A373651.P16828353022240247666

namespace A373651

/-- `∑[n+1]*A002426(n)` -/
def P16828353022240247666.Spec : Prop :=
  ∀ n, P16828353022240247666.a n = A373651 n

end A373651

/-! ## A373651.P337011016398834956

`∑[(n+1)*A391990(n)]`
-/

namespace A373651.P337011016398834956
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A391990 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A373651.P337011016398834956

namespace A373651

/-- `∑[(n+1)*A391990(n)]` -/
def P337011016398834956.Spec : Prop :=
  ∀ n, P337011016398834956.a n = A373651 n

end A373651

/-! ## A373651.P5624992833643596037

`abs(∑[A085455(n)])*∑[n+1]`
-/

namespace A373651.P5624992833643596037
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085455 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j| * ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

end

end A373651.P5624992833643596037

namespace A373651

/-- `abs(∑[A085455(n)])*∑[n+1]` -/
def P5624992833643596037.Spec : Prop :=
  ∀ n, P5624992833643596037.a n = A373651 n

end A373651

/-! ## A373651.P16537080160156636458

`A171128(A167614(n+1)-1)`
-/

namespace A373651.P16537080160156636458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171128 (A167614 (n + 1) - 1).toNat

end

end A373651.P16537080160156636458

namespace A373651

/-- `A171128(A167614(n+1)-1)` -/
def P16537080160156636458.Spec : Prop :=
  ∀ n, P16537080160156636458.a n = A373651 n

end A373651

/-! ## A373651.P10460599706237148251

`A135091(∑[n+3])`
-/

namespace A373651.P10460599706237148251
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135091 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A373651.P10460599706237148251

namespace A373651

/-- `A135091(∑[n+3])` -/
def P10460599706237148251.Spec : Prop :=
  ∀ n, P10460599706237148251.a n = A373651 n

end A373651

/-! ## A373651.P8528856142292572183

`A002426(n)*A102839(n+1)/A001006(n)`
-/

namespace A373651.P8528856142292572183
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002426 n * A102839 (n + 1) : ℚ) / (A001006 n : ℚ)

end

end A373651.P8528856142292572183

namespace A373651

/-- `A002426(n)*A102839(n+1)/A001006(n)` -/
def P8528856142292572183.Spec : Prop :=
  ∀ n, P8528856142292572183.a n = (A373651 n : ℚ)

end A373651

/-!
# A373652: Composite numbers k for which g = gcd(f(i*c), k) = 1 or k for all i in the range 1 <= i <= c, where f(x) = Product_{j=1..c} x+j and c = floor(k^(1/4)).

The programs for A373652, there is no canonical definition to state claims against.
-/

/-! ## A373652.P1793061523364036090

`A052126(A110284(n+1)*A126990(n+1))`
-/

namespace A373652.P1793061523364036090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052126 (A110284 (n + 1) * A126990 (n + 1)).toNat

end

end A373652.P1793061523364036090

/-! ## A373652.P10124484505181216989

`A033476(A014689(n+3)^A238352(n+3))`
-/

namespace A373652.P10124484505181216989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033476 (SequenceMachineLib.roundAway ((A014689 (n + 3) : ℚ) ^ (A238352 (n + 3) : ℤ))).toNat

end

end A373652.P10124484505181216989

/-!
# A373653: a(n) = Sum_{k=0..floor(n/2)} binomial(3*n-5*k-1,k).

The programs for A373653, the canonical program `A373653.P18416271850660793193` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373653 has offset 0).

The definition of A373653 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A373653.P15443952511355808597

`ogf((1-3x^2+3x^4-x^6)/(1-x-3x^2+3x^4-x^6))`
-/

namespace A373653.P15443952511355808597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -3, 0, 3, 0, -1] [1, -1, -3, 0, 3, 0, -1] n

end

end A373653.P15443952511355808597

namespace A373653

/-- `ogf((1-3x^2+3x^4-x^6)/(1-x-3x^2+3x^4-x^6))` -/
def P15443952511355808597.Spec : Prop :=
  ∀ n, P15443952511355808597.a n = A373653 n

/-- Found by the tactic `generating_function`. -/
theorem P15443952511355808597.correct : P15443952511355808597.Spec := by
  sequence_tactic Tactics.generating_function [A373653] [A373653.P15443952511355808597.a, A373653.P18416271850660793193.a] [] {numerator := [1, 0, -3, 0, 3, 0, -1], denominator := [1, -1, -3, 0, 3, 0, -1], expansion := "program", seeds := 7, shifts := [1, 2, 4, 6], features := []}

end A373653

/-! ## A373653.P18416271850660793193

`a(n-1)+3*a(n-2)-3*a(n-4)+a(n-6)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=4, a(4)=7, a(5)=16, a(6)=34`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A373653

/-- `a(n-1)+3*a(n-2)-3*a(n-4)+a(n-6)` -/
def P18416271850660793193.Spec : Prop :=
  ∀ n, P18416271850660793193.a n = A373653 n

theorem P18416271850660793193.correct : P18416271850660793193.Spec := by
  intro n
  simp only [A373653]

end A373653

/-! ## A373653.P8650792860851632676

`A005708(3*floor(sqrt(n²+1))-1)`
-/

namespace A373653.P8650792860851632676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005708 (3 * Nat.sqrt (n ^ 2 + 1) - 1)

end

end A373653.P8650792860851632676

namespace A373653

/-- `A005708(3*floor(sqrt(n²+1))-1)` -/
def P8650792860851632676.Spec : Prop :=
  ∀ n, P8650792860851632676.a n = A373653 n

end A373653

/-! ## A373653.P2802026288066535213

`A100721(A373638(n))`
-/

namespace A373653.P2802026288066535213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100721 (A373638 n).toNat

end

end A373653.P2802026288066535213

namespace A373653

/-- `A100721(A373638(n))` -/
def P2802026288066535213.Spec : Prop :=
  ∀ n, P2802026288066535213.a n = A373653 n

end A373653

/-!
# A373654: a(n) = Sum_{k=0..floor(n/3)} binomial(2*n-5*k-1,k).

The programs for A373654, the canonical program `A373654.P7698646691862035066` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373654 has offset 0).

The definition of A373654 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A373654.P3322066660143320765

`ogf((1-2x^3+x^6)/(1-x-2x^3+x^6))`
-/

namespace A373654.P3322066660143320765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 0, -2, 0, 0, 1] [1, -1, 0, -2, 0, 0, 1] n

end

end A373654.P3322066660143320765

namespace A373654

/-- `ogf((1-2x^3+x^6)/(1-x-2x^3+x^6))` -/
def P3322066660143320765.Spec : Prop :=
  ∀ n, P3322066660143320765.a n = A373654 n

/-- Found by the tactic `generating_function`. -/
theorem P3322066660143320765.correct : P3322066660143320765.Spec := by
  sequence_tactic Tactics.generating_function [A373654] [A373654.P3322066660143320765.a, A373654.P7698646691862035066.a] [] {numerator := [1, 0, 0, -2, 0, 0, 1], denominator := [1, -1, 0, -2, 0, 0, 1], expansion := "program", seeds := 7, shifts := [1, 3, 6], features := []}

end A373654

/-! ## A373654.P7698646691862035066

`a(n-1)+2*a(n-3)-a(n-6)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1, a(4)=3, a(5)=5, a(6)=7`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A373654

/-- `a(n-1)+2*a(n-3)-a(n-6)` -/
def P7698646691862035066.Spec : Prop :=
  ∀ n, P7698646691862035066.a n = A373654 n

theorem P7698646691862035066.correct : P7698646691862035066.Spec := by
  intro n
  simp only [A373654]

end A373654

/-! ## A373654.P7530215345683307257

`A005708(abs(2*n-1))`
-/

namespace A373654.P7530215345683307257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005708 |(2 * n : ℤ) - 1|.toNat

end

end A373654.P7530215345683307257

namespace A373654

/-- `A005708(abs(2*n-1))` -/
def P7530215345683307257.Spec : Prop :=
  ∀ n, P7530215345683307257.a n = A373654 n

end A373654

/-! ## A373654.P16512722898413569853

`fp[fp[A367637(2*n)]]`
-/

namespace A373654.P16512722898413569853
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367637 (2 * n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A373654.P16512722898413569853

namespace A373654

/-- `fp[fp[A367637(2*n)]]` -/
def P16512722898413569853.Spec : Prop :=
  ∀ n, (P16512722898413569853.a n : ℤ) = A373654 n

end A373654

/-! ## A373654.P17156969555939271741

`A100721(A373639(n))`
-/

namespace A373654.P17156969555939271741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100721 (A373639 n).toNat

end

end A373654.P17156969555939271741

namespace A373654

/-- `A100721(A373639(n))` -/
def P17156969555939271741.Spec : Prop :=
  ∀ n, P17156969555939271741.a n = A373654 n

end A373654

/-!
# A373655: a(n) = Sum_{k=0..floor(n/3)} binomial(3*n-8*k-1,k).

The programs for A373655, the canonical program `A373655.P6372651817974795595` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373655 has offset 0).

The definition of A373655 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A373655.P6135194707941022844

`ogf((1-3x^3+3x^6-x^9)/(1-x-3x^3+3x^6-x^9))`
-/

namespace A373655.P6135194707941022844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 0, -3, 0, 0, 3, 0, 0, -1] [1, -1, 0, -3, 0, 0, 3, 0, 0, -1] n

end

end A373655.P6135194707941022844

namespace A373655

/-- `ogf((1-3x^3+3x^6-x^9)/(1-x-3x^3+3x^6-x^9))` -/
def P6135194707941022844.Spec : Prop :=
  ∀ n, P6135194707941022844.a n = A373655 n

/-- Found by the tactic `generating_function`. -/
theorem P6135194707941022844.correct : P6135194707941022844.Spec := by
  sequence_tactic Tactics.generating_function [A373655] [A373655.P6135194707941022844.a, A373655.P6372651817974795595.a] [] {numerator := [1, 0, 0, -3, 0, 0, 3, 0, 0, -1], denominator := [1, -1, 0, -3, 0, 0, 3, 0, 0, -1], expansion := "program", seeds := 10, shifts := [1, 3, 6, 9], features := []}

end A373655

/-! ## A373655.P6372651817974795595

`a(n-1)+3*a(n-3)-3*a(n-6)+a(n-9)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1, a(4)=4, a(5)=7, a(6)=10, a(7)=19, a(8)=37, a(9)=64`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A373655

/-- `a(n-1)+3*a(n-3)-3*a(n-6)+a(n-9)` -/
def P6372651817974795595.Spec : Prop :=
  ∀ n, P6372651817974795595.a n = A373655 n

theorem P6372651817974795595.correct : P6372651817974795595.Spec := by
  intro n
  simp only [A373655]

end A373655

/-! ## A373655.P13086954316185414734

`A005711(comp[2*n+3]+n)`
-/

namespace A373655.P13086954316185414734
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 3

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005711 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + n)

end

end A373655.P13086954316185414734

namespace A373655

/-- `A005711(comp[2*n+3]+n)` -/
def P13086954316185414734.Spec : Prop :=
  ∀ n, P13086954316185414734.a n = A373655 n

end A373655

/-! ## A373655.P12672700345711381073

`A017903(A008486(n)+8)`
-/

namespace A373655.P12672700345711381073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017903 (A008486 n + 8).toNat

end

end A373655.P12672700345711381073

namespace A373655

/-- `A017903(A008486(n)+8)` -/
def P12672700345711381073.Spec : Prop :=
  ∀ n, P12672700345711381073.a n = A373655 n

end A373655

/-!
# A373656: a(n) is the n-th prime after the n-th semiprime.

The programs for A373656, the canonical program `A373656.P2215253318500419110` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373656 has offset 1).

The definition of A373656 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A001358, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A373656.P2215253318500419110

`A000040(n+1+A000720(A001358(n+1)))`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A373656

/-- `A000040(n+1+A000720(A001358(n+1)))` -/
def P2215253318500419110.Spec : Prop :=
  ∀ n, P2215253318500419110.a n = A373656 (n + 1)

theorem P2215253318500419110.correct : P2215253318500419110.Spec := by
  intro n
  simp only [A373656, Nat.add_sub_cancel]

end A373656

/-! ## A373656.P6651016025291085228

`A000040(∑[A176451(1+n)+1])`
-/

namespace A373656.P6651016025291085228
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176451 (1 + n) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A373656.P6651016025291085228

namespace A373656

/-- `A000040(∑[A176451(1+n)+1])` -/
def P6651016025291085228.Spec : Prop :=
  ∀ n, P6651016025291085228.a n = A373656 (n + 1)

end A373656

/-! ## A373656.P15436766950960961608

`A008578(∑[A176451(n+1)+1]+1)`
-/

namespace A373656.P15436766950960961608
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176451 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (∑ j ∈ Finset.range (n + 1), f1 j + 1).toNat

end

end A373656.P15436766950960961608

namespace A373656

/-- `A008578(∑[A176451(n+1)+1]+1)` -/
def P15436766950960961608.Spec : Prop :=
  ∀ n, P15436766950960961608.a n = A373656 (n + 1)

end A373656

/-! ## A373656.P16275209908496312266

`A000720(A073123(A111939(n+1)+n+1))`
-/

namespace A373656.P16275209908496312266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A073123 (A111939 (n + 1) + (n + 1 : ℤ)).toNat).toNat

end

end A373656.P16275209908496312266

namespace A373656

/-- `A000720(A073123(A111939(n+1)+n+1))` -/
def P16275209908496312266.Spec : Prop :=
  ∀ n, P16275209908496312266.a n = A373656 (n + 1)

end A373656

/-! ## A373656.P2660668398734999210

`A008578(A176539(n+2))`
-/

namespace A373656.P2660668398734999210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A176539 (n + 2)).toNat

end

end A373656.P2660668398734999210

namespace A373656

/-- `A008578(A176539(n+2))` -/
def P2660668398734999210.Spec : Prop :=
  ∀ n, P2660668398734999210.a n = A373656 (n + 1)

end A373656

/-! ## A373656.P18444422331320843000

`A000040(A176539(n+2)-1)`
-/

namespace A373656.P18444422331320843000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A176539 (n + 2) - 1).toNat

end

end A373656.P18444422331320843000

namespace A373656

/-- `A000040(A176539(n+2)-1)` -/
def P18444422331320843000.Spec : Prop :=
  ∀ n, P18444422331320843000.a n = A373656 (n + 1)

end A373656

/-!
# A373658: a(n) = Sum_{k=0..n} binomial(n, k)*A050446(n, n - k). Alternating row sums of A373660.

The programs for A373658, there is no canonical definition to state claims against.
-/

/-! ## A373658.P13205212281803857398

`∑{#}[n, C(n, #)*A050446(C(n+n-#+1, 2)+n-#)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A373658.P13205212281803857398
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A050446 ((Nat.choose ((n : ℤ) + ((n : ℤ) - (k : ℤ)) + 1).toNat 2 : ℤ) + ((n : ℤ) - (k : ℤ))).toNat

end

end A373658.P13205212281803857398

/-!
# A373659: a(n) = A050446(n, n) = A050447(n, n).

The programs for A373659, there is no canonical definition to state claims against.
-/

/-! ## A373659.P12024833361918678276

`A050446(C(n+n+1, 2)+n)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A373659.P12024833361918678276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050446 (Nat.choose (n + n + 1) 2 + n)

end

end A373659.P12024833361918678276

/-! ## A373659.P18121065265891396461

`A050447(C(n+n+1, 2)+n)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A373659.P18121065265891396461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050447 (Nat.choose (n + n + 1) 2 + n)

end

end A373659.P18121065265891396461

/-! ## A373659.P18126506273082529062

`A050446(∑[4*n])`
-/

namespace A373659.P18126506273082529062
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050446 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A373659.P18126506273082529062

/-! ## A373659.P1596640858251501417

`A050447(∑[4*n])`
-/

namespace A373659.P1596640858251501417
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050447 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A373659.P1596640858251501417

/-! ## A373659.P12585406968649849084

`record[A050446(xor(1, ceil(n²/2)))]`
-/

namespace A373659.P12585406968649849084
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050446 (Int.xor 1 ⌈(n ^ 2 : ℚ) / 2⌉).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A373659.P12585406968649849084

/-!
# A373660: Triangle read by rows: T(n, k) = (-1)^k*binomial(n, k) * A050446(n, n - k).

The programs for A373660, there is no canonical definition to state claims against.
-/

/-! ## A373660.P12959309447675174115

`(-1)^col(n)*C(row(n), col(n))*A050446(C(row(n)+row(n)-col(n)+1, 2)+row(n)-col(n))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A373660.P12959309447675174115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ SequenceMachineLib.triCol n * (Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) : ℤ) * A050446 ((Nat.choose ((SequenceMachineLib.triRow n : ℤ) + ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)) + 1).toNat 2 : ℤ) + ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ))).toNat

end

end A373660.P12959309447675174115

/-!
# A373662: a(n) = (1 + (n+1)^2 - (n-2)*(-1)^n)/2.

The programs for A373662, the canonical program `A373662.P2274753980416107293` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373662 has offset 1).

The definition of A373662 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(1+(n+2)²-(n-1)*(-1)^(n+1))/2` (program `A373662.P3870066007847016378`, by `A373662.P3870066007847016378.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A373662.P16999316646294940264

`ogf((2+3x-3x^3+2x^4)/(1-x-2x^2+2x^3+x^4-x^5))`
-/

namespace A373662.P16999316646294940264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 3, 0, -3, 2] [1, -1, -2, 2, 1, -1] n

end

end A373662.P16999316646294940264

namespace A373662

/-- `ogf((2+3x-3x^3+2x^4)/(1-x-2x^2+2x^3+x^4-x^5))` -/
def P16999316646294940264.Spec : Prop :=
  ∀ n, P16999316646294940264.a n = A373662 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P16999316646294940264.correct : P16999316646294940264.Spec := by
  sequence_tactic Tactics.generating_function [A373662] [A373662.P16999316646294940264.a, A373662.P2274753980416107293.a] [] {numerator := [2, 3, 0, -3, 2], denominator := [1, -1, -2, 2, 1, -1], expansion := "program", seeds := 5, shifts := [1, 2, 3, 4, 5], features := []}

end A373662

/-! ## A373662.P3870066007847016378

`(1+(n+2)²-(n-1)*(-1)^(n+1))/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A373662.P3870066007847016378
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((1 + (n + 2) ^ 2 : ℤ) - ((n : ℤ) - 1) * (-1) ^ (n + 1) : ℚ) / 2

end

end A373662.P3870066007847016378

namespace A373662

/-- `(1+(n+2)²-(n-1)*(-1)^(n+1))/2` -/
def P3870066007847016378.Spec : Prop :=
  ∀ n, P3870066007847016378.a n = (A373662 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P3870066007847016378.correct : P3870066007847016378.Spec := by
  sequence_tactic Tactics.recursion_induction [A373662] [A373662.P3870066007847016378.a, A373662.P2274753980416107293.a] [] {seeds := 5, shifts := [1, 2, 3, 4, 5], recursive := "canonical"}

end A373662

/-! ## A373662.P2274753980416107293

`a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` with `a(0)=2, a(1)=5, a(2)=9, a(3)=12, a(4)=20`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A373662

/-- `a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` -/
def P2274753980416107293.Spec : Prop :=
  ∀ n, P2274753980416107293.a n = A373662 (n + 1)

theorem P2274753980416107293.correct : P2274753980416107293.Spec := by
  intro n
  simp only [A373662, Nat.add_sub_cancel]

end A373662

/-! ## A373662.P9153805877915827862

`A131179(n+2)+(-1)^(n+1)`
-/

namespace A373662.P9153805877915827862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131179 (n + 2) + (-1) ^ (n + 1)

end

end A373662.P9153805877915827862

namespace A373662

/-- `A131179(n+2)+(-1)^(n+1)` -/
def P9153805877915827862.Spec : Prop :=
  ∀ n, P9153805877915827862.a n = A373662 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9153805877915827862.correct : P9153805877915827862.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A373662] [A373662.P9153805877915827862.a, A373662.P2274753980416107293.a] [A131179, A131179.P6272591592661892032.a]

end A373662

/-! ## A373662.P15553231784634978448

`C(n+3, 2)-n^(n%2)`
-/

namespace A373662.P15553231784634978448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (n + 3) 2 : ℤ) - (n ^ (n % 2) : ℤ)

end

end A373662.P15553231784634978448

namespace A373662

/-- `C(n+3, 2)-n^(n%2)` -/
def P15553231784634978448.Spec : Prop :=
  ∀ n, P15553231784634978448.a n = A373662 (n + 1)

end A373662

/-! ## A373662.P16315126818617326884

`C(n+3, 2)-C(n, and(1, n))`
-/

namespace A373662.P16315126818617326884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (n + 3) 2 : ℤ) - (Nat.choose n (Nat.land 1 n) : ℤ)

end

end A373662.P16315126818617326884

namespace A373662

/-- `C(n+3, 2)-C(n, and(1, n))` -/
def P16315126818617326884.Spec : Prop :=
  ∀ n, P16315126818617326884.a n = A373662 (n + 1)

end A373662

/-! ## A373662.P11797348939202637947

`a(n-2)+or(3, 2*n)` with `a(0)=2, a(1)=5`
-/

namespace A373662.P11797348939202637947
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 5] fun n a =>
  a (n - 2) + Nat.lor 3 (2 * n)

end

end A373662.P11797348939202637947

namespace A373662

/-- `a(n-2)+or(3, 2*n)` -/
def P11797348939202637947.Spec : Prop :=
  ∀ n, (P11797348939202637947.a n : ℤ) = A373662 (n + 1)

end A373662

/-! ## A373662.P14689060029594686207

`∑[n+2]-(n-1)*and(1, n)`
-/

namespace A373662.P14689060029594686207
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - ((n : ℤ) - 1) * (Nat.land 1 n : ℤ)

end

end A373662.P14689060029594686207

namespace A373662

/-- `∑[n+2]-(n-1)*and(1, n)` -/
def P14689060029594686207.Spec : Prop :=
  ∀ n, P14689060029594686207.a n = A373662 (n + 1)

end A373662

/-! ## A373662.P16554810851879624415

`∑[n+1]+gcd(n+1, xor(1, n))`
-/

namespace A373662.P16554810851879624415
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + Nat.gcd (n + 1) (Nat.xor 1 n)

end

end A373662.P16554810851879624415

namespace A373662

/-- `∑[n+1]+gcd(n+1, xor(1, n))` -/
def P16554810851879624415.Spec : Prop :=
  ∀ n, (P16554810851879624415.a n : ℤ) = A373662 (n + 1)

end A373662

/-! ## A373662.P11666742650835047852

`∑[n+2]-lcm(n-1, and(1, n))`
-/

namespace A373662.P11666742650835047852
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (Int.lcm ((n : ℤ) - 1) (Nat.land 1 n : ℤ) : ℤ)

end

end A373662.P11666742650835047852

namespace A373662

/-- `∑[n+2]-lcm(n-1, and(1, n))` -/
def P11666742650835047852.Spec : Prop :=
  ∀ n, P11666742650835047852.a n = A373662 (n + 1)

end A373662

/-! ## A373662.P4699071975602487602

`floor(∑[n+1]²/(a(n-1)-1))` with `a(0)=2, a(1)=5`
-/

namespace A373662.P4699071975602487602
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 5] fun n a =>
  ⌊(((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℚ) / (a (n - 1) - 1 : ℚ)⌋

end

end A373662.P4699071975602487602

namespace A373662

/-- `floor(∑[n+1]²/(a(n-1)-1))` -/
def P4699071975602487602.Spec : Prop :=
  ∀ n, P4699071975602487602.a n = A373662 (n + 1)

end A373662

/-! ## A373662.P6172092016428728799

`A265724(n)+2`
-/

namespace A373662.P6172092016428728799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265724 n + 2

end

end A373662.P6172092016428728799

namespace A373662

/-- `A265724(n)+2` -/
def P6172092016428728799.Spec : Prop :=
  ∀ n, P6172092016428728799.a n = A373662 (n + 1)

end A373662

/-! ## A373662.P15860495279861350412

`∑[A265723(n)]+2`
-/

namespace A373662.P15860495279861350412
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265723 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2

end

end A373662.P15860495279861350412

namespace A373662

/-- `∑[A265723(n)]+2` -/
def P15860495279861350412.Spec : Prop :=
  ∀ n, P15860495279861350412.a n = A373662 (n + 1)

end A373662

/-! ## A373662.P14094122589115214041

`∑[A267354(n)+2]`
-/

namespace A373662.P14094122589115214041
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267354 n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A373662.P14094122589115214041

namespace A373662

/-- `∑[A267354(n)+2]` -/
def P14094122589115214041.Spec : Prop :=
  ∀ n, P14094122589115214041.a n = A373662 (n + 1)

end A373662

/-! ## A373662.P6148194766905603020

`A266259(n)+2+n`
-/

namespace A373662.P6148194766905603020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266259 n + 2 + (n : ℤ)

end

end A373662.P6148194766905603020

namespace A373662

/-- `A266259(n)+2+n` -/
def P6148194766905603020.Spec : Prop :=
  ∀ n, P6148194766905603020.a n = A373662 (n + 1)

end A373662

/-! ## A373662.P12164905480471657821

`A141310(n)+∑[n+1]`
-/

namespace A373662.P12164905480471657821
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141310 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A373662.P12164905480471657821

namespace A373662

/-- `A141310(n)+∑[n+1]` -/
def P12164905480471657821.Spec : Prop :=
  ∀ n, P12164905480471657821.a n = A373662 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12164905480471657821.correct : P12164905480471657821.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A373662] [A373662.P12164905480471657821.f1, A373662.P12164905480471657821.a, A373662.P2274753980416107293.a] [A141310, A141310.P2179789103957121271.a]

end A373662

/-! ## A373662.P17142839270773249006

`A267353(n)+A057174(n)`
-/

namespace A373662.P17142839270773249006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267353 n + A057174 n

end

end A373662.P17142839270773249006

namespace A373662

/-- `A267353(n)+A057174(n)` -/
def P17142839270773249006.Spec : Prop :=
  ∀ n, P17142839270773249006.a n = A373662 (n + 1)

end A373662

/-! ## A373662.P16217795153989558122

`A113497(n+1)+A061925(n)`
-/

namespace A373662.P16217795153989558122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113497 (n + 1) + A061925 n

end

end A373662.P16217795153989558122

namespace A373662

/-- `A113497(n+1)+A061925(n)` -/
def P16217795153989558122.Spec : Prop :=
  ∀ n, P16217795153989558122.a n = A373662 (n + 1)

end A373662

/-! ## A373662.P9907321333536888211

`A135276(n)+A082742(n+1)`
-/

namespace A373662.P9907321333536888211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135276 n + A082742 (n + 1)

end

end A373662.P9907321333536888211

namespace A373662

/-- `A135276(n)+A082742(n+1)` -/
def P9907321333536888211.Spec : Prop :=
  ∀ n, P9907321333536888211.a n = A373662 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9907321333536888211.correct : P9907321333536888211.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A373662] [A373662.P9907321333536888211.a, A373662.P2274753980416107293.a] [A082742, A082742.P3759816296504135577.a, A135276, A135276.P8884026556354225096.a, A134519, A134519.P14779021894398482299.a]

end A373662

/-! ## A373662.P3346309344675295443

`A247375(n)+A047211(n+1)`
-/

namespace A373662.P3346309344675295443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247375 n + A047211 (n + 1)

end

end A373662.P3346309344675295443

namespace A373662

/-- `A247375(n)+A047211(n+1)` -/
def P3346309344675295443.Spec : Prop :=
  ∀ n, P3346309344675295443.a n = A373662 (n + 1)

end A373662

/-!
# A373663: a(n) = (1 + (n+2)^2 + (n-3)*(-1)^n)/2.

The programs for A373663, the canonical program `A373663.P7785247275653184876` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373663 has offset 1).

The definition of A373663 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(1+(n+3)²+(n-2)*(-1)^(n+1))/2` (program `A373663.P5552529770768628180`, by `A373663.P5552529770768628180.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A373663.P3980169838768165095

`ogf((6+2x-7x^2+2x^3+x^4)/(1-x-2x^2+2x^3+x^4-x^5))`
-/

namespace A373663.P3980169838768165095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [6, 2, -7, 2, 1] [1, -1, -2, 2, 1, -1] n

end

end A373663.P3980169838768165095

namespace A373663

/-- `ogf((6+2x-7x^2+2x^3+x^4)/(1-x-2x^2+2x^3+x^4-x^5))` -/
def P3980169838768165095.Spec : Prop :=
  ∀ n, P3980169838768165095.a n = A373663 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P3980169838768165095.correct : P3980169838768165095.Spec := by
  sequence_tactic Tactics.generating_function [A373663] [A373663.P3980169838768165095.a, A373663.P7785247275653184876.a] [] {numerator := [6, 2, -7, 2, 1], denominator := [1, -1, -2, 2, 1, -1], expansion := "program", seeds := 5, shifts := [1, 2, 3, 4, 5], features := []}

end A373663

/-! ## A373663.P5552529770768628180

`(1+(n+3)²+(n-2)*(-1)^(n+1))/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A373663.P5552529770768628180
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((1 + (n + 3) ^ 2 : ℤ) + ((n : ℤ) - 2) * (-1) ^ (n + 1) : ℚ) / 2

end

end A373663.P5552529770768628180

namespace A373663

/-- `(1+(n+3)²+(n-2)*(-1)^(n+1))/2` -/
def P5552529770768628180.Spec : Prop :=
  ∀ n, P5552529770768628180.a n = (A373663 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P5552529770768628180.correct : P5552529770768628180.Spec := by
  sequence_tactic Tactics.recursion_induction [A373663] [A373663.P5552529770768628180.a, A373663.P7785247275653184876.a] [] {seeds := 5, shifts := [1, 2, 3, 4, 5], recursive := "canonical"}

end A373663

/-! ## A373663.P7785247275653184876

`a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` with `a(0)=6, a(1)=8, a(2)=13, a(3)=19, a(4)=24`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A373663

/-- `a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` -/
def P7785247275653184876.Spec : Prop :=
  ∀ n, P7785247275653184876.a n = A373663 (n + 1)

theorem P7785247275653184876.correct : P7785247275653184876.Spec := by
  intro n
  simp only [A373663, Nat.add_sub_cancel]

end A373663

/-! ## A373663.P12786772875952212021

`A373662(n+2)-(-1)^(n+1)`
-/

namespace A373663.P12786772875952212021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373662 (n + 2) - (-1) ^ (n + 1)

end

end A373663.P12786772875952212021

namespace A373663

/-- `A373662(n+2)-(-1)^(n+1)` -/
def P12786772875952212021.Spec : Prop :=
  ∀ n, P12786772875952212021.a n = A373663 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12786772875952212021.correct : P12786772875952212021.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A373663] [A373663.P12786772875952212021.a, A373663.P7785247275653184876.a] [A373662, A373662.P2274753980416107293.a]

end A373663

/-! ## A373663.P8665995882791528769

`∑[xor(2, a(n-2)+2)]` with `a(0)=6, a(1)=2, a(2)=5`
-/

namespace A373663.P8665995882791528769
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [6, 2, 5] fun n f1 =>
  Nat.xor 2 (f1 (n - 2) + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A373663.P8665995882791528769

namespace A373663

/-- `∑[xor(2, a(n-2)+2)]` -/
def P8665995882791528769.Spec : Prop :=
  ∀ n, (P8665995882791528769.a n : ℤ) = A373663 (n + 1)

end A373663

/-! ## A373663.P6714659839780065599

`A167499(n)+2*A029578(n)`
-/

namespace A373663.P6714659839780065599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167499 n + 2 * A029578 n

end

end A373663.P6714659839780065599

namespace A373663

/-- `A167499(n)+2*A029578(n)` -/
def P6714659839780065599.Spec : Prop :=
  ∀ n, P6714659839780065599.a n = A373663 (n + 1)

end A373663

/-! ## A373663.P2856171702396166785

`A167614(n+1)+A124625(n)-1`
-/

namespace A373663.P2856171702396166785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167614 (n + 1) + (A124625 n - 1)

end

end A373663.P2856171702396166785

namespace A373663

/-- `A167614(n+1)+A124625(n)-1` -/
def P2856171702396166785.Spec : Prop :=
  ∀ n, P2856171702396166785.a n = A373663 (n + 1)

end A373663

/-! ## A373663.P18224818090379696512

`A266596(n+1)+4`
-/

namespace A373663.P18224818090379696512
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266596 (n + 1) + 4

end

end A373663.P18224818090379696512

namespace A373663

/-- `A266596(n+1)+4` -/
def P18224818090379696512.Spec : Prop :=
  ∀ n, P18224818090379696512.a n = A373663 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18224818090379696512.correct : P18224818090379696512.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A373663] [A373663.P18224818090379696512.a, A373663.P7785247275653184876.a] [A266596, A266596.P17890840503004473390.a]

end A373663

/-! ## A373663.P5750135649576705348

`∑[A266595(n+1)]+4`
-/

namespace A373663.P5750135649576705348
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266595 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 4

end

end A373663.P5750135649576705348

namespace A373663

/-- `∑[A266595(n+1)]+4` -/
def P5750135649576705348.Spec : Prop :=
  ∀ n, P5750135649576705348.a n = A373663 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5750135649576705348.correct : P5750135649576705348.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A373663] [A373663.P5750135649576705348.f1, A373663.P5750135649576705348.a, A373663.P7785247275653184876.a] [A266595, A266595.P6060664007254421299.a]

end A373663

/-! ## A373663.P8654511437776079196

`A374084(n+2)+A128918(n)-A131179(n)`
-/

namespace A373663.P8654511437776079196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374084 (n + 2) + (A128918 n - A131179 n)

end

end A373663.P8654511437776079196

namespace A373663

/-- `A374084(n+2)+A128918(n)-A131179(n)` -/
def P8654511437776079196.Spec : Prop :=
  ∀ n, P8654511437776079196.a n = A373663 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8654511437776079196.correct : P8654511437776079196.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A373663] [A373663.P8654511437776079196.a, A373663.P7785247275653184876.a] [A128918, A128918.P8575397873609176070.a, A131179, A131179.P6272591592661892032.a, A374084, A374084.P10054504451650089915.a]

end A373663

/-! ## A373663.P3017272523247672913

`A316671(n+1)+A316671(n+2)-A131179(n)`
-/

namespace A373663.P3017272523247672913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316671 (n + 1) + (A316671 (n + 2) - A131179 n)

end

end A373663.P3017272523247672913

namespace A373663

/-- `A316671(n+1)+A316671(n+2)-A131179(n)` -/
def P3017272523247672913.Spec : Prop :=
  ∀ n, P3017272523247672913.a n = A373663 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3017272523247672913.correct : P3017272523247672913.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A373663] [A373663.P3017272523247672913.a, A373663.P7785247275653184876.a] [A131179, A131179.P6272591592661892032.a, A316671, A316671.P1677294624184878983.a]

end A373663

/-! ## A373663.P6643870982505820021

`A374005(n+1)+A373662(n+2)-A374004(n+2)`
-/

namespace A373663.P6643870982505820021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374005 (n + 1) + (A373662 (n + 2) - A374004 (n + 2))

end

end A373663.P6643870982505820021

namespace A373663

/-- `A374005(n+1)+A373662(n+2)-A374004(n+2)` -/
def P6643870982505820021.Spec : Prop :=
  ∀ n, P6643870982505820021.a n = A373663 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6643870982505820021.correct : P6643870982505820021.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A373663] [A373663.P6643870982505820021.a, A373663.P7785247275653184876.a] [A373662, A373662.P2274753980416107293.a, A374004, A374004.P1867741992155241888.a, A374005, A374005.P11276605071297492801.a]

end A373663

/-! ## A373663.P16511800154464437097

`A374005(n+2)+A373662(n+2)-A374007(n+1)`
-/

namespace A373663.P16511800154464437097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374005 (n + 2) + A373662 (n + 2) - A374007 (n + 1)

end

end A373663.P16511800154464437097

namespace A373663

/-- `A374005(n+2)+A373662(n+2)-A374007(n+1)` -/
def P16511800154464437097.Spec : Prop :=
  ∀ n, P16511800154464437097.a n = A373663 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16511800154464437097.correct : P16511800154464437097.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A373663] [A373663.P16511800154464437097.a, A373663.P7785247275653184876.a] [A373662, A373662.P2274753980416107293.a, A374005, A374005.P11276605071297492801.a, A374007, A374007.P15289971276499875431.a]

end A373663

/-! ## A373663.P17310879635490635304

`A374008(n+1)+A373662(n+2)-A374007(n+2)`
-/

namespace A373663.P17310879635490635304
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374008 (n + 1) + (A373662 (n + 2) - A374007 (n + 2))

end

end A373663.P17310879635490635304

namespace A373663

/-- `A374008(n+1)+A373662(n+2)-A374007(n+2)` -/
def P17310879635490635304.Spec : Prop :=
  ∀ n, P17310879635490635304.a n = A373663 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17310879635490635304.correct : P17310879635490635304.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A373663] [A373663.P17310879635490635304.a, A373663.P7785247275653184876.a] [A373662, A373662.P2274753980416107293.a, A374007, A374007.P15289971276499875431.a, A374008, A374008.P9814541538914996476.a]

end A373663

/-! ## A373663.P15535708067012258899

`A374010(n+2)+A373662(n+2)-A374011(n+1)`
-/

namespace A373663.P15535708067012258899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374010 (n + 2) + A373662 (n + 2) - A374011 (n + 1)

end

end A373663.P15535708067012258899

namespace A373663

/-- `A374010(n+2)+A373662(n+2)-A374011(n+1)` -/
def P15535708067012258899.Spec : Prop :=
  ∀ n, P15535708067012258899.a n = A373663 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15535708067012258899.correct : P15535708067012258899.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A373663] [A373663.P15535708067012258899.a, A373663.P7785247275653184876.a] [A373662, A373662.P2274753980416107293.a, A374010, A374010.P9945939520415928802.a, A374011, A374011.P11794561770369271717.a]

end A373663

/-! ## A373663.P10606380193141635158

`A114113(n+3)-A141310(n)`
-/

namespace A373663.P10606380193141635158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114113 (n + 3) - A141310 n

end

end A373663.P10606380193141635158

namespace A373663

/-- `A114113(n+3)-A141310(n)` -/
def P10606380193141635158.Spec : Prop :=
  ∀ n, P10606380193141635158.a n = A373663 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10606380193141635158.correct : P10606380193141635158.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A373663] [A373663.P10606380193141635158.a, A373663.P7785247275653184876.a] [A114113, A114113.P17370459495528090053.a, A141310, A141310.P2179789103957121271.a]

end A373663

/-! ## A373663.P11127322252909796655

`A056011(A167614(n+1))`
-/

namespace A373663.P11127322252909796655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056011 (A167614 (n + 1)).toNat

end

end A373663.P11127322252909796655

namespace A373663

/-- `A056011(A167614(n+1))` -/
def P11127322252909796655.Spec : Prop :=
  ∀ n, P11127322252909796655.a n = A373663 (n + 1)

end A373663

/-! ## A373663.P10434238847135683060

`A020705(A266596(n+1))`
-/

namespace A373663.P10434238847135683060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020705 (A266596 (n + 1)).toNat

end

end A373663.P10434238847135683060

namespace A373663

/-- `A020705(A266596(n+1))` -/
def P10434238847135683060.Spec : Prop :=
  ∀ n, P10434238847135683060.a n = A373663 (n + 1)

end A373663

/-! ## A373663.P7502931992432389526

`A056023(A034856(n+2))`
-/

namespace A373663.P7502931992432389526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056023 (A034856 (n + 2)).toNat

end

end A373663.P7502931992432389526

namespace A373663

/-- `A056023(A034856(n+2))` -/
def P7502931992432389526.Spec : Prop :=
  ∀ n, P7502931992432389526.a n = A373663 (n + 1)

end A373663

/-!
# A373665: Positive integers that cannot be written as a sum of a practical number and a 16-gonal number.

The programs for A373665, there is no canonical definition to state claims against.
-/

/-! ## A373665.P467589236919176360

`A373636(A027746(3*n+4))+A373634(n+1)`
-/

namespace A373665.P467589236919176360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373636 (A027746 (3 * n + 4)).toNat + A373634 (n + 1)

end

end A373665.P467589236919176360

/-! ## A373665.P15351219216487203246

`A373634(n+1)+A373604(A373577(n))`
-/

namespace A373665.P15351219216487203246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373634 (n + 1) + A373604 (A373577 n).toNat

end

end A373665.P15351219216487203246

/-! ## A373665.P6894474676047217291

`or(A359619(A373644(n)), A373634(n+1))`
-/

namespace A373665.P6894474676047217291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A359619 (A373644 n).toNat) (A373634 (n + 1))

end

end A373665.P6894474676047217291

/-! ## A373665.P16079851700364039771

`A373634(n+1)+A373591(A373644(3*(n+1)))`
-/

namespace A373665.P16079851700364039771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373634 (n + 1) + A373591 (A373644 (3 * (n + 1))).toNat

end

end A373665.P16079851700364039771

/-!
# A373667: Expansion of e.g.f. exp(x / (1 - x^2)^(5/2)).

The programs for A373667, there is no canonical definition to state claims against.
-/

/-! ## A373667.P16421168745500863840

`A326844(A317752(n+2))+1`
-/

namespace A373667.P16421168745500863840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326844 (A317752 (n + 2)).toNat + 1

end

end A373667.P16421168745500863840

/-!
# A373668: Expansion of e.g.f. exp(x / (1 - x^2)^3).

The programs for A373668, there is no canonical definition to state claims against.
-/

/-! ## A373668.P11536649888992698077

`A245501(n*A338255(n+1))`
-/

namespace A373668.P11536649888992698077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245501 ((n : ℤ) * A338255 (n + 1)).toNat

end

end A373668.P11536649888992698077

/-! ## A373668.P1276736345515895127

`A245507(n)%A240905(A003162(n))`
-/

namespace A373668.P1276736345515895127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A245507 n) (A240905 (A003162 n).toNat)

end

end A373668.P1276736345515895127

/-!
# A373669: Least k such that the k-th maximal run of non-prime-powers has length n. Position of first appearance of n in A110969, and the sequence ends if there is none.

The programs for A373669, there is no canonical definition to state claims against.
-/

/-! ## A373669.P18305977622721001055

`fo[A110969(n+1)-1]+1`
-/

namespace A373669.P18305977622721001055
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110969 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A373669.P18305977622721001055

/-! ## A373669.P18018916514406468960

`A373670(A377271(n+1))`
-/

namespace A373669.P18018916514406468960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373670 (A377271 (n + 1)).toNat

end

end A373669.P18018916514406468960

/-!
# A373671: Length of the n-th maximal antirun of prime-powers.

The programs for A373671, there is no canonical definition to state claims against.
-/

/-! ## A373671.P12311170044582418725

`Δ[A095874(A006549(n+1))]`
-/

namespace A373671.P12311170044582418725
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095874 (A006549 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A373671.P12311170044582418725

/-! ## A373671.P1375855715321286025

`Δ[A065515(A120430(n+1))]`
-/

namespace A373671.P1375855715321286025
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065515 (A120430 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A373671.P1375855715321286025

/-!
# A373672: Length of the n-th maximal antirun of non-prime-powers.

The programs for A373672, the canonical program `A373672.P8169246883552926362` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373672 has offset 1).

The definition of A373672 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7449 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A373672.P8169246883552926362

`Δ[comp[∑[A110969(1+n)]]]`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A373672

/-- `Δ[comp[∑[A110969(1+n)]]]` -/
def P8169246883552926362.Spec : Prop :=
  ∀ n, P8169246883552926362.a n = A373672 (n + 1)

theorem P8169246883552926362.correct : P8169246883552926362.Spec := by
  intro n
  simp only [A373672, Nat.add_sub_cancel]

end A373672

/-! ## A373672.P12726847608863857357

`Δ[comp[A000961(1+n)-n]]`
-/

namespace A373672.P12726847608863857357
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000961 (1 + n) - (n : ℤ)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A373672.P12726847608863857357

namespace A373672

/-- `Δ[comp[A000961(1+n)-n]]` -/
def P12726847608863857357.Spec : Prop :=
  ∀ n, P12726847608863857357.a n = A373672 (n + 1)

end A373672

/-! ## A373672.P14914538225195104534

`Δ[comp[record[A034699(n+1)]-n]]`
-/

namespace A373672.P14914538225195104534
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034699 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n) - (n : ℤ)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A373672.P14914538225195104534

namespace A373672

/-- `Δ[comp[record[A034699(n+1)]-n]]` -/
def P14914538225195104534.Spec : Prop :=
  ∀ n, P14914538225195104534.a n = A373672 (n + 1)

end A373672

/-! ## A373672.P2852924682941746830

`Δ[comp[A246655(n+1)-(n+1)]]`
-/

namespace A373672.P2852924682941746830
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246655 (n + 1) - (n + 1 : ℤ)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A373672.P2852924682941746830

namespace A373672

/-- `Δ[comp[A246655(n+1)-(n+1)]]` -/
def P2852924682941746830.Spec : Prop :=
  ∀ n, P2852924682941746830.a n = A373672 (n + 1)

end A373672

/-! ## A373672.P14083985776029126490

`Δ[comp[A356068(A000961(n+1))]]`
-/

namespace A373672.P14083985776029126490
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356068 (A000961 (n + 1)).toNat

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A373672.P14083985776029126490

namespace A373672

/-- `Δ[comp[A356068(A000961(n+1))]]` -/
def P14083985776029126490.Spec : Prop :=
  ∀ n, P14083985776029126490.a n = A373672 (n + 1)

end A373672

/-! ## A373672.P13053051093587258672

`Δ[comp[A356068(A246655(n+1))]]`
-/

namespace A373672.P13053051093587258672
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356068 (A246655 (n + 1)).toNat

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A373672.P13053051093587258672

namespace A373672

/-- `Δ[comp[A356068(A246655(n+1))]]` -/
def P13053051093587258672.Spec : Prop :=
  ∀ n, P13053051093587258672.a n = A373672 (n + 1)

end A373672

/-! ## A373672.P9563846254879161252

`Δ[A085970(A373575(n+1))]`
-/

namespace A373672.P9563846254879161252
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085970 (A373575 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A373672.P9563846254879161252

namespace A373672

/-- `Δ[A085970(A373575(n+1))]` -/
def P9563846254879161252.Spec : Prop :=
  ∀ n, P9563846254879161252.a n = A373672 (n + 1)

end A373672

/-! ## A373672.P4673977423405503446

`Δ[comp[A375928(n+1)]]`
-/

namespace A373672.P4673977423405503446
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375928 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A373672.P4673977423405503446

namespace A373672

/-- `Δ[comp[A375928(n+1)]]` -/
def P4673977423405503446.Spec : Prop :=
  ∀ n, P4673977423405503446.a n = A373672 (n + 1)

end A373672

/-! ## A373672.P15330090575178739518

`runs[fp[A375713(n+1)]]`
-/

namespace A373672.P15330090575178739518
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375713 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A373672.P15330090575178739518

namespace A373672

/-- `runs[fp[A375713(n+1)]]` -/
def P15330090575178739518.Spec : Prop :=
  ∀ n, (P15330090575178739518.a n : ℤ) = A373672 (n + 1)

end A373672

/-!
# A373673: First element of each maximal run of powers of primes (including 1).

The programs for A373673, the canonical program `A373673.P14040245222887903129` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373673 has offset 1).

The definition of A373673 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7927 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A373673.P14040245222887903129

`A373677(n+1)+A057427(n)`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A373673

/-- `A373677(n+1)+A057427(n)` -/
def P14040245222887903129.Spec : Prop :=
  ∀ n, P14040245222887903129.a n = A373673 (n + 1)

theorem P14040245222887903129.correct : P14040245222887903129.Spec := by
  intro n
  simp only [A373673, Nat.add_sub_cancel]

end A373673

/-! ## A373673.P9721393727765571262

`A373677(n+1)-A057428(n)`
-/

namespace A373673.P9721393727765571262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373677 (n + 1) - A057428 n

end

end A373673.P9721393727765571262

namespace A373673

/-- `A373677(n+1)-A057428(n)` -/
def P9721393727765571262.Spec : Prop :=
  ∀ n, P9721393727765571262.a n = A373673 (n + 1)

end A373673

/-! ## A373673.P4510597940864325627

`A000015(A373676(n+1))`
-/

namespace A373673.P4510597940864325627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000015 (A373676 (n + 1)).toNat

end

end A373673.P4510597940864325627

namespace A373673

/-- `A000015(A373676(n+1))` -/
def P4510597940864325627.Spec : Prop :=
  ∀ n, P4510597940864325627.a n = A373673 (n + 1)

end A373673

/-! ## A373673.P9636930481790227320

`record[1-Δ[A074591(n+1)]]`
-/

namespace A373673.P9636930481790227320
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074591 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A373673.P9636930481790227320

namespace A373673

/-- `record[1-Δ[A074591(n+1)]]` -/
def P9636930481790227320.Spec : Prop :=
  ∀ n, P9636930481790227320.a n = A373673 (n + 1)

end A373673

/-! ## A373673.P9747354259541299672

`comp[A010055(1+n)+n]+1`
-/

namespace A373673.P9747354259541299672
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010055 (1 + n) + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A373673.P9747354259541299672

namespace A373673

/-- `comp[A010055(1+n)+n]+1` -/
def P9747354259541299672.Spec : Prop :=
  ∀ n, (P9747354259541299672.a n : ℤ) = A373673 (n + 1)

end A373673

/-! ## A373673.P5001598004396613813

`record[gcd(A000015(n+1), n+2)]`
-/

namespace A373673.P5001598004396613813
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000015 (n + 1)) (n + 2 : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A373673.P5001598004396613813

namespace A373673

/-- `record[gcd(A000015(n+1), n+2)]` -/
def P5001598004396613813.Spec : Prop :=
  ∀ n, (P5001598004396613813.a n : ℤ) = A373673 (n + 1)

end A373673

/-! ## A373673.P10776096105338370110

`comp[floor(A100994(n+1)/(n+1))+n]+1`
-/

namespace A373673.P10776096105338370110
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A100994 (n + 1) : ℚ) / (n + 1 : ℚ)⌋ + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A373673.P10776096105338370110

namespace A373673

/-- `comp[floor(A100994(n+1)/(n+1))+n]+1` -/
def P10776096105338370110.Spec : Prop :=
  ∀ n, (P10776096105338370110.a n : ℤ) = A373673 (n + 1)

end A373673

/-! ## A373673.P10438944718421733089

`A065475(A373677(n+1))`
-/

namespace A373673.P10438944718421733089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065475 (A373677 (n + 1)).toNat

end

end A373673.P10438944718421733089

namespace A373673

/-- `A065475(A373677(n+1))` -/
def P10438944718421733089.Spec : Prop :=
  ∀ n, P10438944718421733089.a n = A373673 (n + 1)

end A373673

/-! ## A373673.P6889480158356293067

`eq[A294619(n), A395096(n)]`
-/

namespace A373673.P6889480158356293067
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294619 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A395096 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A373673.P6889480158356293067

namespace A373673

/-- `eq[A294619(n), A395096(n)]` -/
def P6889480158356293067.Spec : Prop :=
  ∀ n, (P6889480158356293067.a n : ℤ) = A373673 (n + 1)

end A373673

/-! ## A373673.P11038690051558594621

`eq[A116891(n+1), A395096(n)]`
-/

namespace A373673.P11038690051558594621
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116891 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A395096 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A373673.P11038690051558594621

namespace A373673

/-- `eq[A116891(n+1), A395096(n)]` -/
def P11038690051558594621.Spec : Prop :=
  ∀ n, (P11038690051558594621.a n : ℤ) = A373673 (n + 1)

end A373673

/-!
# A373674: Last element of each maximal run of powers of primes (including 1).

The programs for A373674, the canonical program `A373674.P12414121739812468419` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373674 has offset 1).

The definition of A373674 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7019 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A373674.P12580639676039374743

`A373676(n+2)-1`
-/

namespace A373674.P12580639676039374743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373676 (n + 2) - 1

end

end A373674.P12580639676039374743

namespace A373674

/-- `A373676(n+2)-1` -/
def P12580639676039374743.Spec : Prop :=
  ∀ n, P12580639676039374743.a n = A373674 (n + 1)

end A373674

/-! ## A373674.P12414121739812468419

`comp[n-A069513(n+1)]+1`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A373674

/-- `comp[n-A069513(n+1)]+1` -/
def P12414121739812468419.Spec : Prop :=
  ∀ n, (P12414121739812468419.a n : ℤ) = A373674 (n + 1)

theorem P12414121739812468419.correct : P12414121739812468419.Spec := by
  intro n
  simp only [A373674, Nat.add_sub_cancel]

end A373674

/-! ## A373674.P13835913384885803052

`A373677(n+2)-A110969(n+2)`
-/

namespace A373674.P13835913384885803052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373677 (n + 2) - A110969 (n + 2)

end

end A373674.P13835913384885803052

namespace A373674

/-- `A373677(n+2)-A110969(n+2)` -/
def P13835913384885803052.Spec : Prop :=
  ∀ n, P13835913384885803052.a n = A373674 (n + 1)

end A373674

/-! ## A373674.P6821252382422130935

`filter[A294277(n+1), A069513(#)]`
-/

namespace A373674.P6821252382422130935
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294277 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A069513 (f1 j).toNat = 1) n)

end

end A373674.P6821252382422130935

namespace A373674

/-- `filter[A294277(n+1), A069513(#)]` -/
def P6821252382422130935.Spec : Prop :=
  ∀ n, P6821252382422130935.a n = A373674 (n + 1)

end A373674

/-! ## A373674.P7964484246954361580

`∩[A185189(n+1), A294277(n+1)]`
-/

namespace A373674.P7964484246954361580
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185189 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294277 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A373674.P7964484246954361580

namespace A373674

/-- `∩[A185189(n+1), A294277(n+1)]` -/
def P7964484246954361580.Spec : Prop :=
  ∀ n, (P7964484246954361580.a n : ℤ) = A373674 (n + 1)

end A373674

/-! ## A373674.P58569937198960475

`∩[A246655(n+1), A294277(n+1)]`
-/

namespace A373674.P58569937198960475
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246655 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294277 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A373674.P58569937198960475

namespace A373674

/-- `∩[A246655(n+1), A294277(n+1)]` -/
def P58569937198960475.Spec : Prop :=
  ∀ n, (P58569937198960475.a n : ℤ) = A373674 (n + 1)

end A373674

/-! ## A373674.P12303184006758125320

`eq[2, A276781(1+n)]`
-/

namespace A373674.P12303184006758125320
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276781 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A373674.P12303184006758125320

namespace A373674

/-- `eq[2, A276781(1+n)]` -/
def P12303184006758125320.Spec : Prop :=
  ∀ n, (P12303184006758125320.a n : ℤ) = A373674 (n + 1)

end A373674

/-! ## A373674.P372476647164434039

`filter[A080765(n+1), A069513(#)]`
-/

namespace A373674.P372476647164434039
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080765 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A069513 (f1 j).toNat = 1) n)

end

end A373674.P372476647164434039

namespace A373674

/-- `filter[A080765(n+1), A069513(#)]` -/
def P372476647164434039.Spec : Prop :=
  ∀ n, P372476647164434039.a n = A373674 (n + 1)

end A373674

/-! ## A373674.P4715262978898918896

`∩[A000961(n+1), A080765(n+1)]`
-/

namespace A373674.P4715262978898918896
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000961 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080765 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A373674.P4715262978898918896

namespace A373674

/-- `∩[A000961(n+1), A080765(n+1)]` -/
def P4715262978898918896.Spec : Prop :=
  ∀ n, (P4715262978898918896.a n : ℤ) = A373674 (n + 1)

end A373674

/-! ## A373674.P12697840771921133759

`∩[A080765(n+1), A185189(n+1)]`
-/

namespace A373674.P12697840771921133759
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080765 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185189 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A373674.P12697840771921133759

namespace A373674

/-- `∩[A080765(n+1), A185189(n+1)]` -/
def P12697840771921133759.Spec : Prop :=
  ∀ n, (P12697840771921133759.a n : ℤ) = A373674 (n + 1)

end A373674

/-! ## A373674.P14409445192600264686

`∩[A080765(n+1), A225657(n+1)]`
-/

namespace A373674.P14409445192600264686
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080765 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225657 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A373674.P14409445192600264686

namespace A373674

/-- `∩[A080765(n+1), A225657(n+1)]` -/
def P14409445192600264686.Spec : Prop :=
  ∀ n, (P14409445192600264686.a n : ℤ) = A373674 (n + 1)

end A373674

/-! ## A373674.P5487745543730112311

`∩[A080765(n+1), A246655(n+1)]`
-/

namespace A373674.P5487745543730112311
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080765 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246655 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A373674.P5487745543730112311

namespace A373674

/-- `∩[A080765(n+1), A246655(n+1)]` -/
def P5487745543730112311.Spec : Prop :=
  ∀ n, (P5487745543730112311.a n : ℤ) = A373674 (n + 1)

end A373674

/-! ## A373674.P10127142655658461939

`eq[1, A378457(1+n)]`
-/

namespace A373674.P10127142655658461939
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378457 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A373674.P10127142655658461939

namespace A373674

/-- `eq[1, A378457(1+n)]` -/
def P10127142655658461939.Spec : Prop :=
  ∀ n, (P10127142655658461939.a n : ℤ) = A373674 (n + 1)

end A373674

/-! ## A373674.P13413571322722797982

`comp[A143731(n+1)+n]`
-/

namespace A373674.P13413571322722797982
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143731 (n + 1) + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A373674.P13413571322722797982

namespace A373674

/-- `comp[A143731(n+1)+n]` -/
def P13413571322722797982.Spec : Prop :=
  ∀ n, (P13413571322722797982.a n : ℤ) = A373674 (n + 1)

end A373674

/-! ## A373674.P8381061946015560215

`lt[1, A377780(n+1)]+1`
-/

namespace A373674.P8381061946015560215
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377780 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A373674.P8381061946015560215

namespace A373674

/-- `lt[1, A377780(n+1)]+1` -/
def P8381061946015560215.Spec : Prop :=
  ∀ n, (P8381061946015560215.a n : ℤ) = A373674 (n + 1)

end A373674

/-! ## A373674.P14937348421670845402

`eq[0, n-A031218(n+1)]`
-/

namespace A373674.P14937348421670845402
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A031218 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A373674.P14937348421670845402

namespace A373674

/-- `eq[0, n-A031218(n+1)]` -/
def P14937348421670845402.Spec : Prop :=
  ∀ n, (P14937348421670845402.a n : ℤ) = A373674 (n + 1)

end A373674

/-! ## A373674.P367000351133249423

`A023443(A373676(n+2))`
-/

namespace A373674.P367000351133249423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A373676 (n + 2)).toNat

end

end A373674.P367000351133249423

namespace A373674

/-- `A023443(A373676(n+2))` -/
def P367000351133249423.Spec : Prop :=
  ∀ n, P367000351133249423.a n = A373674 (n + 1)

end A373674

/-! ## A373674.P12650301957301767586

`filter[A080765(n+1), A010055(#)]`
-/

namespace A373674.P12650301957301767586
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080765 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010055 (f1 j).toNat = 1) n)

end

end A373674.P12650301957301767586

namespace A373674

/-- `filter[A080765(n+1), A010055(#)]` -/
def P12650301957301767586.Spec : Prop :=
  ∀ n, P12650301957301767586.a n = A373674 (n + 1)

end A373674

/-! ## A373674.P4399385607008849233

`filter[A294277(n+2), A010055(#)]`
-/

namespace A373674.P4399385607008849233
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294277 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010055 (f1 j).toNat = 1) n)

end

end A373674.P4399385607008849233

namespace A373674

/-- `filter[A294277(n+2), A010055(#)]` -/
def P4399385607008849233.Spec : Prop :=
  ∀ n, P4399385607008849233.a n = A373674 (n + 1)

end A373674

/-! ## A373674.P4601962405147574559

`eq[A031218(n+1), A214394(n)]`
-/

namespace A373674.P4601962405147574559
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031218 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214394 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A373674.P4601962405147574559

namespace A373674

/-- `eq[A031218(n+1), A214394(n)]` -/
def P4601962405147574559.Spec : Prop :=
  ∀ n, (P4601962405147574559.a n : ℤ) = A373674 (n + 1)

end A373674

/-!
# A373676: First element of each maximal run of non-prime-powers.

The programs for A373676, the canonical program `A373676.P17396427744773733937` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373676 has offset 1).

The definition of A373676 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A373676.P17396427744773733937

`A373677(n+1)+1-A110969(n+1)`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A373676

/-- `A373677(n+1)+1-A110969(n+1)` -/
def P17396427744773733937.Spec : Prop :=
  ∀ n, P17396427744773733937.a n = A373676 (n + 1)

theorem P17396427744773733937.correct : P17396427744773733937.Spec := by
  intro n
  simp only [A373676, Nat.add_sub_cancel]

end A373676

/-! ## A373676.P5175266215431183618

`comp[n+1-A069513(n+1)]+1`
-/

namespace A373676.P5175266215431183618
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A069513 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A373676.P5175266215431183618

namespace A373676

/-- `comp[n+1-A069513(n+1)]+1` -/
def P5175266215431183618.Spec : Prop :=
  ∀ n, (P5175266215431183618.a n : ℤ) = A373676 (n + 1)

end A373676

/-! ## A373676.P18341555831090212469

`eq[A040000(n), A276781(n+1)]+1`
-/

namespace A373676.P18341555831090212469
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276781 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A373676.P18341555831090212469

namespace A373676

/-- `eq[A040000(n), A276781(n+1)]+1` -/
def P18341555831090212469.Spec : Prop :=
  ∀ n, (P18341555831090212469.a n : ℤ) = A373676 (n + 1)

end A373676

/-! ## A373676.P17653329511287457064

`record[2-Δ[A100994(n+1)]]`
-/

namespace A373676.P17653329511287457064
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100994 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A373676.P17653329511287457064

namespace A373676

/-- `record[2-Δ[A100994(n+1)]]` -/
def P17653329511287457064.Spec : Prop :=
  ∀ n, P17653329511287457064.a n = A373676 (n + 1)

end A373676

/-! ## A373676.P15897587265284500407

`lt[n%A031218(n+1), 1]+1`
-/

namespace A373676.P15897587265284500407
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n : ℤ) (A031218 (n + 1))

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A373676.P15897587265284500407

namespace A373676

/-- `lt[n%A031218(n+1), 1]+1` -/
def P15897587265284500407.Spec : Prop :=
  ∀ n, (P15897587265284500407.a n : ℤ) = A373676 (n + 1)

end A373676

/-!
# A373677: Last element of each maximal run of non-prime-powers.

The programs for A373677, the canonical program `A373677.P478789341106091503` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373677 has offset 1).

The definition of A373677 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9689 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A373677.P478789341106091503

`comp[A069513(1+n)+n]`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A373677

/-- `comp[A069513(1+n)+n]` -/
def P478789341106091503.Spec : Prop :=
  ∀ n, (P478789341106091503.a n : ℤ) = A373677 (n + 1)

theorem P478789341106091503.correct : P478789341106091503.Spec := by
  intro n
  simp only [A373677, Nat.add_sub_cancel]

end A373677

/-! ## A373677.P16004251534093882694

`ceil(abs(ϕ-A373673(n+1)))`
-/

namespace A373677.P16004251534093882694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈|Real.goldenRatio - (A373673 (n + 1) : ℝ)|⌉

end

end A373677.P16004251534093882694

namespace A373677

/-- `ceil(abs(ϕ-A373673(n+1)))` -/
def P16004251534093882694.Spec : Prop :=
  ∀ n, P16004251534093882694.a n = A373677 (n + 1)

end A373677

/-! ## A373677.P13332054915933852120

`A373673(n+1)+A057428(n)`
-/

namespace A373677.P13332054915933852120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373673 (n + 1) + A057428 n

end

end A373677.P13332054915933852120

namespace A373677

/-- `A373673(n+1)+A057428(n)` -/
def P13332054915933852120.Spec : Prop :=
  ∀ n, P13332054915933852120.a n = A373677 (n + 1)

end A373677

/-! ## A373677.P17708614554247389724

`A373673(n+1)-A057427(n)`
-/

namespace A373677.P17708614554247389724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373673 (n + 1) - A057427 n

end

end A373677.P17708614554247389724

namespace A373677

/-- `A373673(n+1)-A057427(n)` -/
def P17708614554247389724.Spec : Prop :=
  ∀ n, P17708614554247389724.a n = A373677 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17708614554247389724.correct : P17708614554247389724.Spec := by
  sequence_tactic Tactics.unfold_references [A373677] [A373677.P17708614554247389724.a, A373677.P478789341106091503.f1, A373677.P478789341106091503.a] [A057427, A057427.P17645173493419391152.a, A069513, A069513.P8111133275882580857.f1, A069513.P8111133275882580857.a, A373673, A373673.P14040245222887903129.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a] {features := []}

end A373677

/-! ## A373677.P4824109889756783048

`comp[C(C(2, A034460(n+1)), 2)+n]`
-/

namespace A373677.P4824109889756783048
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Nat.choose 2 (A034460 (n + 1)).toNat) 2 + n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A373677.P4824109889756783048

namespace A373677

/-- `comp[C(C(2, A034460(n+1)), 2)+n]` -/
def P4824109889756783048.Spec : Prop :=
  ∀ n, (P4824109889756783048.a n : ℤ) = A373677 (n + 1)

end A373677

/-! ## A373677.P9674256756055967741

`∩[A181062(n+1), A361102(n+1)]`
-/

namespace A373677.P9674256756055967741
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181062 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361102 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A373677.P9674256756055967741

namespace A373677

/-- `∩[A181062(n+1), A361102(n+1)]` -/
def P9674256756055967741.Spec : Prop :=
  ∀ n, (P9674256756055967741.a n : ℤ) = A373677 (n + 1)

end A373677

/-! ## A373677.P6548992209831019503

`eq[1, A378366(n+1)]`
-/

namespace A373677.P6548992209831019503
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378366 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A373677.P6548992209831019503

namespace A373677

/-- `eq[1, A378366(n+1)]` -/
def P6548992209831019503.Spec : Prop :=
  ∀ n, (P6548992209831019503.a n : ℤ) = A373677 (n + 1)

end A373677

/-! ## A373677.P9708421370601977871

`record[Δ[A100994(n+1)]]`
-/

namespace A373677.P9708421370601977871
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100994 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A373677.P9708421370601977871

namespace A373677

/-- `record[Δ[A100994(n+1)]]` -/
def P9708421370601977871.Spec : Prop :=
  ∀ n, P9708421370601977871.a n = A373677 (n + 1)

end A373677

/-! ## A373677.P2310100101969118526

`eq[1, A395096(n+2)]+1`
-/

namespace A373677.P2310100101969118526
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A395096 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A373677.P2310100101969118526

namespace A373677

/-- `eq[1, A395096(n+2)]+1` -/
def P2310100101969118526.Spec : Prop :=
  ∀ n, (P2310100101969118526.a n : ℤ) = A373677 (n + 1)

end A373677

/-! ## A373677.P8825784650207355737

`comp[A010055(2+n)+n]+1`
-/

namespace A373677.P8825784650207355737
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010055 (2 + n) + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A373677.P8825784650207355737

namespace A373677

/-- `comp[A010055(2+n)+n]+1` -/
def P8825784650207355737.Spec : Prop :=
  ∀ n, (P8825784650207355737.a n : ℤ) = A373677 (n + 1)

end A373677

/-! ## A373677.P771649377795355704

`A047994(A373673(1+n))`
-/

namespace A373677.P771649377795355704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047994 (A373673 (1 + n)).toNat

end

end A373677.P771649377795355704

namespace A373677

/-- `A047994(A373673(1+n))` -/
def P771649377795355704.Spec : Prop :=
  ∀ n, P771649377795355704.a n = A373677 (n + 1)

end A373677

/-! ## A373677.P11362801709156939443

`A378367(A373674(n+1))`
-/

namespace A373677.P11362801709156939443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378367 (A373674 (n + 1)).toNat

end

end A373677.P11362801709156939443

namespace A373677

/-- `A378367(A373674(n+1))` -/
def P11362801709156939443.Spec : Prop :=
  ∀ n, P11362801709156939443.a n = A373677 (n + 1)

end A373677

/-! ## A373677.P15500257910307222772

`eq[A103164(n), A378367(n+1)]`
-/

namespace A373677.P15500257910307222772
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103164 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378367 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A373677.P15500257910307222772

namespace A373677

/-- `eq[A103164(n), A378367(n+1)]` -/
def P15500257910307222772.Spec : Prop :=
  ∀ n, (P15500257910307222772.a n : ℤ) = A373677 (n + 1)

end A373677

/-! ## A373677.P4321568808156819583

`eq[A130891(n), A378367(n+1)]`
-/

namespace A373677.P4321568808156819583
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130891 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378367 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A373677.P4321568808156819583

namespace A373677

/-- `eq[A130891(n), A378367(n+1)]` -/
def P4321568808156819583.Spec : Prop :=
  ∀ n, (P4321568808156819583.a n : ℤ) = A373677 (n + 1)

end A373677

/-! ## A373677.P14954769659924497796

`eq[A282462(n), A378367(n+1)]`
-/

namespace A373677.P14954769659924497796
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282462 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378367 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A373677.P14954769659924497796

namespace A373677

/-- `eq[A282462(n), A378367(n+1)]` -/
def P14954769659924497796.Spec : Prop :=
  ∀ n, (P14954769659924497796.a n : ℤ) = A373677 (n + 1)

end A373677

/-! ## A373677.P7217019199604336639

`eq[A325402(n), A378367(n+1)]`
-/

namespace A373677.P7217019199604336639
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325402 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378367 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A373677.P7217019199604336639

namespace A373677

/-- `eq[A325402(n), A378367(n+1)]` -/
def P7217019199604336639.Spec : Prop :=
  ∀ n, (P7217019199604336639.a n : ℤ) = A373677 (n + 1)

end A373677

/-! ## A373677.P770821995077559895

`eq[A378367(n+1), A385109(n)]`
-/

namespace A373677.P770821995077559895
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378367 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385109 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A373677.P770821995077559895

namespace A373677

/-- `eq[A378367(n+1), A385109(n)]` -/
def P770821995077559895.Spec : Prop :=
  ∀ n, (P770821995077559895.a n : ℤ) = A373677 (n + 1)

end A373677

/-!
# A373680: Expansion of e.g.f. exp(x / (1 - x^3)^2).

The programs for A373680, there is no canonical definition to state claims against.
-/

/-! ## A373680.P10237246875885172801

`A000069(A362571(n))`
-/

namespace A373680.P10237246875885172801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000069 (A362571 n).toNat

end

end A373680.P10237246875885172801

/-! ## A373680.P107290922514948649

`A123168(A362571(n)+1)`
-/

namespace A373680.P107290922514948649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123168 (A362571 n + 1).toNat

end

end A373680.P107290922514948649

/-! ## A373680.P14210517334873468428

`A326494(A362571(n)-1)`
-/

namespace A373680.P14210517334873468428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326494 (A362571 n - 1).toNat

end

end A373680.P14210517334873468428

/-! ## A373680.P9488286196493679350

`A004273(and(-1, A362571(n)))`
-/

namespace A373680.P9488286196493679350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 (Int.land (-1) (A362571 n)).toNat

end

end A373680.P9488286196493679350

/-!
# A373681: Expansion of e.g.f. exp(x / (1 - x^2)^2) / (1 - x^2).

The programs for A373681, the canonical program `A373681.P17764023471951685055` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373681 has offset 0).

The definition of A373681 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A373681.P17764023471951685055

`n!*∑{#}[floor(n/2), C(2*n-3*#, #)/(n-2*#)!]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A373681

/-- `n!*∑{#}[floor(n/2), C(2*n-3*#, #)/(n-2*#)!]` -/
def P17764023471951685055.Spec : Prop :=
  ∀ n, P17764023471951685055.a n = (A373681 n : ℚ)

end A373681

/-! ## A373681.P16777173827855528348

`or(A001563(A298330(n)), A216681(n))`
-/

namespace A373681.P16777173827855528348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A001563 (A298330 n).toNat) (A216681 n)

end

end A373681.P16777173827855528348

namespace A373681

/-- `or(A001563(A298330(n)), A216681(n))` -/
def P16777173827855528348.Spec : Prop :=
  ∀ n, P16777173827855528348.a n = A373681 n

end A373681

/-!
# A373682: Expansion of e.g.f. exp(x / (1 - x^2)^3) / (1 - x^2).

The programs for A373682, the canonical program `A373682.P907492466963943954` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373682 has offset 0).

The definition of A373682 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A373682.P907492466963943954

`n!*∑{#}[floor(n/2), C(3*n-5*#, #)/(n-2*#)!]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A373682

/-- `n!*∑{#}[floor(n/2), C(3*n-5*#, #)/(n-2*#)!]` -/
def P907492466963943954.Spec : Prop :=
  ∀ n, P907492466963943954.a n = (A373682 n : ℚ)

end A373682

/-!
# A373683: Expansion of e.g.f. exp(x / (1 - x^2)) / (1 - x^2).

The programs for A373683, the canonical program `A373683.P319281767057832548` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373683 has offset 0).

The definition of A373683 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A373683.P319281767057832548

`n!*∑{#}[floor(n/2), C(n-#, #)/(n-2*#)!]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A373683

/-- `n!*∑{#}[floor(n/2), C(n-#, #)/(n-2*#)!]` -/
def P319281767057832548.Spec : Prop :=
  ∀ n, P319281767057832548.a n = (A373683 n : ℚ)

end A373683

/-! ## A373683.P896064104575222387

`A006984(A162326(n))`
-/

namespace A373683.P896064104575222387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006984 (A162326 n).toNat

end

end A373683.P896064104575222387

namespace A373683

/-- `A006984(A162326(n))` -/
def P896064104575222387.Spec : Prop :=
  ∀ n, P896064104575222387.a n = A373683 n

end A373683

/-!
# A373684: Expansion of e.g.f. exp(x / (1 - x^3)) / (1 - x^3).

The programs for A373684, the canonical program `A373684.P15364928751059583609` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373684 has offset 0).

The definition of A373684 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A373684.P15364928751059583609

`n!*∑{#}[floor(n/3), C(n-2*#, #)/(n-3*#)!]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A373684

/-- `n!*∑{#}[floor(n/3), C(n-2*#, #)/(n-3*#)!]` -/
def P15364928751059583609.Spec : Prop :=
  ∀ n, P15364928751059583609.a n = (A373684 n : ℚ)

end A373684

/-! ## A373684.P12336177158950639040

`A194186(A270913(n))+A088009(n)`
-/

namespace A373684.P12336177158950639040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194186 (A270913 n).toNat + A088009 n

end

end A373684.P12336177158950639040

namespace A373684

/-- `A194186(A270913(n))+A088009(n)` -/
def P12336177158950639040.Spec : Prop :=
  ∀ n, P12336177158950639040.a n = A373684 n

end A373684

/-! ## A373684.P1393512432662221830

`A014681(A373685(n))-A362571(n)`
-/

namespace A373684.P1393512432662221830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014681 (A373685 n).toNat - A362571 n

end

end A373684.P1393512432662221830

namespace A373684

/-- `A014681(A373685(n))-A362571(n)` -/
def P1393512432662221830.Spec : Prop :=
  ∀ n, P1393512432662221830.a n = A373684 n

end A373684

/-!
# A373685: Expansion of e.g.f. exp(x / (1 - x^3)^2) / (1 - x^3).

The programs for A373685, the canonical program `A373685.P2702405974410040640` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373685 has offset 0).

The definition of A373685 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A373685.P2702405974410040640

`n!*∑{#}[floor(n/3), C(2*n-5*#, #)/(n-3*#)!]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A373685

/-- `n!*∑{#}[floor(n/3), C(2*n-5*#, #)/(n-3*#)!]` -/
def P2702405974410040640.Spec : Prop :=
  ∀ n, P2702405974410040640.a n = (A373685 n : ℚ)

end A373685

/-! ## A373685.P8897928359386063927

`A277604(A063556(n))`
-/

namespace A373685.P8897928359386063927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277604 (A063556 n).toNat

end

end A373685.P8897928359386063927

namespace A373685

/-- `A277604(A063556(n))` -/
def P8897928359386063927.Spec : Prop :=
  ∀ n, P8897928359386063927.a n = A373685 n

end A373685

/-!
# A373686: a(n) is the number of ways n can be written as a sum of a practical number and two squares.

The programs for A373686, there is no canonical definition to state claims against.
-/

/-! ## A373686.P14755903782331427149

`A214261(or(A046644(n+1), A047994(3*(n+1))))`
-/

namespace A373686.P14755903782331427149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214261 (Int.lor (A046644 (n + 1)) (A047994 (3 * (n + 1)))).toNat

end

end A373686.P14755903782331427149

/-! ## A373686.P8043531836922606471

`A363852(A143096(n+2))`
-/

namespace A373686.P8043531836922606471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363852 (A143096 (n + 2)).toNat

end

end A373686.P8043531836922606471

/-! ## A373686.P5513527371701753059

`A069010(A288067(n))+∑{e}[∏{p}[n+1, #], #]`
-/

namespace A373686.P5513527371701753059
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), p

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069010 (A288067 n).toNat + ((∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p : ℕ) : ℤ)

end

end A373686.P5513527371701753059

/-! ## A373686.P4037448316581709167

`A103674(A000079(n))+∑{p}[n+1, gcd(n, #)]+1`
-/

namespace A373686.P4037448316581709167
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103674 (A000079 n).toNat + ((∑ p ∈ Nat.primeFactors (f1 n), Nat.gcd n p + 1 : ℕ) : ℤ)

end

end A373686.P4037448316581709167

/-! ## A373686.P3173125343391755852

`A194003(or(A000079(n), A009909(n)))`
-/

namespace A373686.P3173125343391755852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194003 (Int.lor (A000079 n) (A009909 n)).toNat

end

end A373686.P3173125343391755852

/-!
# A373689: Perfect powers such that the three numbers before it and the three numbers after it are squarefree.

The programs for A373689, there is no canonical definition to state claims against.
-/

/-! ## A373689.P16264171210836516082

`∩[A001597(n+1), A401306(n+1)]`
-/

namespace A373689.P16264171210836516082
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001597 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401306 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A373689.P16264171210836516082

/-! ## A373689.P17096133993243543422

`∩[A075090(n+1), A401306(n+1)]`
-/

namespace A373689.P17096133993243543422
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075090 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401306 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A373689.P17096133993243543422

/-! ## A373689.P5057429597828908729

`∩[A319180(n+1), A401306(n+1)]`
-/

namespace A373689.P5057429597828908729
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319180 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401306 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A373689.P5057429597828908729

/-! ## A373689.P11066490825370202503

`∩[A373077(n+1), A401306(n+1)]`
-/

namespace A373689.P11066490825370202503
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373077 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401306 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A373689.P11066490825370202503

/-! ## A373689.P352507011380144085

`∩[A001597(n+1), A068088(n+1)]`
-/

namespace A373689.P352507011380144085
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001597 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068088 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A373689.P352507011380144085

/-! ## A373689.P12495529967093365337

`∩[A068088(n+1), A075090(n+1)]`
-/

namespace A373689.P12495529967093365337
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068088 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075090 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A373689.P12495529967093365337

/-! ## A373689.P16235980177031585923

`∩[A068088(n+1), A319180(n+1)]`
-/

namespace A373689.P16235980177031585923
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068088 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319180 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A373689.P16235980177031585923

/-! ## A373689.P14144696153278361947

`∩[A068088(n+1), A373077(n+1)]`
-/

namespace A373689.P14144696153278361947
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068088 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373077 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A373689.P14144696153278361947

/-! ## A373689.P67512580975488256

`∩[A068088(n+1), A396856(n+1)]`
-/

namespace A373689.P67512580975488256
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068088 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396856 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A373689.P67512580975488256

/-! ## A373689.P14647603110247402559

`∩[A396856(n+1), A401306(n+1)]`
-/

namespace A373689.P14647603110247402559
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396856 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401306 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A373689.P14647603110247402559

/-!
# A373690: Number of balanced unate functions of n or fewer variables.

The programs for A373690, there is no canonical definition to state claims against.
-/

/-! ## A373690.P311261692510513053

`2+6*A324753(a(n-1))` with `a(0)=0, a(1)=2, a(2)=4`
-/

namespace A373690.P311261692510513053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 4] fun n a =>
  2 + 6 * A324753 (a (n - 1)).toNat

end

end A373690.P311261692510513053

/-!
# A373692: Table of the number of ways T(m,n) to partition a 2m X 2n grid into Cartesian products of size 2 X 2, read by ascending antidiagonals.

The programs for A373692, there is no canonical definition to state claims against.
-/

/-! ## A373692.P16346472670171138080

`A372509(A208314(n+1))`
-/

namespace A373692.P16346472670171138080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372509 (A208314 (n + 1)).toNat

end

end A373692.P16346472670171138080

/-! ## A373692.P9212578740158563003

`A038547(A252828(n+1)%A000058(n))`
-/

namespace A373692.P9212578740158563003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038547 (Int.tmod (A252828 (n + 1)) (A000058 n)).toNat

end

end A373692.P9212578740158563003

/-! ## A373692.P4974085258007115302

`A359600(A118171(n))`
-/

namespace A373692.P4974085258007115302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359600 (A118171 n).toNat

end

end A373692.P4974085258007115302

/-!
# A373694: Number of incongruent n-sided periodic Reinhardt polygons.

The programs for A373694, there is no canonical definition to state claims against.
-/

/-! ## A373694.P7456863158778441900

`A374832(n+1)-A373695(n+1)`
-/

namespace A373694.P7456863158778441900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374832 (n + 1) - A373695 (n + 1)

end

end A373694.P7456863158778441900

/-! ## A373694.P5035326138162680415

`A374832(n+1)-A101764(n+1)%A062513(n+1)`
-/

namespace A373694.P5035326138162680415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374832 (n + 1) - Int.tmod (A101764 (n + 1)) (A062513 (n + 1))

end

end A373694.P5035326138162680415

/-! ## A373694.P3109354903381861041

`A374832(n+1)-A085858(A027926(n)^A239657(n+1))`
-/

namespace A373694.P3109354903381861041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374832 (n + 1) - A085858 (SequenceMachineLib.roundAway ((A027926 n : ℚ) ^ (A239657 (n + 1) : ℤ))).toNat

end

end A373694.P3109354903381861041

/-! ## A373694.P4959501022593733826

`A374832(n+1)-A069907(A137594(n+1)%A007906(n+1))`
-/

namespace A373694.P4959501022593733826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374832 (n + 1) - A069907 (Int.tmod (A137594 (n + 1)) (A007906 (n + 1))).toNat

end

end A373694.P4959501022593733826

/-! ## A373694.P16260369653604243509

`A374832(n+1)-A329313(2*(n+2))*A330299(A335452(n+1))`
-/

namespace A373694.P16260369653604243509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374832 (n + 1) - A329313 (2 * (n + 2)) * A330299 (A335452 (n + 1)).toNat

end

end A373694.P16260369653604243509

/-!
# A373695: Number of incongruent n-sided "sporadic" Reinhardt polygons.

The programs for A373695, there is no canonical definition to state claims against.
-/

/-! ## A373695.P10022571809408505990

`A374832(n+1)-A373694(n+1)`
-/

namespace A373695.P10022571809408505990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374832 (n + 1) - A373694 (n + 1)

end

end A373695.P10022571809408505990

/-! ## A373695.P7977037660665920150

`A101764(n+1)%A062513(n+1)`
-/

namespace A373695.P7977037660665920150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A101764 (n + 1)) (A062513 (n + 1))

end

end A373695.P7977037660665920150

/-! ## A373695.P6975028067726137677

`A263341(2*n+5)%A002995(∏{p}[n+1, 2%#²]-1)`
-/

namespace A373695.P6975028067726137677
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A263341 (2 * n + 5)) (A002995 (∏ p ∈ Nat.primeFactors (f1 n), 2 % p ^ 2 - 1))

end

end A373695.P6975028067726137677

/-! ## A373695.P17370576317038672802

`A085858(A027926(n)^A239657(n+1))`
-/

namespace A373695.P17370576317038672802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085858 (SequenceMachineLib.roundAway ((A027926 n : ℚ) ^ (A239657 (n + 1) : ℤ))).toNat

end

end A373695.P17370576317038672802

/-! ## A373695.P17057940359114050617

`A027750(A062866(n))%A062513(n+1)`
-/

namespace A373695.P17057940359114050617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A027750 (A062866 n).toNat) (A062513 (n + 1))

end

end A373695.P17057940359114050617

/-!
# A373696: a(n) is the least m >= 0 with the same number of digits as n such that for some permutation p of 0..9, applying p to the digits of n yields the digits of m.

The programs for A373696, there is no canonical definition to state claims against.
-/

/-! ## A373696.P3329237050996363143

`A103181(A123895(n))`
-/

namespace A373696.P3329237050996363143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103181 (A123895 n).toNat

end

end A373696.P3329237050996363143

/-! ## A373696.P15547383478949651970

`A123895(5*A123895(n))`
-/

namespace A373696.P15547383478949651970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123895 (5 * A123895 n).toNat

end

end A373696.P15547383478949651970

/-!
# A373697: Number of nondegenerate balanced unate functions of n or fewer variables.

The programs for A373697, there is no canonical definition to state claims against.
-/

/-! ## A373697.P5793685293026681616

`A000079(n)*A371722(n)`
-/

namespace A373697.P5793685293026681616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n * A371722 n

end

end A373697.P5793685293026681616

/-! ## A373697.P16338174281871273047

`A320487(n)*A371722(n)`
-/

namespace A373697.P16338174281871273047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320487 n * A371722 n

end

end A373697.P16338174281871273047

/-! ## A373697.P2944776804060377648

`record[A316693(n+1)]*A371722(n)`
-/

namespace A373697.P2944776804060377648
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316693 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) * A371722 n

end

end A373697.P2944776804060377648

/-! ## A373697.P2566190476301124992

`record[A166282(n)²*A059268(n)]*A371722(n)`
-/

namespace A373697.P2566190476301124992
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166282 n ^ 2 * A059268 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) * A371722 n

end

end A373697.P2566190476301124992

/-!
# A373699: a(n) is the area of the (n+1)-gon having vertices coordinates (2,0), (2,prime(2)), ..., (n,prime(n)), (n,0).

The programs for A373699, the canonical program `A373699.P17837702986888154934` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373699 has offset 3).

The definition of A373699 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A373699.P17837702986888154934

`∑[A024675(1+n)]`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A373699

/-- `∑[A024675(1+n)]` -/
def P17837702986888154934.Spec : Prop :=
  ∀ n, P17837702986888154934.a n = A373699 (n + 3)

theorem P17837702986888154934.correct : P17837702986888154934.Spec := by
  intro n
  simp only [A373699, Nat.add_sub_cancel]

end A373699

/-! ## A373699.P7578181510212502566

`∑[A162735(2+n)]`
-/

namespace A373699.P7578181510212502566
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162735 (2 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A373699.P7578181510212502566

namespace A373699

/-- `∑[A162735(2+n)]` -/
def P7578181510212502566.Spec : Prop :=
  ∀ n, P7578181510212502566.a n = A373699 (n + 3)

end A373699

/-! ## A373699.P8497441224358031707

`∑[A162800(2+n)]`
-/

namespace A373699.P8497441224358031707
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162800 (2 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A373699.P8497441224358031707

namespace A373699

/-- `∑[A162800(2+n)]` -/
def P8497441224358031707.Spec : Prop :=
  ∀ n, P8497441224358031707.a n = A373699 (n + 3)

end A373699

/-! ## A373699.P11052026042247602199

`A073612(n+3)-4`
-/

namespace A373699.P11052026042247602199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073612 (n + 3) - 4

end

end A373699.P11052026042247602199

namespace A373699

/-- `A073612(n+3)-4` -/
def P11052026042247602199.Spec : Prop :=
  ∀ n, P11052026042247602199.a n = A373699 (n + 3)

end A373699

/-! ## A373699.P14956119274056555880

`∑[sqrt(A076621(n+2))]`
-/

namespace A373699.P14956119274056555880
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A076621 (n + 2) : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A373699.P14956119274056555880

namespace A373699

/-- `∑[sqrt(A076621(n+2))]` -/
def P14956119274056555880.Spec : Prop :=
  ∀ n, P14956119274056555880.a n = (A373699 (n + 3) : ℝ)

end A373699

/-! ## A373699.P7930578277812089855

`∑[A078444(n+2)+1]`
-/

namespace A373699.P7930578277812089855
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078444 (n + 2) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A373699.P7930578277812089855

namespace A373699

/-- `∑[A078444(n+2)+1]` -/
def P7930578277812089855.Spec : Prop :=
  ∀ n, P7930578277812089855.a n = A373699 (n + 3)

end A373699

/-! ## A373699.P2666032608480935387

`∑[A001043(n+2)/2]`
-/

namespace A373699.P2666032608480935387
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001043 (n + 2) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A373699.P2666032608480935387

namespace A373699

/-- `∑[A001043(n+2)/2]` -/
def P2666032608480935387.Spec : Prop :=
  ∀ n, P2666032608480935387.a n = (A373699 (n + 3) : ℚ)

end A373699

/-! ## A373699.P2784945134590577996

`∑[ceil(sqrt(A006094(n+2)))]`
-/

namespace A373699.P2784945134590577996
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A006094 (n + 2) : ℝ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A373699.P2784945134590577996

namespace A373699

/-- `∑[ceil(sqrt(A006094(n+2)))]` -/
def P2784945134590577996.Spec : Prop :=
  ∀ n, P2784945134590577996.a n = A373699 (n + 3)

end A373699

/-! ## A373699.P10747004223325634475

`A383641(A215848(n+1))`
-/

namespace A373699.P10747004223325634475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383641 (A215848 (n + 1)).toNat

end

end A373699.P10747004223325634475

namespace A373699

/-- `A383641(A215848(n+1))` -/
def P10747004223325634475.Spec : Prop :=
  ∀ n, P10747004223325634475.a n = A373699 (n + 3)

end A373699

/-! ## A373699.P8388951834062034253

`A023446(A073612(n+3))`
-/

namespace A373699.P8388951834062034253
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023446 (A073612 (n + 3)).toNat

end

end A373699.P8388951834062034253

namespace A373699

/-- `A023446(A073612(n+3))` -/
def P8388951834062034253.Spec : Prop :=
  ∀ n, P8388951834062034253.a n = A373699 (n + 3)

end A373699

