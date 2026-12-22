import SequenceMachineLib.Basic
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
import Seq.B000.C004
import Seq.B000.C005
import Seq.B000.C006
import Seq.B000.C007
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C014
import Seq.B000.C016
import Seq.B000.C020
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C033
import Seq.B000.C037
import Seq.B000.C042
import Seq.B001.C001
import Seq.B001.C006
import Seq.B001.C008
import Seq.B001.C010
import Seq.B001.C012
import Seq.B002.C000
import Seq.B002.C002
import Seq.B002.C005
import Seq.B003.C000
import Seq.B003.C002
import Seq.B004.C000
import Seq.B005.C000
import Seq.B006.C000
import Seq.B006.C001
import Seq.B007.C000
import Seq.B008.C000
import Seq.B009.C000
import Seq.B010.C000
import Seq.Opaque.C001
import Seq.Opaque.C003
import Seq.Opaque.C004
import Seq.Opaque.C015
import Seq.Opaque.C021
import Tactics.Generated.keepers_merged_references
import Tactics.Generated.window7_closers_references
import Tactics.common_recurrence
import Tactics.generating_function
import Tactics.unfold_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A025900: Expansion of 1/((1-x^6)*(1-x^7)*(1-x^11)).

The programs for A025900, the canonical program `A025900.P5041584812712254196` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025900 has offset 0).

The definition of A025900 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-x^6-x^7-x^11+x^13+x^17+x^18-x^24))` (program `A025900.P5041584812712254196`, by `A025900.P5041584812712254196.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025900.P5041584812712254196

`ogf(1/(1-x^6-x^7-x^11+x^13+x^17+x^18-x^24))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025900

/-- `ogf(1/(1-x^6-x^7-x^11+x^13+x^17+x^18-x^24))` -/
def P5041584812712254196.Spec : Prop :=
  ∀ n, P5041584812712254196.a n = A025900 n

theorem P5041584812712254196.correct : P5041584812712254196.Spec := by
  intro n
  simp only [A025900]

end A025900

/-! ## A025900.P14606088347926284092

`A025848(n)-a(n-3)` with `a(0)=1, a(1)=0, a(2)=0`
-/

namespace A025900.P14606088347926284092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0] fun n a =>
  A025848 n - a (n - 3)

end

end A025900.P14606088347926284092

namespace A025900

/-- `A025848(n)-a(n-3)` -/
def P14606088347926284092.Spec : Prop :=
  ∀ n, P14606088347926284092.a n = A025900 n

end A025900

/-! ## A025900.P14807907883851137539

`Δ[A029108(n)-A029420(n)]`
-/

namespace A025900.P14807907883851137539
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029108 n - A029420 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025900.P14807907883851137539

namespace A025900

/-- `Δ[A029108(n)-A029420(n)]` -/
def P14807907883851137539.Spec : Prop :=
  ∀ n, P14807907883851137539.a n = A025900 n

end A025900

/-! ## A025900.P12939714623740888779

`Δ[∑[A025899(n)]-A029420(n)]`
-/

namespace A025900.P12939714623740888779
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025899 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - A029420 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025900.P12939714623740888779

namespace A025900

/-- `Δ[∑[A025899(n)]-A029420(n)]` -/
def P12939714623740888779.Spec : Prop :=
  ∀ n, P12939714623740888779.a n = A025900 n

end A025900

/-! ## A025900.P10290754878168358613

`A025899(n+1)-Δ[A029420(n)]`
-/

namespace A025900.P10290754878168358613
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029420 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025899 (n + 1) - (f1 (n + 1) - f1 n)

end

end A025900.P10290754878168358613

namespace A025900

/-- `A025899(n+1)-Δ[A029420(n)]` -/
def P10290754878168358613.Spec : Prop :=
  ∀ n, P10290754878168358613.a n = A025900 n

end A025900

/-! ## A025900.P17732110589413467508

`A025870(n+2)+A029350(n)-A029350(n+2)`
-/

namespace A025900.P17732110589413467508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025870 (n + 2) + (A029350 n - A029350 (n + 2))

end

end A025900.P17732110589413467508

namespace A025900

/-- `A025870(n+2)+A029350(n)-A029350(n+2)` -/
def P17732110589413467508.Spec : Prop :=
  ∀ n, P17732110589413467508.a n = A025900 n

end A025900

/-! ## A025900.P9252746423147318954

`A025899(n+1)+A025899(n+6)-A025885(n+6)`
-/

namespace A025900.P9252746423147318954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025899 (n + 1) + (A025899 (n + 6) - A025885 (n + 6))

end

end A025900.P9252746423147318954

namespace A025900

/-- `A025899(n+1)+A025899(n+6)-A025885(n+6)` -/
def P9252746423147318954.Spec : Prop :=
  ∀ n, P9252746423147318954.a n = A025900 n

end A025900

/-! ## A025900.P2796778028644063141

`A029217(n)-A029437(2*n+3)`
-/

namespace A025900.P2796778028644063141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029217 n - A029437 (2 * n + 3)

end

end A025900.P2796778028644063141

namespace A025900

/-- `A029217(n)-A029437(2*n+3)` -/
def P2796778028644063141.Spec : Prop :=
  ∀ n, P2796778028644063141.a n = A025900 n

end A025900

/-! ## A025900.P5482195582358158461

`A025819(n)-Δ[A029235(2*n+1)]`
-/

namespace A025900.P5482195582358158461
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029235 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025819 n - (f1 (n + 1) - f1 n)

end

end A025900.P5482195582358158461

namespace A025900

/-- `A025819(n)-Δ[A029235(2*n+1)]` -/
def P5482195582358158461.Spec : Prop :=
  ∀ n, P5482195582358158461.a n = A025900 n

end A025900

/-! ## A025900.P10891877919525099997

`A029437(2*n+7)-A029437(2*n+3)`
-/

namespace A025900.P10891877919525099997
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029437 (2 * n + 7) - A029437 (2 * n + 3)

end

end A025900.P10891877919525099997

namespace A025900

/-- `A029437(2*n+7)-A029437(2*n+3)` -/
def P10891877919525099997.Spec : Prop :=
  ∀ n, P10891877919525099997.a n = A025900 n

end A025900

/-! ## A025900.P2777595889086784517

`Δ[A029437(2*n+3)+A029437(2*n+5)]`
-/

namespace A025900.P2777595889086784517
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029437 (2 * n + 3) + A029437 (2 * n + 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025900.P2777595889086784517

namespace A025900

/-- `Δ[A029437(2*n+3)+A029437(2*n+5)]` -/
def P2777595889086784517.Spec : Prop :=
  ∀ n, P2777595889086784517.a n = A025900 n

end A025900

/-!
# A025901: Expansion of 1/((1-x^6)*(1-x^7)*(1-x^12)).

The programs for A025901, the canonical program `A025901.P12979392879092914670` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025901 has offset 0).

The definition of A025901 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-x^6-x^7-x^12+x^13+x^18+x^19-x^25))` (program `A025901.P12979392879092914670`, by `A025901.P12979392879092914670.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025901.P12979392879092914670

`ogf(1/(1-x^6-x^7-x^12+x^13+x^18+x^19-x^25))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025901

/-- `ogf(1/(1-x^6-x^7-x^12+x^13+x^18+x^19-x^25))` -/
def P12979392879092914670.Spec : Prop :=
  ∀ n, P12979392879092914670.a n = A025901 n

theorem P12979392879092914670.correct : P12979392879092914670.Spec := by
  intro n
  simp only [A025901]

end A025901

/-! ## A025901.P7759662539472406863

`A025849(n)-a(n-3)` with `a(0)=1, a(1)=0, a(2)=0`
-/

namespace A025901.P7759662539472406863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0] fun n a =>
  A025849 n - a (n - 3)

end

end A025901.P7759662539472406863

namespace A025901

/-- `A025849(n)-a(n-3)` -/
def P7759662539472406863.Spec : Prop :=
  ∀ n, P7759662539472406863.a n = A025901 n

end A025901

/-! ## A025901.P14906796408434946258

`Δ[A029095(n)-A029382(n)]`
-/

namespace A025901.P14906796408434946258
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029095 n - A029382 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025901.P14906796408434946258

namespace A025901

/-- `Δ[A029095(n)-A029382(n)]` -/
def P14906796408434946258.Spec : Prop :=
  ∀ n, P14906796408434946258.a n = A025901 n

end A025901

/-! ## A025901.P13930624011514802683

`Δ[∑[A025886(n)]-A029382(n)]`
-/

namespace A025901.P13930624011514802683
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025886 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - A029382 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025901.P13930624011514802683

namespace A025901

/-- `Δ[∑[A025886(n)]-A029382(n)]` -/
def P13930624011514802683.Spec : Prop :=
  ∀ n, P13930624011514802683.a n = A025901 n

end A025901

/-! ## A025901.P3236742359640023252

`Δ[∑[A025900(n)]-A029422(n)]`
-/

namespace A025901.P3236742359640023252
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025900 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - A029422 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025901.P3236742359640023252

namespace A025901

/-- `Δ[∑[A025900(n)]-A029422(n)]` -/
def P3236742359640023252.Spec : Prop :=
  ∀ n, P3236742359640023252.a n = A025901 n

end A025901

/-! ## A025901.P16405169257785789709

`A025886(n+1)-Δ[A029382(n)]`
-/

namespace A025901.P16405169257785789709
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029382 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025886 (n + 1) - (f1 (n + 1) - f1 n)

end

end A025901.P16405169257785789709

namespace A025901

/-- `A025886(n+1)-Δ[A029382(n)]` -/
def P16405169257785789709.Spec : Prop :=
  ∀ n, P16405169257785789709.a n = A025901 n

end A025901

/-! ## A025901.P6491707842905512110

`A025900(n+1)-Δ[A029422(n)]`
-/

namespace A025901.P6491707842905512110
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029422 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025900 (n + 1) - (f1 (n + 1) - f1 n)

end

end A025901.P6491707842905512110

namespace A025901

/-- `A025900(n+1)-Δ[A029422(n)]` -/
def P6491707842905512110.Spec : Prop :=
  ∀ n, P6491707842905512110.a n = A025901 n

end A025901

/-! ## A025901.P16391782994530739906

`A025867(A017353(n)%record[A116966(n)])`
-/

namespace A025901.P16391782994530739906
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116966 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025867 (Int.tmod (A017353 n) (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))).toNat

end

end A025901.P16391782994530739906

namespace A025901

/-- `A025867(A017353(n)%record[A116966(n)])` -/
def P16391782994530739906.Spec : Prop :=
  ∀ n, P16391782994530739906.a n = A025901 n

end A025901

/-!
# A025902: Expansion of 1/((1-x^6)*(1-x^8)*(1-x^9)).

The programs for A025902, the canonical program `A025902.P6207291668692908989` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025902 has offset 0).

The definition of A025902 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-x^6-x^8-x^9+x^14+x^15+x^17-x^23))` (program `A025902.P6207291668692908989`, by `A025902.P6207291668692908989.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025902.P6207291668692908989

`ogf(1/(1-x^6-x^8-x^9+x^14+x^15+x^17-x^23))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025902

/-- `ogf(1/(1-x^6-x^8-x^9+x^14+x^15+x^17-x^23))` -/
def P6207291668692908989.Spec : Prop :=
  ∀ n, P6207291668692908989.a n = A025902 n

theorem P6207291668692908989.correct : P6207291668692908989.Spec := by
  intro n
  simp only [A025902]

end A025902

/-! ## A025902.P4948105290104538966

`A025850(n)-a(n-3)` with `a(0)=1, a(1)=0, a(2)=0`
-/

namespace A025902.P4948105290104538966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0] fun n a =>
  A025850 n - a (n - 3)

end

end A025902.P4948105290104538966

namespace A025902

/-- `A025850(n)-a(n-3)` -/
def P4948105290104538966.Spec : Prop :=
  ∀ n, P4948105290104538966.a n = A025902 n

end A025902

/-! ## A025902.P7844588671040458464

`A025898(n+1)+A025898(n)-A025897(n+1)`
-/

namespace A025902.P7844588671040458464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025898 (n + 1) + (A025898 n - A025897 (n + 1))

end

end A025902.P7844588671040458464

namespace A025902

/-- `A025898(n+1)+A025898(n)-A025897(n+1)` -/
def P7844588671040458464.Spec : Prop :=
  ∀ n, P7844588671040458464.a n = A025902 n

end A025902

/-! ## A025902.P5536611151958326705

`A029054(n+3)-A029071(n+3)`
-/

namespace A025902.P5536611151958326705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029054 (n + 3) - A029071 (n + 3)

end

end A025902.P5536611151958326705

namespace A025902

/-- `A029054(n+3)-A029071(n+3)` -/
def P5536611151958326705.Spec : Prop :=
  ∀ n, P5536611151958326705.a n = A025902 n

end A025902

/-! ## A025902.P315683651686938201

`A339823(3^A029425(n))`
-/

namespace A025902.P315683651686938201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339823 (SequenceMachineLib.roundAway ((3 : ℚ) ^ (A029425 n : ℤ))).toNat

end

end A025902.P315683651686938201

namespace A025902

/-- `A339823(3^A029425(n))` -/
def P315683651686938201.Spec : Prop :=
  ∀ n, P315683651686938201.a n = A025902 n

end A025902

/-!
# A025903: Expansion of 1/((1-x^6)*(1-x^8)*(1-x^11)).

The programs for A025903, the canonical program `A025903.P18217629675585073426` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025903 has offset 0).

The definition of A025903 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-x^6-x^8-x^11+x^14+x^17+x^19-x^25))` (program `A025903.P18217629675585073426`, by `A025903.P18217629675585073426.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025903.P18217629675585073426

`ogf(1/(1-x^6-x^8-x^11+x^14+x^17+x^19-x^25))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025903

/-- `ogf(1/(1-x^6-x^8-x^11+x^14+x^17+x^19-x^25))` -/
def P18217629675585073426.Spec : Prop :=
  ∀ n, P18217629675585073426.a n = A025903 n

theorem P18217629675585073426.correct : P18217629675585073426.Spec := by
  intro n
  simp only [A025903]

end A025903

/-! ## A025903.P17019426566369738079

`A025852(n)-a(n-3)` with `a(0)=1, a(1)=0, a(2)=0`
-/

namespace A025903.P17019426566369738079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0] fun n a =>
  A025852 n - a (n - 3)

end

end A025903.P17019426566369738079

namespace A025903

/-- `A025852(n)-a(n-3)` -/
def P17019426566369738079.Spec : Prop :=
  ∀ n, P17019426566369738079.a n = A025903 n

end A025903

/-! ## A025903.P4620717236917863113

`Δ[A029112(n-a(2%n))]` with `a(0)=0, a(1)=1`
-/

namespace A025903.P4620717236917863113
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  A029112 ((n : ℤ) - f1 (2 % n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025903.P4620717236917863113

namespace A025903

/-- `Δ[A029112(n-a(2%n))]` -/
def P4620717236917863113.Spec : Prop :=
  ∀ n, P4620717236917863113.a n = A025903 n

end A025903

/-! ## A025903.P8957239845675802544

`A025852(n)+A029072(n)-A029056(n)`
-/

namespace A025903.P8957239845675802544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025852 n + (A029072 n - A029056 n)

end

end A025903.P8957239845675802544

namespace A025903

/-- `A025852(n)+A029072(n)-A029056(n)` -/
def P8957239845675802544.Spec : Prop :=
  ∀ n, P8957239845675802544.a n = A025903 n

end A025903

/-! ## A025903.P15228911223654252242

`A029072(n)+A029163(n)-A029026(n)`
-/

namespace A025903.P15228911223654252242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029072 n + (A029163 n - A029026 n)

end

end A025903.P15228911223654252242

namespace A025903

/-- `A029072(n)+A029163(n)-A029026(n)` -/
def P15228911223654252242.Spec : Prop :=
  ∀ n, P15228911223654252242.a n = A025903 n

end A025903

/-! ## A025903.P73788024954177465

`A029112(n+1)-A029163(n+1)`
-/

namespace A025903.P73788024954177465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029112 (n + 1) - A029163 (n + 1)

end

end A025903.P73788024954177465

namespace A025903

/-- `A029112(n+1)-A029163(n+1)` -/
def P73788024954177465.Spec : Prop :=
  ∀ n, P73788024954177465.a n = A025903 n

end A025903

/-! ## A025903.P2092514950648592386

`A025822(n+2)-A025866(n+2)`
-/

namespace A025903.P2092514950648592386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025822 (n + 2) - A025866 (n + 2)

end

end A025903.P2092514950648592386

namespace A025903

/-- `A025822(n+2)-A025866(n+2)` -/
def P2092514950648592386.Spec : Prop :=
  ∀ n, P2092514950648592386.a n = A025903 n

end A025903

/-! ## A025903.P3623108150140763636

`A025925(A168197(n+1))`
-/

namespace A025903.P3623108150140763636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025925 (A168197 (n + 1)).toNat

end

end A025903.P3623108150140763636

namespace A025903

/-- `A025925(A168197(n+1))` -/
def P3623108150140763636.Spec : Prop :=
  ∀ n, P3623108150140763636.a n = A025903 n

end A025903

/-!
# A025904: Expansion of 1/((1-x^6)*(1-x^9)*(1-x^10)).

The programs for A025904, the canonical program `A025904.P12122939725241267314` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025904 has offset 0).

The definition of A025904 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-x^6-x^9-x^10+x^15+x^16+x^19-x^25))` (program `A025904.P12122939725241267314`, by `A025904.P12122939725241267314.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025904.P12122939725241267314

`ogf(1/(1-x^6-x^9-x^10+x^15+x^16+x^19-x^25))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025904

/-- `ogf(1/(1-x^6-x^9-x^10+x^15+x^16+x^19-x^25))` -/
def P12122939725241267314.Spec : Prop :=
  ∀ n, P12122939725241267314.a n = A025904 n

theorem P12122939725241267314.correct : P12122939725241267314.Spec := by
  intro n
  simp only [A025904]

end A025904

/-! ## A025904.P1396044321685693161

`A025854(n)-a(n-3)` with `a(0)=1, a(1)=0, a(2)=0`
-/

namespace A025904.P1396044321685693161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0] fun n a =>
  A025854 n - a (n - 3)

end

end A025904.P1396044321685693161

namespace A025904

/-- `A025854(n)-a(n-3)` -/
def P1396044321685693161.Spec : Prop :=
  ∀ n, P1396044321685693161.a n = A025904 n

end A025904

/-! ## A025904.P10160128310211328802

`A025924(abs(6-n))+A025924(n)`
-/

namespace A025904.P10160128310211328802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025924 |6 - (n : ℤ)|.toNat + A025924 n

end

end A025904.P10160128310211328802

namespace A025904

/-- `A025924(abs(6-n))+A025924(n)` -/
def P10160128310211328802.Spec : Prop :=
  ∀ n, P10160128310211328802.a n = A025904 n

end A025904

/-! ## A025904.P14524341039025396331

`A025865(n)+A025891(n)-A025862(n)`
-/

namespace A025904.P14524341039025396331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025865 n + (A025891 n - A025862 n)

end

end A025904.P14524341039025396331

namespace A025904

/-- `A025865(n)+A025891(n)-A025862(n)` -/
def P14524341039025396331.Spec : Prop :=
  ∀ n, P14524341039025396331.a n = A025904 n

end A025904

/-! ## A025904.P12772466653680074339

`A029221(n)+A029354(n)-A029188(n)`
-/

namespace A025904.P12772466653680074339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029221 n + (A029354 n - A029188 n)

end

end A025904.P12772466653680074339

namespace A025904

/-- `A029221(n)+A029354(n)-A029188(n)` -/
def P12772466653680074339.Spec : Prop :=
  ∀ n, P12772466653680074339.a n = A025904 n

end A025904

/-! ## A025904.P9899027691773050748

`Δ[A029080(n)-A029328(n)]`
-/

namespace A025904.P9899027691773050748
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029080 n - A029328 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025904.P9899027691773050748

namespace A025904

/-- `Δ[A029080(n)-A029328(n)]` -/
def P9899027691773050748.Spec : Prop :=
  ∀ n, P9899027691773050748.a n = A025904 n

end A025904

/-! ## A025904.P16615585329099087578

`A048766(A029429(n)²)`
-/

namespace A025904.P16615585329099087578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048766 (A029429 n ^ 2).toNat

end

end A025904.P16615585329099087578

namespace A025904

/-- `A048766(A029429(n)²)` -/
def P16615585329099087578.Spec : Prop :=
  ∀ n, P16615585329099087578.a n = A025904 n

end A025904

/-!
# A025905: Expansion of 1/((1-x^6)*(1-x^9)*(1-x^11)).

The programs for A025905, the canonical program `A025905.P18430707463643268642` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025905 has offset 0).

The definition of A025905 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-x^6-x^9-x^11+x^15+x^17+x^20-x^26))` (program `A025905.P18430707463643268642`, by `A025905.P18430707463643268642.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025905.P18430707463643268642

`ogf(1/(1-x^6-x^9-x^11+x^15+x^17+x^20-x^26))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025905

/-- `ogf(1/(1-x^6-x^9-x^11+x^15+x^17+x^20-x^26))` -/
def P18430707463643268642.Spec : Prop :=
  ∀ n, P18430707463643268642.a n = A025905 n

theorem P18430707463643268642.correct : P18430707463643268642.Spec := by
  intro n
  simp only [A025905]

end A025905

/-! ## A025905.P16596384045298763806

`A025855(n)-a(n-3)` with `a(0)=1, a(1)=0, a(2)=0`
-/

namespace A025905.P16596384045298763806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0] fun n a =>
  A025855 n - a (n - 3)

end

end A025905.P16596384045298763806

namespace A025905

/-- `A025855(n)-a(n-3)` -/
def P16596384045298763806.Spec : Prop :=
  ∀ n, P16596384045298763806.a n = A025905 n

end A025905

/-! ## A025905.P14789676173895335076

`A029114(n)+A029428(n)-A029113(n)`
-/

namespace A025905.P14789676173895335076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029114 n + (A029428 n - A029113 n)

end

end A025905.P14789676173895335076

namespace A025905

/-- `A029114(n)+A029428(n)-A029113(n)` -/
def P14789676173895335076.Spec : Prop :=
  ∀ n, P14789676173895335076.a n = A025905 n

end A025905

/-! ## A025905.P17848748967463654881

`Δ[A029113(n)-A029428(n)]`
-/

namespace A025905.P17848748967463654881
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029113 n - A029428 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025905.P17848748967463654881

namespace A025905

/-- `Δ[A029113(n)-A029428(n)]` -/
def P17848748967463654881.Spec : Prop :=
  ∀ n, P17848748967463654881.a n = A025905 n

end A025905

/-! ## A025905.P8430388334696185956

`Δ[∑[A025904(n)]-A029428(n)]`
-/

namespace A025905.P8430388334696185956
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025904 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - A029428 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025905.P8430388334696185956

namespace A025905

/-- `Δ[∑[A025904(n)]-A029428(n)]` -/
def P8430388334696185956.Spec : Prop :=
  ∀ n, P8430388334696185956.a n = A025905 n

end A025905

/-! ## A025905.P8936459224692567848

`A025904(n+1)-Δ[A029428(n)]`
-/

namespace A025905.P8936459224692567848
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029428 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025904 (n + 1) - (f1 (n + 1) - f1 n)

end

end A025905.P8936459224692567848

namespace A025905

/-- `A025904(n+1)-Δ[A029428(n)]` -/
def P8936459224692567848.Spec : Prop :=
  ∀ n, P8936459224692567848.a n = A025905 n

end A025905

/-! ## A025905.P17578732812153884034

`Δ[A029376(A020742(n))]`
-/

namespace A025905.P17578732812153884034
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029376 (A020742 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025905.P17578732812153884034

namespace A025905

/-- `Δ[A029376(A020742(n))]` -/
def P17578732812153884034.Spec : Prop :=
  ∀ n, P17578732812153884034.a n = A025905 n

end A025905

/-! ## A025905.P6815192115560464197

`Δ[A029376(A005408(n+3))]`
-/

namespace A025905.P6815192115560464197
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029376 (A005408 (n + 3)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025905.P6815192115560464197

namespace A025905

/-- `Δ[A029376(A005408(n+3))]` -/
def P6815192115560464197.Spec : Prop :=
  ∀ n, P6815192115560464197.a n = A025905 n

end A025905

/-! ## A025905.P13279360840287497349

`A029302(n)-A029302(A025581(A005893(n)))`
-/

namespace A025905.P13279360840287497349
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029302 n - A029302 (A025581 (A005893 n).toNat).toNat

end

end A025905.P13279360840287497349

namespace A025905

/-- `A029302(n)-A029302(A025581(A005893(n)))` -/
def P13279360840287497349.Spec : Prop :=
  ∀ n, P13279360840287497349.a n = A025905 n

end A025905

/-!
# A025906: Expansion of 1/((1-x^6)*(1-x^10)*(1-x^11)).

The programs for A025906, the canonical program `A025906.P14339039991158615344` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025906 has offset 0).

The definition of A025906 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-x^6-x^10-x^11+x^16+x^17+x^21-x^27))` (program `A025906.P14339039991158615344`, by `A025906.P14339039991158615344.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025906.P14339039991158615344

`ogf(1/(1-x^6-x^10-x^11+x^16+x^17+x^21-x^27))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025906

/-- `ogf(1/(1-x^6-x^10-x^11+x^16+x^17+x^21-x^27))` -/
def P14339039991158615344.Spec : Prop :=
  ∀ n, P14339039991158615344.a n = A025906 n

theorem P14339039991158615344.correct : P14339039991158615344.Spec := by
  intro n
  simp only [A025906]

end A025906

/-! ## A025906.P11657492032312038402

`A025856(n)-a(n-3)` with `a(0)=1, a(1)=0, a(2)=0`
-/

namespace A025906.P11657492032312038402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0] fun n a =>
  A025856 n - a (n - 3)

end

end A025906.P11657492032312038402

namespace A025906

/-- `A025856(n)-a(n-3)` -/
def P11657492032312038402.Spec : Prop :=
  ∀ n, P11657492032312038402.a n = A025906 n

end A025906

/-! ## A025906.P10640818763905870063

`A025926(abs(6-n))+A025926(n)`
-/

namespace A025906.P10640818763905870063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025926 |6 - (n : ℤ)|.toNat + A025926 n

end

end A025906.P10640818763905870063

namespace A025906

/-- `A025926(abs(6-n))+A025926(n)` -/
def P10640818763905870063.Spec : Prop :=
  ∀ n, P10640818763905870063.a n = A025906 n

end A025906

/-! ## A025906.P6070400713906164208

`A029115(n)+A029428(n)-A029114(n)`
-/

namespace A025906.P6070400713906164208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029115 n + (A029428 n - A029114 n)

end

end A025906.P6070400713906164208

namespace A025906

/-- `A029115(n)+A029428(n)-A029114(n)` -/
def P6070400713906164208.Spec : Prop :=
  ∀ n, P6070400713906164208.a n = A025906 n

/-- Found by the tactic `unfold_references`. -/
theorem P6070400713906164208.correct : P6070400713906164208.Spec := by
  sequence_tactic Tactics.unfold_references [A025906] [A025906.P6070400713906164208.a, A025906.P14339039991158615344.a] [A029114, A029114.P4067577314729886120.a, A029115, A029115.P11935386197220723866.a, A029428, A029428.P15062183357670920441.a] {features := []}

end A025906

/-! ## A025906.P8208437954112634286

`Δ[A029103(n)-A029390(n)]`
-/

namespace A025906.P8208437954112634286
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029103 n - A029390 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025906.P8208437954112634286

namespace A025906

/-- `Δ[A029103(n)-A029390(n)]` -/
def P8208437954112634286.Spec : Prop :=
  ∀ n, P8208437954112634286.a n = A025906 n

end A025906

/-! ## A025906.P18411504636313454687

`Δ[A029114(n)-A029428(n)]`
-/

namespace A025906.P18411504636313454687
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029114 n - A029428 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025906.P18411504636313454687

namespace A025906

/-- `Δ[A029114(n)-A029428(n)]` -/
def P18411504636313454687.Spec : Prop :=
  ∀ n, P18411504636313454687.a n = A025906 n

end A025906

/-! ## A025906.P17018214511701681018

`Δ[∑[A025905(n)]-A029428(n)]`
-/

namespace A025906.P17018214511701681018
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025905 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - A029428 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025906.P17018214511701681018

namespace A025906

/-- `Δ[∑[A025905(n)]-A029428(n)]` -/
def P17018214511701681018.Spec : Prop :=
  ∀ n, P17018214511701681018.a n = A025906 n

end A025906

/-! ## A025906.P10579210217602421947

`A025905(n+1)-Δ[A029428(n)]`
-/

namespace A025906.P10579210217602421947
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029428 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025905 (n + 1) - (f1 (n + 1) - f1 n)

end

end A025906.P10579210217602421947

namespace A025906

/-- `A025905(n+1)-Δ[A029428(n)]` -/
def P10579210217602421947.Spec : Prop :=
  ∀ n, P10579210217602421947.a n = A025906 n

end A025906

/-! ## A025906.P12402664945502857143

`A025905(n+1)+A025905(n)-A025904(n+1)`
-/

namespace A025906.P12402664945502857143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025905 (n + 1) + (A025905 n - A025904 (n + 1))

end

end A025906.P12402664945502857143

namespace A025906

/-- `A025905(n+1)+A025905(n)-A025904(n+1)` -/
def P12402664945502857143.Spec : Prop :=
  ∀ n, P12402664945502857143.a n = A025906 n

end A025906

/-! ## A025906.P327751896623735978

`A029103(n+5)-A029115(n+5)+A029115(n)-A029103(n)`
-/

namespace A025906.P327751896623735978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029103 (n + 5) - A029115 (n + 5) + (A029115 n - A029103 n)

end

end A025906.P327751896623735978

namespace A025906

/-- `A029103(n+5)-A029115(n+5)+A029115(n)-A029103(n)` -/
def P327751896623735978.Spec : Prop :=
  ∀ n, P327751896623735978.a n = A025906 n

end A025906

/-! ## A025906.P11053294488214640088

`Δ[A029103(n)-(A029103(n+5)-A029115(n+5))]`
-/

namespace A025906.P11053294488214640088
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029103 n - (A029103 (n + 5) - A029115 (n + 5))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025906.P11053294488214640088

namespace A025906

/-- `Δ[A029103(n)-(A029103(n+5)-A029115(n+5))]` -/
def P11053294488214640088.Spec : Prop :=
  ∀ n, P11053294488214640088.a n = A025906 n

end A025906

/-!
# A025907: Expansion of 1/((1-x^6)*(1-x^11)*(1-x^12)).

The programs for A025907, the canonical program `A025907.P12793639154697755668` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025907 has offset 0).

The definition of A025907 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A025907.P8297942731583186805

`A025858(n)-a(n-3)` with `a(0)=1, a(1)=0, a(2)=0`
-/

namespace A025907.P8297942731583186805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0] fun n a =>
  A025858 n - a (n - 3)

end

end A025907.P8297942731583186805

namespace A025907

/-- `A025858(n)-a(n-3)` -/
def P8297942731583186805.Spec : Prop :=
  ∀ n, P8297942731583186805.a n = A025907 n

end A025907

/-! ## A025907.P12793639154697755668

`A025783(n)+A025881(n)-A025781(n)`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A025907

/-- `A025783(n)+A025881(n)-A025781(n)` -/
def P12793639154697755668.Spec : Prop :=
  ∀ n, P12793639154697755668.a n = A025907 n

theorem P12793639154697755668.correct : P12793639154697755668.Spec := by
  intro n
  simp only [A025907]

end A025907

/-! ## A025907.P9580405549768645942

`A025881(n)+A025917(n)-A025885(n)`
-/

namespace A025907.P9580405549768645942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025881 n + (A025917 n - A025885 n)

end

end A025907.P9580405549768645942

namespace A025907

/-- `A025881(n)+A025917(n)-A025885(n)` -/
def P9580405549768645942.Spec : Prop :=
  ∀ n, P9580405549768645942.a n = A025907 n

end A025907

/-! ## A025907.P9665192612631759616

`A029225(n)+A029431(n)-A029224(n)`
-/

namespace A025907.P9665192612631759616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029225 n + (A029431 n - A029224 n)

end

end A025907.P9665192612631759616

namespace A025907

/-- `A029225(n)+A029431(n)-A029224(n)` -/
def P9665192612631759616.Spec : Prop :=
  ∀ n, P9665192612631759616.a n = A025907 n

/-- Found by the tactic `unfold_references`. -/
theorem P9665192612631759616.correct : P9665192612631759616.Spec := by
  sequence_tactic Tactics.unfold_references [A025907] [A025907.P9665192612631759616.a, A025907.P12793639154697755668.a] [A025781, A025781.P7662789883593314095.a, A025783, A025783.P15062552760523704649.a, A025881, A025881.P15100123725397875390.a, A029224, A029224.P11078861318480278839.a, A029225, A029225.P16486130044195142611.a, A029431, A029431.P15634929436894288519.a, A029116, A029116.P2286183440171770193.f1, A029116.P2286183440171770193.a, A029357, A029357.P1479724606091517717.a, A029295, A029295.P6904684891100908360.a, A029303, A029303.P996504278850235236.a, A029349, A029349.P5476095844287341884.a, A029311, A029311.P11942994698236464024.a, A029355, A029355.P10567033194552355608.a, A029363, A029363.P5892090971847677782.a] {features := []}

end A025907

/-! ## A025907.P6258286128174657723

`A029116(n+1)-A029170(n+1)`
-/

namespace A025907.P6258286128174657723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029116 (n + 1) - A029170 (n + 1)

end

end A025907.P6258286128174657723

namespace A025907

/-- `A029116(n+1)-A029170(n+1)` -/
def P6258286128174657723.Spec : Prop :=
  ∀ n, P6258286128174657723.a n = A025907 n

end A025907

/-! ## A025907.P1016433748967306916

`A025906(n+2)+A029431(n)-A029431(n+2)`
-/

namespace A025907.P1016433748967306916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025906 (n + 2) + (A029431 n - A029431 (n + 2))

end

end A025907.P1016433748967306916

namespace A025907

/-- `A025906(n+2)+A029431(n)-A029431(n+2)` -/
def P1016433748967306916.Spec : Prop :=
  ∀ n, P1016433748967306916.a n = A025907 n

end A025907

/-!
# A025908: Expansion of 1/((1-x^7)*(1-x^8)*(1-x^9)).

The programs for A025908, the canonical program `A025908.P3617108990912652407` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025908 has offset 0).

The definition of A025908 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-x^7-x^8-x^9+x^15+x^16+x^17-x^24))` (program `A025908.P3617108990912652407`, by `A025908.P3617108990912652407.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025908.P3617108990912652407

`ogf(1/(1-x^7-x^8-x^9+x^15+x^16+x^17-x^24))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025908

/-- `ogf(1/(1-x^7-x^8-x^9+x^15+x^16+x^17-x^24))` -/
def P3617108990912652407.Spec : Prop :=
  ∀ n, P3617108990912652407.a n = A025908 n

theorem P3617108990912652407.correct : P3617108990912652407.Spec := by
  intro n
  simp only [A025908]

end A025908

/-! ## A025908.P14471496361676503405

`A025868(n)-a(n-4)` with `a(0)=1, a(1)=0, a(2)=0, a(3)=0`
-/

namespace A025908.P14471496361676503405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0, 0] fun n a =>
  A025868 n - a (n - 4)

end

end A025908.P14471496361676503405

namespace A025908

/-- `A025868(n)-a(n-4)` -/
def P14471496361676503405.Spec : Prop :=
  ∀ n, P14471496361676503405.a n = A025908 n

end A025908

/-! ## A025908.P732249263671212484

`A029020(n)+A029413(n)-A029018(n)`
-/

namespace A025908.P732249263671212484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029020 n + (A029413 n - A029018 n)

end

end A025908.P732249263671212484

namespace A025908

/-- `A029020(n)+A029413(n)-A029018(n)` -/
def P732249263671212484.Spec : Prop :=
  ∀ n, P732249263671212484.a n = A025908 n

end A025908

/-! ## A025908.P17980783516684433848

`A029306(n)+A029413(n)-A029292(n)`
-/

namespace A025908.P17980783516684433848
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029306 n + (A029413 n - A029292 n)

end

end A025908.P17980783516684433848

namespace A025908

/-- `A029306(n)+A029413(n)-A029292(n)` -/
def P17980783516684433848.Spec : Prop :=
  ∀ n, P17980783516684433848.a n = A025908 n

end A025908

/-! ## A025908.P5288162176478327823

`A025902(n+1)+A025898(n)-A025897(n+1)`
-/

namespace A025908.P5288162176478327823
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025902 (n + 1) + (A025898 n - A025897 (n + 1))

end

end A025908.P5288162176478327823

namespace A025908

/-- `A025902(n+1)+A025898(n)-A025897(n+1)` -/
def P5288162176478327823.Spec : Prop :=
  ∀ n, P5288162176478327823.a n = A025908 n

end A025908

/-! ## A025908.P13839052797700110908

`A025902(n+1)+A025902(n)-A025898(n+1)`
-/

namespace A025908.P13839052797700110908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025902 (n + 1) + (A025902 n - A025898 (n + 1))

end

end A025908.P13839052797700110908

namespace A025908

/-- `A025902(n+1)+A025902(n)-A025898(n+1)` -/
def P13839052797700110908.Spec : Prop :=
  ∀ n, P13839052797700110908.a n = A025908 n

end A025908

/-! ## A025908.P15811085772708036321

`A025868(n+4)+A029359(n)-A029359(n+4)`
-/

namespace A025908.P15811085772708036321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025868 (n + 4) + (A029359 n - A029359 (n + 4))

end

end A025908.P15811085772708036321

namespace A025908

/-- `A025868(n+4)+A029359(n)-A029359(n+4)` -/
def P15811085772708036321.Spec : Prop :=
  ∀ n, P15811085772708036321.a n = A025908 n

end A025908

/-! ## A025908.P12393113481453944059

`A025923(∩[A088476(n+1)+1, A088476(n+1)])`
-/

namespace A025908.P12393113481453944059
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088476 (n + 1) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088476 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025923 (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n)

end

end A025908.P12393113481453944059

namespace A025908

/-- `A025923(∩[A088476(n+1)+1, A088476(n+1)])` -/
def P12393113481453944059.Spec : Prop :=
  ∀ n, P12393113481453944059.a n = A025908 n

end A025908

/-!
# A025909: Expansion of 1/((1-x^7)*(1-x^8)*(1-x^10)).

The programs for A025909, the canonical program `A025909.P12063520248575394123` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025909 has offset 0).

The definition of A025909 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-x^7-x^8-x^10+x^15+x^17+x^18-x^25))` (program `A025909.P12063520248575394123`, by `A025909.P12063520248575394123.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025909.P12063520248575394123

`ogf(1/(1-x^7-x^8-x^10+x^15+x^17+x^18-x^25))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025909

/-- `ogf(1/(1-x^7-x^8-x^10+x^15+x^17+x^18-x^25))` -/
def P12063520248575394123.Spec : Prop :=
  ∀ n, P12063520248575394123.a n = A025909 n

theorem P12063520248575394123.correct : P12063520248575394123.Spec := by
  intro n
  simp only [A025909]

end A025909

/-! ## A025909.P2062600259352315993

`A025882(n)-a(n-5)` with `a(0)=1, a(1)=0, a(2)=0, a(3)=0, a(4)=0`
-/

namespace A025909.P2062600259352315993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0, 0, 0] fun n a =>
  A025882 n - a (n - 5)

end

end A025909.P2062600259352315993

namespace A025909

/-- `A025882(n)-a(n-5)` -/
def P2062600259352315993.Spec : Prop :=
  ∀ n, P2062600259352315993.a n = A025909 n

end A025909

/-! ## A025909.P10421840503434802307

`A025808(n)+A025845(n)-A025799(n)`
-/

namespace A025909.P10421840503434802307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025808 n + (A025845 n - A025799 n)

end

end A025909.P10421840503434802307

namespace A025909

/-- `A025808(n)+A025845(n)-A025799(n)` -/
def P10421840503434802307.Spec : Prop :=
  ∀ n, P10421840503434802307.a n = A025909 n

end A025909

/-! ## A025909.P530563951547437903

`A025845(n)+A025888(n)-A025838(n)`
-/

namespace A025909.P530563951547437903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025845 n + (A025888 n - A025838 n)

end

end A025909.P530563951547437903

namespace A025909

/-- `A025845(n)+A025888(n)-A025838(n)` -/
def P530563951547437903.Spec : Prop :=
  ∀ n, P530563951547437903.a n = A025909 n

end A025909

/-! ## A025909.P4164755914036031000

`A029360(n)+A029414(n)-A029347(n)`
-/

namespace A025909.P4164755914036031000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029360 n + (A029414 n - A029347 n)

end

end A025909.P4164755914036031000

namespace A025909

/-- `A029360(n)+A029414(n)-A029347(n)` -/
def P4164755914036031000.Spec : Prop :=
  ∀ n, P4164755914036031000.a n = A025909 n

end A025909

/-! ## A025909.P1029356664409059119

`A025902(n+1)+A025904(n)-A025899(n+1)`
-/

namespace A025909.P1029356664409059119
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025902 (n + 1) + (A025904 n - A025899 (n + 1))

end

end A025909.P1029356664409059119

namespace A025909

/-- `A025902(n+1)+A025904(n)-A025899(n+1)` -/
def P1029356664409059119.Spec : Prop :=
  ∀ n, P1029356664409059119.a n = A025909 n

end A025909

/-! ## A025909.P17405334670495311494

`A025845(n)-A025893(A001651(n+1))`
-/

namespace A025909.P17405334670495311494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025845 n - A025893 (A001651 (n + 1)).toNat

end

end A025909.P17405334670495311494

namespace A025909

/-- `A025845(n)-A025893(A001651(n+1))` -/
def P17405334670495311494.Spec : Prop :=
  ∀ n, P17405334670495311494.a n = A025909 n

end A025909

/-!
# A025910: Expansion of 1/((1-x^7)*(1-x^8)*(1-x^11)).

The programs for A025910, the canonical program `A025910.P520761498605751391` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025910 has offset 0).

The definition of A025910 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-x^7-x^8-x^11+x^15+x^18+x^19-x^26))` (program `A025910.P520761498605751391`, by `A025910.P520761498605751391.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025910.P520761498605751391

`ogf(1/(1-x^7-x^8-x^11+x^15+x^18+x^19-x^26))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025910

/-- `ogf(1/(1-x^7-x^8-x^11+x^15+x^18+x^19-x^26))` -/
def P520761498605751391.Spec : Prop :=
  ∀ n, P520761498605751391.a n = A025910 n

theorem P520761498605751391.correct : P520761498605751391.Spec := by
  intro n
  simp only [A025910]

end A025910

/-! ## A025910.P2401747543318798839

`A029119(n)+A029415(n)-A029112(n)`
-/

namespace A025910.P2401747543318798839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029119 n + (A029415 n - A029112 n)

end

end A025910.P2401747543318798839

namespace A025910

/-- `A029119(n)+A029415(n)-A029112(n)` -/
def P2401747543318798839.Spec : Prop :=
  ∀ n, P2401747543318798839.a n = A025910 n

end A025910

/-! ## A025910.P2987843429361271316

`A029395(n)+A029415(n)-A029378(n)`
-/

namespace A025910.P2987843429361271316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029395 n + (A029415 n - A029378 n)

end

end A025910.P2987843429361271316

namespace A025910

/-- `A029395(n)+A029415(n)-A029378(n)` -/
def P2987843429361271316.Spec : Prop :=
  ∀ n, P2987843429361271316.a n = A025910 n

end A025910

/-! ## A025910.P16670408907931187840

`Δ[A029112(n)-A029415(n)]`
-/

namespace A025910.P16670408907931187840
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029112 n - A029415 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025910.P16670408907931187840

namespace A025910

/-- `Δ[A029112(n)-A029415(n)]` -/
def P16670408907931187840.Spec : Prop :=
  ∀ n, P16670408907931187840.a n = A025910 n

end A025910

/-! ## A025910.P8225190352333043347

`A025903(n+1)+A025903(n)-A025900(n+1)`
-/

namespace A025910.P8225190352333043347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025903 (n + 1) + (A025903 n - A025900 (n + 1))

end

end A025910.P8225190352333043347

namespace A025910

/-- `A025903(n+1)+A025903(n)-A025900(n+1)` -/
def P8225190352333043347.Spec : Prop :=
  ∀ n, P8225190352333043347.a n = A025910 n

end A025910

/-! ## A025910.P14098757324321157083

`A029228(n+2)+A029228(n)-A029184(n+2)`
-/

namespace A025910.P14098757324321157083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029228 (n + 2) + (A029228 n - A029184 (n + 2))

end

end A025910.P14098757324321157083

namespace A025910

/-- `A029228(n+2)+A029228(n)-A029184(n+2)` -/
def P14098757324321157083.Spec : Prop :=
  ∀ n, P14098757324321157083.a n = A025910 n

end A025910

/-! ## A025910.P873422627126102925

`A029119(n+8)-(A168201(n+8)+A029119(n+7))`
-/

namespace A025910.P873422627126102925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029119 (n + 8) - (A168201 (n + 8) + A029119 (n + 7))

end

end A025910.P873422627126102925

namespace A025910

/-- `A029119(n+8)-(A168201(n+8)+A029119(n+7))` -/
def P873422627126102925.Spec : Prop :=
  ∀ n, P873422627126102925.a n = A025910 n

end A025910

/-!
# A025911: Expansion of 1/((1-x^7)*(1-x^8)*(1-x^12)).

The programs for A025911, the canonical program `A025911.P13384529438674371776` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025911 has offset 0).

The definition of A025911 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-x^7-x^8-x^12+x^15+x^19+x^20-x^27))` (program `A025911.P13384529438674371776`, by `A025911.P13384529438674371776.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025911.P13384529438674371776

`ogf(1/(1-x^7-x^8-x^12+x^15+x^19+x^20-x^27))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025911

/-- `ogf(1/(1-x^7-x^8-x^12+x^15+x^19+x^20-x^27))` -/
def P13384529438674371776.Spec : Prop :=
  ∀ n, P13384529438674371776.a n = A025911 n

theorem P13384529438674371776.correct : P13384529438674371776.Spec := by
  intro n
  simp only [A025911]

end A025911

/-! ## A025911.P17129638192487173258

`A008622(A056000(n)%(A008619(n)+3))`
-/

namespace A025911.P17129638192487173258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008622 (Int.tmod (A056000 n) (A008619 n + 3)).toNat

end

end A025911.P17129638192487173258

namespace A025911

/-- `A008622(A056000(n)%(A008619(n)+3))` -/
def P17129638192487173258.Spec : Prop :=
  ∀ n, P17129638192487173258.a n = A025911 n

end A025911

/-! ## A025911.P12842797475651674521

`A025853(n)+A025882(n)-A025840(n)`
-/

namespace A025911.P12842797475651674521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025853 n + (A025882 n - A025840 n)

end

end A025911.P12842797475651674521

namespace A025911

/-- `A025853(n)+A025882(n)-A025840(n)` -/
def P12842797475651674521.Spec : Prop :=
  ∀ n, P12842797475651674521.a n = A025911 n

end A025911

/-! ## A025911.P938782849804578419

`A025871(n)+A029214(n)-A029185(n)`
-/

namespace A025911.P938782849804578419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025871 n + (A029214 n - A029185 n)

end

end A025911.P938782849804578419

namespace A025911

/-- `A025871(n)+A029214(n)-A029185(n)` -/
def P938782849804578419.Spec : Prop :=
  ∀ n, P938782849804578419.a n = A025911 n

end A025911

/-! ## A025911.P9185634020037921826

`A029229(n+2)-A029347(n+2)`
-/

namespace A025911.P9185634020037921826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029229 (n + 2) - A029347 (n + 2)

end

end A025911.P9185634020037921826

namespace A025911

/-- `A029229(n+2)-A029347(n+2)` -/
def P9185634020037921826.Spec : Prop :=
  ∀ n, P9185634020037921826.a n = A025911 n

end A025911

/-! ## A025911.P17026830521331781411

`A029120(n+3)+A029120(n)-A029077(n+3)`
-/

namespace A025911.P17026830521331781411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029120 (n + 3) + (A029120 n - A029077 (n + 3))

end

end A025911.P17026830521331781411

namespace A025911

/-- `A029120(n+3)+A029120(n)-A029077(n+3)` -/
def P17026830521331781411.Spec : Prop :=
  ∀ n, P17026830521331781411.a n = A025911 n

end A025911

/-! ## A025911.P15767812304807665548

`Δ[A029077(n+3)-A029120(n+3)]`
-/

namespace A025911.P15767812304807665548
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029077 (n + 3) - A029120 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025911.P15767812304807665548

namespace A025911

/-- `Δ[A029077(n+3)-A029120(n+3)]` -/
def P15767812304807665548.Spec : Prop :=
  ∀ n, P15767812304807665548.a n = A025911 n

end A025911

/-!
# A025912: Expansion of 1/((1-x^7)*(1-x^9)*(1-x^10)).

The programs for A025912, the canonical program `A025912.P16762297053114833622` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025912 has offset 0).

The definition of A025912 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-x^7-x^9-x^10+x^16+x^17+x^19-x^26))` (program `A025912.P16762297053114833622`, by `A025912.P16762297053114833622.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025912.P16762297053114833622

`ogf(1/(1-x^7-x^9-x^10+x^16+x^17+x^19-x^26))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025912

/-- `ogf(1/(1-x^7-x^9-x^10+x^16+x^17+x^19-x^26))` -/
def P16762297053114833622.Spec : Prop :=
  ∀ n, P16762297053114833622.a n = A025912 n

theorem P16762297053114833622.correct : P16762297053114833622.Spec := by
  intro n
  simp only [A025912]

end A025912

/-! ## A025912.P8134843104660562179

`A025883(n)-a(n-5)` with `a(0)=1, a(1)=0, a(2)=0, a(3)=0, a(4)=0`
-/

namespace A025912.P8134843104660562179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0, 0, 0] fun n a =>
  A025883 n - a (n - 5)

end

end A025912.P8134843104660562179

namespace A025912

/-- `A025883(n)-a(n-5)` -/
def P8134843104660562179.Spec : Prop :=
  ∀ n, P8134843104660562179.a n = A025912 n

end A025912

/-! ## A025912.P36905649138945823

`A025909(n+1)+A025909(n)-A025908(n+1)`
-/

namespace A025912.P36905649138945823
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025909 (n + 1) + (A025909 n - A025908 (n + 1))

end

end A025912.P36905649138945823

namespace A025912

/-- `A025909(n+1)+A025909(n)-A025908(n+1)` -/
def P36905649138945823.Spec : Prop :=
  ∀ n, P36905649138945823.a n = A025912 n

end A025912

/-! ## A025912.P6627142362068778720

`A025925(A037475(n)%A061949(n+1))`
-/

namespace A025912.P6627142362068778720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025925 (Int.tmod (A037475 n) (A061949 (n + 1))).toNat

end

end A025912.P6627142362068778720

namespace A025912

/-- `A025925(A037475(n)%A061949(n+1))` -/
def P6627142362068778720.Spec : Prop :=
  ∀ n, P6627142362068778720.a n = A025912 n

end A025912

/-!
# A025913: Expansion of 1/((1-x^7)*(1-x^9)*(1-x^11)).

The programs for A025913, the canonical program `A025913.P6872223754574144002` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025913 has offset 0).

The definition of A025913 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-x^7-x^9-x^11+x^16+x^18+x^20-x^27))` (program `A025913.P6872223754574144002`, by `A025913.P6872223754574144002.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025913.P6872223754574144002

`ogf(1/(1-x^7-x^9-x^11+x^16+x^18+x^20-x^27))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025913

/-- `ogf(1/(1-x^7-x^9-x^11+x^16+x^18+x^20-x^27))` -/
def P6872223754574144002.Spec : Prop :=
  ∀ n, P6872223754574144002.a n = A025913 n

theorem P6872223754574144002.correct : P6872223754574144002.Spec := by
  intro n
  simp only [A025913]

end A025913

/-! ## A025913.P13843869417188277868

`A025868(n)+A025892(n)-A025863(n)`
-/

namespace A025913.P13843869417188277868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025868 n + (A025892 n - A025863 n)

end

end A025913.P13843869417188277868

namespace A025913

/-- `A025868(n)+A025892(n)-A025863(n)` -/
def P13843869417188277868.Spec : Prop :=
  ∀ n, P13843869417188277868.a n = A025913 n

end A025913

/-! ## A025913.P2528342812554696090

`A025817(n)+A168201(n)-A025819(n)`
-/

namespace A025913.P2528342812554696090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025817 n + (A168201 n - A025819 n)

end

end A025913.P2528342812554696090

namespace A025913

/-- `A025817(n)+A168201(n)-A025819(n)` -/
def P2528342812554696090.Spec : Prop :=
  ∀ n, P2528342812554696090.a n = A025913 n

end A025913

/-! ## A025913.P14260998183827195261

`Δ[∑[A025912(n)]-A029438(n)]`
-/

namespace A025913.P14260998183827195261
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025912 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - A029438 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025913.P14260998183827195261

namespace A025913

/-- `Δ[∑[A025912(n)]-A029438(n)]` -/
def P14260998183827195261.Spec : Prop :=
  ∀ n, P14260998183827195261.a n = A025913 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14260998183827195261.correct : P14260998183827195261.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025913] [A025913.P14260998183827195261.f2, A025913.P14260998183827195261.f1, A025913.P14260998183827195261.a, A025913.P6872223754574144002.a] [A025912, A025912.P16762297053114833622.a, A029438, A029438.P11031953031316890893.f1, A029438.P11031953031316890893.a]

end A025913

/-! ## A025913.P16695202551572775801

`A025912(n+1)-Δ[A029438(n)]`
-/

namespace A025913.P16695202551572775801
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029438 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025912 (n + 1) - (f1 (n + 1) - f1 n)

end

end A025913.P16695202551572775801

namespace A025913

/-- `A025912(n+1)-Δ[A029438(n)]` -/
def P16695202551572775801.Spec : Prop :=
  ∀ n, P16695202551572775801.a n = A025913 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16695202551572775801.correct : P16695202551572775801.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025913] [A025913.P16695202551572775801.f1, A025913.P16695202551572775801.a, A025913.P6872223754574144002.a] [A025912, A025912.P16762297053114833622.a, A029438, A029438.P11031953031316890893.f1, A029438.P11031953031316890893.a]

end A025913

/-! ## A025913.P18226156297481958291

`A025817(n)-Δ[A029228(2*n+1)]`
-/

namespace A025913.P18226156297481958291
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029228 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025817 n - (f1 (n + 1) - f1 n)

end

end A025913.P18226156297481958291

namespace A025913

/-- `A025817(n)-Δ[A029228(2*n+1)]` -/
def P18226156297481958291.Spec : Prop :=
  ∀ n, P18226156297481958291.a n = A025913 n

end A025913

/-!
# A025914: Expansion of 1/((1-x^7)*(1-x^9)*(1-x^12)).

The programs for A025914, the canonical program `A025914.P10374659836394469038` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025914 has offset 0).

The definition of A025914 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-x^7-x^9-x^12+x^16+x^19+x^21-x^28))` (program `A025914.P10374659836394469038`, by `A025914.P10374659836394469038.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025914.P10374659836394469038

`ogf(1/(1-x^7-x^9-x^12+x^16+x^19+x^21-x^28))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025914

/-- `ogf(1/(1-x^7-x^9-x^12+x^16+x^19+x^21-x^28))` -/
def P10374659836394469038.Spec : Prop :=
  ∀ n, P10374659836394469038.a n = A025914 n

theorem P10374659836394469038.correct : P10374659836394469038.Spec := by
  intro n
  simp only [A025914]

end A025914

/-! ## A025914.P2858219896592706963

`A025874(n)+A025883(n)-A025864(n)`
-/

namespace A025914.P2858219896592706963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025874 n + (A025883 n - A025864 n)

end

end A025914.P2858219896592706963

namespace A025914

/-- `A025874(n)+A025883(n)-A025864(n)` -/
def P2858219896592706963.Spec : Prop :=
  ∀ n, P2858219896592706963.a n = A025914 n

end A025914

/-! ## A025914.P12939978900474701397

`Δ[∑[A025913(n)]-A029440(n)]`
-/

namespace A025914.P12939978900474701397
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025913 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - A029440 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025914.P12939978900474701397

namespace A025914

/-- `Δ[∑[A025913(n)]-A029440(n)]` -/
def P12939978900474701397.Spec : Prop :=
  ∀ n, P12939978900474701397.a n = A025914 n

end A025914

/-! ## A025914.P9193182169788582531

`A025913(n+1)-Δ[A029440(n)]`
-/

namespace A025914.P9193182169788582531
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029440 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025913 (n + 1) - (f1 (n + 1) - f1 n)

end

end A025914.P9193182169788582531

namespace A025914

/-- `A025913(n+1)-Δ[A029440(n)]` -/
def P9193182169788582531.Spec : Prop :=
  ∀ n, P9193182169788582531.a n = A025914 n

end A025914

/-! ## A025914.P2030534644241431207

`A250120(n)%A091090(A080540(n))`
-/

namespace A025914.P2030534644241431207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A250120 n) (A091090 (A080540 n).toNat)

end

end A025914.P2030534644241431207

namespace A025914

/-- `A250120(n)%A091090(A080540(n))` -/
def P2030534644241431207.Spec : Prop :=
  ∀ n, P2030534644241431207.a n = A025914 n

end A025914

/-!
# A025915: Expansion of 1/((1-x^7)*(1-x^10)*(1-x^11)).

The programs for A025915, the canonical program `A025915.P13939719570472145814` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025915 has offset 0).

The definition of A025915 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-x^7-x^10-x^11+x^17+x^18+x^21-x^28))` (program `A025915.P13939719570472145814`, by `A025915.P13939719570472145814.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025915.P13939719570472145814

`ogf(1/(1-x^7-x^10-x^11+x^17+x^18+x^21-x^28))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025915

/-- `ogf(1/(1-x^7-x^10-x^11+x^17+x^18+x^21-x^28))` -/
def P13939719570472145814.Spec : Prop :=
  ∀ n, P13939719570472145814.a n = A025915 n

theorem P13939719570472145814.correct : P13939719570472145814.Spec := by
  intro n
  simp only [A025915]

end A025915

/-! ## A025915.P13800332074688964784

`A029400(n)+A029420(n)-A029380(n)`
-/

namespace A025915.P13800332074688964784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029400 n + (A029420 n - A029380 n)

end

end A025915.P13800332074688964784

namespace A025915

/-- `A029400(n)+A029420(n)-A029380(n)` -/
def P13800332074688964784.Spec : Prop :=
  ∀ n, P13800332074688964784.a n = A025915 n

end A025915

/-! ## A025915.P16219082137111257874

`Δ[∑[A025913(n)]-A029438(n)]`
-/

namespace A025915.P16219082137111257874
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025913 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - A029438 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025915.P16219082137111257874

namespace A025915

/-- `Δ[∑[A025913(n)]-A029438(n)]` -/
def P16219082137111257874.Spec : Prop :=
  ∀ n, P16219082137111257874.a n = A025915 n

end A025915

/-! ## A025915.P1448303374291817109

`A025913(n+1)-Δ[A029438(n)]`
-/

namespace A025915.P1448303374291817109
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029438 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025913 (n + 1) - (f1 (n + 1) - f1 n)

end

end A025915.P1448303374291817109

namespace A025915

/-- `A025913(n+1)-Δ[A029438(n)]` -/
def P1448303374291817109.Spec : Prop :=
  ∀ n, P1448303374291817109.a n = A025915 n

end A025915

/-! ## A025915.P6701833277571123126

`A025913(n+1)+A025913(n)-A025912(n+1)`
-/

namespace A025915.P6701833277571123126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025913 (n + 1) + (A025913 n - A025912 (n + 1))

end

end A025915.P6701833277571123126

namespace A025915

/-- `A025913(n+1)+A025913(n)-A025912(n+1)` -/
def P6701833277571123126.Spec : Prop :=
  ∀ n, P6701833277571123126.a n = A025915 n

end A025915

/-!
# A025916: Expansion of 1/((1-x^7)*(1-x^10)*(1-x^12)).

The programs for A025916, the canonical program `A025916.P2083996258895106641` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025916 has offset 0).

The definition of A025916 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A025916.P13418004676990167710

`A025886(n)+A029108(n)-A029095(n)`
-/

namespace A025916.P13418004676990167710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025886 n + (A029108 n - A029095 n)

end

end A025916.P13418004676990167710

namespace A025916

/-- `A025886(n)+A029108(n)-A029095(n)` -/
def P13418004676990167710.Spec : Prop :=
  ∀ n, P13418004676990167710.a n = A025916 n

end A025916

/-! ## A025916.P2083996258895106641

`A029234(n)+A029401(n)-A029212(n)`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A025916

/-- `A029234(n)+A029401(n)-A029212(n)` -/
def P2083996258895106641.Spec : Prop :=
  ∀ n, P2083996258895106641.a n = A025916 n

theorem P2083996258895106641.correct : P2083996258895106641.Spec := by
  intro n
  simp only [A025916]

end A025916

/-! ## A025916.P12378628784140667899

`A029402(n)+A029420(n)-A029381(n)`
-/

namespace A025916.P12378628784140667899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029402 n + (A029420 n - A029381 n)

end

end A025916.P12378628784140667899

namespace A025916

/-- `A029402(n)+A029420(n)-A029381(n)` -/
def P12378628784140667899.Spec : Prop :=
  ∀ n, P12378628784140667899.a n = A025916 n

end A025916

/-! ## A025916.P10564565914221813263

`Δ[∑[A025915(n)]-A029441(n)]`
-/

namespace A025916.P10564565914221813263
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025915 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - A029441 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025916.P10564565914221813263

namespace A025916

/-- `Δ[∑[A025915(n)]-A029441(n)]` -/
def P10564565914221813263.Spec : Prop :=
  ∀ n, P10564565914221813263.a n = A025916 n

end A025916

/-! ## A025916.P4097178146336924458

`A025915(n+1)-Δ[A029441(n)]`
-/

namespace A025916.P4097178146336924458
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029441 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025915 (n + 1) - (f1 (n + 1) - f1 n)

end

end A025916.P4097178146336924458

namespace A025916

/-- `A025915(n+1)-Δ[A029441(n)]` -/
def P4097178146336924458.Spec : Prop :=
  ∀ n, P4097178146336924458.a n = A025916 n

end A025916

/-! ## A025916.P6326284522689316948

`A029234(n+4)+A029234(n)-A029216(n+4)`
-/

namespace A025916.P6326284522689316948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029234 (n + 4) + (A029234 n - A029216 (n + 4))

end

end A025916.P6326284522689316948

namespace A025916

/-- `A029234(n+4)+A029234(n)-A029216(n+4)` -/
def P6326284522689316948.Spec : Prop :=
  ∀ n, P6326284522689316948.a n = A025916 n

end A025916

/-!
# A025917: Expansion of 1/((1-x^7)*(1-x^11)*(1-x^12)).

The programs for A025917, the canonical program `A025917.P17801303751830098508` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025917 has offset 0).

The definition of A025917 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A025917.P2015383506645424007

`A025783(n)+A025885(n)-A025781(n)`
-/

namespace A025917.P2015383506645424007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025783 n + (A025885 n - A025781 n)

end

end A025917.P2015383506645424007

namespace A025917

/-- `A025783(n)+A025885(n)-A025781(n)` -/
def P2015383506645424007.Spec : Prop :=
  ∀ n, P2015383506645424007.a n = A025917 n

end A025917

/-! ## A025917.P15381944228956982493

`A025885(n)+A025907(n)-A025881(n)`
-/

namespace A025917.P15381944228956982493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025885 n + (A025907 n - A025881 n)

end

end A025917.P15381944228956982493

namespace A025917

/-- `A025885(n)+A025907(n)-A025881(n)` -/
def P15381944228956982493.Spec : Prop :=
  ∀ n, P15381944228956982493.a n = A025917 n

end A025917

/-! ## A025917.P17801303751830098508

`A029402(n)+A029422(n)-A029382(n)`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A025917

/-- `A029402(n)+A029422(n)-A029382(n)` -/
def P17801303751830098508.Spec : Prop :=
  ∀ n, P17801303751830098508.a n = A025917 n

theorem P17801303751830098508.correct : P17801303751830098508.Spec := by
  intro n
  simp only [A025917]

end A025917

/-! ## A025917.P6036150013378618520

`Δ[∑[A025907(n)]-A029422(n)]`
-/

namespace A025917.P6036150013378618520
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025907 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - A029422 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025917.P6036150013378618520

namespace A025917

/-- `Δ[∑[A025907(n)]-A029422(n)]` -/
def P6036150013378618520.Spec : Prop :=
  ∀ n, P6036150013378618520.a n = A025917 n

end A025917

/-! ## A025917.P7077835987966788972

`A025907(n+1)-Δ[A029422(n)]`
-/

namespace A025917.P7077835987966788972
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029422 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025907 (n + 1) - (f1 (n + 1) - f1 n)

end

end A025917.P7077835987966788972

namespace A025917

/-- `A025907(n+1)-Δ[A029422(n)]` -/
def P7077835987966788972.Spec : Prop :=
  ∀ n, P7077835987966788972.a n = A025917 n

end A025917

/-! ## A025917.P11029531867365294646

`A025885(n+7)-A025896(n+7)`
-/

namespace A025917.P11029531867365294646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025885 (n + 7) - A025896 (n + 7)

end

end A025917.P11029531867365294646

namespace A025917

/-- `A025885(n+7)-A025896(n+7)` -/
def P11029531867365294646.Spec : Prop :=
  ∀ n, P11029531867365294646.a n = A025917 n

end A025917

/-!
# A025918: Expansion of 1/((1-x^8)*(1-x^9)*(1-x^10)).

The programs for A025918, the canonical program `A025918.P18287101945188242220` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025918 has offset 0).

The definition of A025918 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-x^8-x^9-x^10+x^17+x^18+x^19-x^27))` (program `A025918.P18287101945188242220`, by `A025918.P18287101945188242220.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025918.P18287101945188242220

`ogf(1/(1-x^8-x^9-x^10+x^17+x^18+x^19-x^27))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025918

/-- `ogf(1/(1-x^8-x^9-x^10+x^17+x^18+x^19-x^27))` -/
def P18287101945188242220.Spec : Prop :=
  ∀ n, P18287101945188242220.a n = A025918 n

theorem P18287101945188242220.correct : P18287101945188242220.Spec := by
  intro n
  simp only [A025918]

end A025918

/-! ## A025918.P16543580143826744957

`A029236(n)+A029423(n)-A029221(n)`
-/

namespace A025918.P16543580143826744957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029236 n + (A029423 n - A029221 n)

end

end A025918.P16543580143826744957

namespace A025918

/-- `A029236(n)+A029423(n)-A029221(n)` -/
def P16543580143826744957.Spec : Prop :=
  ∀ n, P16543580143826744957.a n = A025918 n

end A025918

/-! ## A025918.P8358659206398548382

`A025912(n+1)+A025909(n)-A025908(n+1)`
-/

namespace A025918.P8358659206398548382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025912 (n + 1) + (A025909 n - A025908 (n + 1))

end

end A025918.P8358659206398548382

namespace A025918

/-- `A025912(n+1)+A025909(n)-A025908(n+1)` -/
def P8358659206398548382.Spec : Prop :=
  ∀ n, P8358659206398548382.a n = A025918 n

end A025918

/-! ## A025918.P5067622185879313831

`A025912(n+1)+A025912(n)-A025909(n+1)`
-/

namespace A025918.P5067622185879313831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025912 (n + 1) + (A025912 n - A025909 (n + 1))

end

end A025918.P5067622185879313831

namespace A025918

/-- `A025912(n+1)+A025912(n)-A025909(n+1)` -/
def P5067622185879313831.Spec : Prop :=
  ∀ n, P5067622185879313831.a n = A025918 n

end A025918

/-! ## A025918.P8033626441198736797

`A029236(n+2)+A029236(n)-A029188(n+2)`
-/

namespace A025918.P8033626441198736797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029236 (n + 2) + (A029236 n - A029188 (n + 2))

end

end A025918.P8033626441198736797

namespace A025918

/-- `A029236(n+2)+A029236(n)-A029188(n+2)` -/
def P8033626441198736797.Spec : Prop :=
  ∀ n, P8033626441198736797.a n = A025918 n

end A025918

/-! ## A025918.P10738862907188286551

`A025926(lt[A262087(n+1), A118759(n)])`
-/

namespace A025918.P10738862907188286551
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262087 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118759 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025926 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A025918.P10738862907188286551

namespace A025918

/-- `A025926(lt[A262087(n+1), A118759(n)])` -/
def P10738862907188286551.Spec : Prop :=
  ∀ n, P10738862907188286551.a n = A025918 n

end A025918

/-!
# A025919: Expansion of 1/((1-x^8)*(1-x^9)*(1-x^11)).

The programs for A025919, the canonical program `A025919.P14385763573806748417` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025919 has offset 0).

The definition of A025919 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-x^8-x^9-x^11+x^17+x^19+x^20-x^28))` (program `A025919.P14385763573806748417`, by `A025919.P14385763573806748417.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025919.P14385763573806748417

`ogf(1/(1-x^8-x^9-x^11+x^17+x^19+x^20-x^28))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025919

/-- `ogf(1/(1-x^8-x^9-x^11+x^17+x^19+x^20-x^28))` -/
def P14385763573806748417.Spec : Prop :=
  ∀ n, P14385763573806748417.a n = A025919 n

theorem P14385763573806748417.correct : P14385763573806748417.Spec := by
  intro n
  simp only [A025919]

end A025919

/-! ## A025919.P13838455602614178062

`A029404(n)+A029424(n)-A029383(n)`
-/

namespace A025919.P13838455602614178062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029404 n + (A029424 n - A029383 n)

end

end A025919.P13838455602614178062

namespace A025919

/-- `A029404(n)+A029424(n)-A029383(n)` -/
def P13838455602614178062.Spec : Prop :=
  ∀ n, P13838455602614178062.a n = A025919 n

end A025919

/-! ## A025919.P8439574659681598734

`Δ[∑[A025913(n)]-A029433(n)]`
-/

namespace A025919.P8439574659681598734
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025913 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - A029433 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025919.P8439574659681598734

namespace A025919

/-- `Δ[∑[A025913(n)]-A029433(n)]` -/
def P8439574659681598734.Spec : Prop :=
  ∀ n, P8439574659681598734.a n = A025919 n

end A025919

/-! ## A025919.P14156727023666198072

`Δ[∑[A025918(n)]-A029442(n)]`
-/

namespace A025919.P14156727023666198072
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025918 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - A029442 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025919.P14156727023666198072

namespace A025919

/-- `Δ[∑[A025918(n)]-A029442(n)]` -/
def P14156727023666198072.Spec : Prop :=
  ∀ n, P14156727023666198072.a n = A025919 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14156727023666198072.correct : P14156727023666198072.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025919] [A025919.P14156727023666198072.f2, A025919.P14156727023666198072.f1, A025919.P14156727023666198072.a, A025919.P14385763573806748417.a] [A025918, A025918.P18287101945188242220.a, A029442, A029442.P15677434544600436367.f1, A029442.P15677434544600436367.a]

end A025919

/-! ## A025919.P12640631032436873227

`A025913(n+1)-Δ[A029433(n)]`
-/

namespace A025919.P12640631032436873227
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029433 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025913 (n + 1) - (f1 (n + 1) - f1 n)

end

end A025919.P12640631032436873227

namespace A025919

/-- `A025913(n+1)-Δ[A029433(n)]` -/
def P12640631032436873227.Spec : Prop :=
  ∀ n, P12640631032436873227.a n = A025919 n

end A025919

/-! ## A025919.P2108164336446653805

`A025918(n+1)-Δ[A029442(n)]`
-/

namespace A025919.P2108164336446653805
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029442 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025918 (n + 1) - (f1 (n + 1) - f1 n)

end

end A025919.P2108164336446653805

namespace A025919

/-- `A025918(n+1)-Δ[A029442(n)]` -/
def P2108164336446653805.Spec : Prop :=
  ∀ n, P2108164336446653805.a n = A025919 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2108164336446653805.correct : P2108164336446653805.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025919] [A025919.P2108164336446653805.f1, A025919.P2108164336446653805.a, A025919.P14385763573806748417.a] [A025918, A025918.P18287101945188242220.a, A029442, A029442.P15677434544600436367.f1, A029442.P15677434544600436367.a]

end A025919

/-! ## A025919.P4713951613932574278

`A025913(n+1)+A025913(n)-A025910(n+1)`
-/

namespace A025919.P4713951613932574278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025913 (n + 1) + (A025913 n - A025910 (n + 1))

end

end A025919.P4713951613932574278

namespace A025919

/-- `A025913(n+1)+A025913(n)-A025910(n+1)` -/
def P4713951613932574278.Spec : Prop :=
  ∀ n, P4713951613932574278.a n = A025919 n

end A025919

/-!
# A025920: Expansion of 1/((1-x^8)*(1-x^9)*(1-x^12)).

The programs for A025920, the canonical program `A025920.P9635895144073515258` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025920 has offset 0).

The definition of A025920 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A025920.P9635895144073515258

`A025865((2*(n+2)-1)%A052938(n))`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A025920

/-- `A025865((2*(n+2)-1)%A052938(n))` -/
def P9635895144073515258.Spec : Prop :=
  ∀ n, P9635895144073515258.a n = A025920 n

theorem P9635895144073515258.correct : P9635895144073515258.Spec := by
  intro n
  simp only [A025920]

end A025920

/-! ## A025920.P11999787783179228339

`A025850(n)+A025890(n)-A025840(n)`
-/

namespace A025920.P11999787783179228339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025850 n + (A025890 n - A025840 n)

end

end A025920.P11999787783179228339

namespace A025920

/-- `A025850(n)+A025890(n)-A025840(n)` -/
def P11999787783179228339.Spec : Prop :=
  ∀ n, P11999787783179228339.a n = A025920 n

end A025920

/-! ## A025920.P17760515904463340064

`A025872(n)+A025893(n)-A025864(n)`
-/

namespace A025920.P17760515904463340064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025872 n + (A025893 n - A025864 n)

end

end A025920.P17760515904463340064

namespace A025920

/-- `A025872(n)+A025893(n)-A025864(n)` -/
def P17760515904463340064.Spec : Prop :=
  ∀ n, P17760515904463340064.a n = A025920 n

end A025920

/-! ## A025920.P2107792946477725371

`A025874(n)+A029219(n)-A029190(n)`
-/

namespace A025920.P2107792946477725371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025874 n + (A029219 n - A029190 n)

end

end A025920.P2107792946477725371

namespace A025920

/-- `A025874(n)+A029219(n)-A029190(n)` -/
def P2107792946477725371.Spec : Prop :=
  ∀ n, P2107792946477725371.a n = A025920 n

end A025920

/-! ## A025920.P13079819027603820165

`A029238(n)+A029425(n)-A029223(n)`
-/

namespace A025920.P13079819027603820165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029238 n + (A029425 n - A029223 n)

end

end A025920.P13079819027603820165

namespace A025920

/-- `A029238(n)+A029425(n)-A029223(n)` -/
def P13079819027603820165.Spec : Prop :=
  ∀ n, P13079819027603820165.a n = A025920 n

end A025920

/-! ## A025920.P5299511034197558530

`A029238(n+2)-A029352(n+2)`
-/

namespace A025920.P5299511034197558530
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029238 (n + 2) - A029352 (n + 2)

end

end A025920.P5299511034197558530

namespace A025920

/-- `A029238(n+2)-A029352(n+2)` -/
def P5299511034197558530.Spec : Prop :=
  ∀ n, P5299511034197558530.a n = A025920 n

end A025920

/-!
# A025921: Expansion of 1/((1-x^8)*(1-x^10)*(1-x^11)).

The programs for A025921, the canonical program `A025921.P13448151223671208141` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025921 has offset 0).

The definition of A025921 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A025921.P13448151223671208141

`A029130(n)+A029435(n)-A029124(n)`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A025921

/-- `A029130(n)+A029435(n)-A029124(n)` -/
def P13448151223671208141.Spec : Prop :=
  ∀ n, P13448151223671208141.a n = A025921 n

theorem P13448151223671208141.correct : P13448151223671208141.Spec := by
  intro n
  simp only [A025921]

end A025921

/-! ## A025921.P11105726289034721105

`Δ[A029124(n)-A029435(n)]`
-/

namespace A025921.P11105726289034721105
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029124 n - A029435 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025921.P11105726289034721105

namespace A025921

/-- `Δ[A029124(n)-A029435(n)]` -/
def P11105726289034721105.Spec : Prop :=
  ∀ n, P11105726289034721105.a n = A025921 n

end A025921

/-! ## A025921.P8922332540111943605

`Δ[A029128(n)-A029442(n)]`
-/

namespace A025921.P8922332540111943605
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029128 n - A029442 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025921.P8922332540111943605

namespace A025921

/-- `Δ[A029128(n)-A029442(n)]` -/
def P8922332540111943605.Spec : Prop :=
  ∀ n, P8922332540111943605.a n = A025921 n

end A025921

/-! ## A025921.P17633567241422582983

`Δ[∑[A025915(n)]-A029435(n)]`
-/

namespace A025921.P17633567241422582983
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025915 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - A029435 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025921.P17633567241422582983

namespace A025921

/-- `Δ[∑[A025915(n)]-A029435(n)]` -/
def P17633567241422582983.Spec : Prop :=
  ∀ n, P17633567241422582983.a n = A025921 n

end A025921

/-! ## A025921.P11466014688138190991

`A025915(n+1)-Δ[A029435(n)]`
-/

namespace A025921.P11466014688138190991
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029435 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025915 (n + 1) - (f1 (n + 1) - f1 n)

end

end A025921.P11466014688138190991

namespace A025921

/-- `A025915(n+1)-Δ[A029435(n)]` -/
def P11466014688138190991.Spec : Prop :=
  ∀ n, P11466014688138190991.a n = A025921 n

end A025921

/-! ## A025921.P5917322749630469486

`A025919(n+1)+A025919(n)-A025918(n+1)`
-/

namespace A025921.P5917322749630469486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025919 (n + 1) + (A025919 n - A025918 (n + 1))

end

end A025921.P5917322749630469486

namespace A025921

/-- `A025919(n+1)+A025919(n)-A025918(n+1)` -/
def P5917322749630469486.Spec : Prop :=
  ∀ n, P5917322749630469486.a n = A025921 n

end A025921

/-!
# A025922: Expansion of 1/((1-x^8)*(1-x^11)*(1-x^12)).

The programs for A025922, the canonical program `A025922.P6708222772634296198` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025922 has offset 0).

The definition of A025922 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A025922.P6708222772634296198

`A029240(n)+A029427(n)-A029225(n)`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A025922

/-- `A029240(n)+A029427(n)-A029225(n)` -/
def P6708222772634296198.Spec : Prop :=
  ∀ n, P6708222772634296198.a n = A025922 n

theorem P6708222772634296198.correct : P6708222772634296198.Spec := by
  intro n
  simp only [A025922]

end A025922

/-! ## A025922.P7182653628820928857

`A029240(n)+A029444(n)-A029238(n)`
-/

namespace A025922.P7182653628820928857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029240 n + (A029444 n - A029238 n)

end

end A025922.P7182653628820928857

namespace A025922

/-- `A029240(n)+A029444(n)-A029238(n)` -/
def P7182653628820928857.Spec : Prop :=
  ∀ n, P7182653628820928857.a n = A025922 n

/-- Found by the tactic `unfold_references`. -/
theorem P7182653628820928857.correct : P7182653628820928857.Spec := by
  sequence_tactic Tactics.unfold_references [A025922] [A025922.P7182653628820928857.a, A025922.P6708222772634296198.a] [A029225, A029225.P16486130044195142611.a, A029238, A029238.P16766028808299643663.a, A029240, A029240.P15289134274771874386.a, A029427, A029427.P7393202542857614358.a, A029444, A029444.P3494668632536997832.a, A025925, A025925.P1140353279712905302.a, A025926, A025926.P18037225688025791001.a, A029057, A029057.P12806209273119762580.a, A029059, A029059.P2593322934177589198.a, A029116, A029116.P2286183440171770193.f1, A029116.P2286183440171770193.a, A029129, A029129.P9138012199681895200.f1, A029129.P9138012199681895200.a, A029244, A029244.P8059623005878958167.f1, A029244.P8059623005878958167.a, A029445, A029445.P17442222994120643145.a, A025907, A025907.P12793639154697755668.a, A025920, A025920.P9635895144073515258.a, A029102, A029102.P10098960513258729900.a, A029104, A029104.P9884099918142540300.a, A029114, A029114.P4067577314729886120.a, A029115, A029115.P11935386197220723866.a, A029213, A029213.P5201621740032638678.a, A029224, A029224.P11078861318480278839.a, A029372, A029372.P2672987048635236464.a, A029377, A029377.P9082731251158770194.a, A029411, A029411.P3027199765007840635.a, A029412, A029412.P8218405848832406386.a, A025781, A025781.P7662789883593314095.a, A025783, A025783.P15062552760523704649.a, A025827, A025827.P17085874073192218021.a, A025865, A025865.P4050563034657353175.a, A025881, A025881.P15100123725397875390.a, A029198, A029198.P503402576151086867.a, A029239, A029239.P14692552077046529193.a, A029357, A029357.P1479724606091517717.a, A029358, A029358.P6065047460035336274.f1, A029358.P6065047460035336274.a, A029365, A029365.P2100240297090772745.a, A029376, A029376.P16706943438829377810.a, A029391, A029391.P12825542684118861897.a, A029398, A029398.P4533888177158712386.a, A052938, A052938.P15385682642359846143.a] {features := []}

end A025922

/-! ## A025922.P5486356644758672938

`A029408(n)+A029427(n)-A029386(n)`
-/

namespace A025922.P5486356644758672938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029408 n + (A029427 n - A029386 n)

end

end A025922.P5486356644758672938

namespace A025922

/-- `A029408(n)+A029427(n)-A029386(n)` -/
def P5486356644758672938.Spec : Prop :=
  ∀ n, P5486356644758672938.a n = A025922 n

/-- Found by the tactic `unfold_references`. -/
theorem P5486356644758672938.correct : P5486356644758672938.Spec := by
  sequence_tactic Tactics.unfold_references [A025922] [A025922.P5486356644758672938.a, A025922.P6708222772634296198.a] [A029225, A029225.P16486130044195142611.a, A029240, A029240.P15289134274771874386.a, A029386, A029386.P9736784195507492677.a, A029408, A029408.P16904419876965662283.a, A029427, A029427.P7393202542857614358.a, A025926, A025926.P18037225688025791001.a, A029116, A029116.P2286183440171770193.f1, A029116.P2286183440171770193.a, A029238, A029238.P16766028808299643663.a, A029244, A029244.P8059623005878958167.f1, A029244.P8059623005878958167.a, A029285, A029285.P11066880582987186294.a, A029444, A029444.P3494668632536997832.a, A029445, A029445.P17442222994120643145.a, A025907, A025907.P12793639154697755668.a, A025925, A025925.P1140353279712905302.a, A029057, A029057.P12806209273119762580.a, A029059, A029059.P2593322934177589198.a, A029104, A029104.P9884099918142540300.a, A029115, A029115.P11935386197220723866.a, A029129, A029129.P9138012199681895200.f1, A029129.P9138012199681895200.a, A029213, A029213.P5201621740032638678.a, A029224, A029224.P11078861318480278839.a, A029372, A029372.P2672987048635236464.a, A029377, A029377.P9082731251158770194.a, A029412, A029412.P8218405848832406386.a, A025781, A025781.P7662789883593314095.a, A025783, A025783.P15062552760523704649.a, A025827, A025827.P17085874073192218021.a, A025881, A025881.P15100123725397875390.a, A025920, A025920.P9635895144073515258.a, A029102, A029102.P10098960513258729900.a, A029114, A029114.P4067577314729886120.a, A029198, A029198.P503402576151086867.a, A029239, A029239.P14692552077046529193.a, A029357, A029357.P1479724606091517717.a, A029358, A029358.P6065047460035336274.f1, A029358.P6065047460035336274.a, A029391, A029391.P12825542684118861897.a, A029411, A029411.P3027199765007840635.a] {features := []}

end A025922

/-! ## A025922.P4820976671964001398

`A029408(n)+A029437(n)-A029395(n)`
-/

namespace A025922.P4820976671964001398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029408 n + (A029437 n - A029395 n)

end

end A025922.P4820976671964001398

namespace A025922

/-- `A029408(n)+A029437(n)-A029395(n)` -/
def P4820976671964001398.Spec : Prop :=
  ∀ n, P4820976671964001398.a n = A025922 n

/-- Found by the tactic `unfold_references`. -/
theorem P4820976671964001398.correct : P4820976671964001398.Spec := by
  sequence_tactic Tactics.unfold_references [A025922] [A025922.P4820976671964001398.a, A025922.P6708222772634296198.a] [A029225, A029225.P16486130044195142611.a, A029240, A029240.P15289134274771874386.a, A029395, A029395.P2989943382135778260.a, A029408, A029408.P16904419876965662283.a, A029427, A029427.P7393202542857614358.a, A029437, A029437.P16437964794762885094.a, A025926, A025926.P18037225688025791001.a, A029116, A029116.P2286183440171770193.f1, A029116.P2286183440171770193.a, A029238, A029238.P16766028808299643663.a, A029244, A029244.P8059623005878958167.f1, A029244.P8059623005878958167.a, A029362, A029362.P11804372412846034763.a, A029373, A029373.P15134939405955312355.a, A029386, A029386.P9736784195507492677.a, A029444, A029444.P3494668632536997832.a, A029445, A029445.P17442222994120643145.a, A025907, A025907.P12793639154697755668.a, A025925, A025925.P1140353279712905302.a, A029057, A029057.P12806209273119762580.a, A029059, A029059.P2593322934177589198.a, A029079, A029079.P14680622646069132485.a, A029104, A029104.P9884099918142540300.a, A029115, A029115.P11935386197220723866.a, A029129, A029129.P9138012199681895200.f1, A029129.P9138012199681895200.a, A029213, A029213.P5201621740032638678.a, A029224, A029224.P11078861318480278839.a, A029229, A029229.P7840999330443593408.a, A029265, A029265.P2700836718253899269.a, A029285, A029285.P11066880582987186294.a, A029372, A029372.P2672987048635236464.a, A029377, A029377.P9082731251158770194.a, A029412, A029412.P8218405848832406386.a, A025781, A025781.P7662789883593314095.a, A025783, A025783.P15062552760523704649.a, A025827, A025827.P17085874073192218021.a, A025881, A025881.P15100123725397875390.a, A025920, A025920.P9635895144073515258.a, A029102, A029102.P10098960513258729900.a, A029114, A029114.P4067577314729886120.a, A029120, A029120.P7548353213827858419.a, A029198, A029198.P503402576151086867.a, A029239, A029239.P14692552077046529193.a, A029357, A029357.P1479724606091517717.a, A029358, A029358.P6065047460035336274.f1, A029358.P6065047460035336274.a, A029391, A029391.P12825542684118861897.a, A029411, A029411.P3027199765007840635.a] {features := []}

end A025922

/-! ## A025922.P11969540845291668002

`A029240(n+2)-A029353(n+2)`
-/

namespace A025922.P11969540845291668002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029240 (n + 2) - A029353 (n + 2)

end

end A025922.P11969540845291668002

namespace A025922

/-- `A029240(n+2)-A029353(n+2)` -/
def P11969540845291668002.Spec : Prop :=
  ∀ n, P11969540845291668002.a n = A025922 n

end A025922

/-!
# A025923: Expansion of 1/((1-x^9)*(1-x^10)*(1-x^11)).

The programs for A025923, the canonical program `A025923.P9423752685854138239` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025923 has offset 0).

The definition of A025923 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A025923.P9423752685854138239

`Δ[A029130(n)-A029442(n)]`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A025923

/-- `Δ[A029130(n)-A029442(n)]` -/
def P9423752685854138239.Spec : Prop :=
  ∀ n, P9423752685854138239.a n = A025923 n

theorem P9423752685854138239.correct : P9423752685854138239.Spec := by
  intro n
  simp only [A025923]

end A025923

/-! ## A025923.P17661407437567875875

`A025921(1+n)-Δ[A029442(n)]`
-/

namespace A025923.P17661407437567875875
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029442 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025921 (1 + n) - (f1 (n + 1) - f1 n)

end

end A025923.P17661407437567875875

namespace A025923

/-- `A025921(1+n)-Δ[A029442(n)]` -/
def P17661407437567875875.Spec : Prop :=
  ∀ n, P17661407437567875875.a n = A025923 n

end A025923

/-! ## A025923.P1581496529358785353

`A025921(n)+Δ[A029130(n)-A029128(n)]`
-/

namespace A025923.P1581496529358785353
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029130 n - A029128 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025921 n + (f1 (n + 1) - f1 n)

end

end A025923.P1581496529358785353

namespace A025923

/-- `A025921(n)+Δ[A029130(n)-A029128(n)]` -/
def P1581496529358785353.Spec : Prop :=
  ∀ n, P1581496529358785353.a n = A025923 n

end A025923

/-! ## A025923.P10157476865594785528

`Δ[A029124(n+1)-A029435(n+1)-A029442(n)]`
-/

namespace A025923.P10157476865594785528
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029124 (n + 1) - A029435 (n + 1) - A029442 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025923.P10157476865594785528

namespace A025923

/-- `Δ[A029124(n+1)-A029435(n+1)-A029442(n)]` -/
def P10157476865594785528.Spec : Prop :=
  ∀ n, P10157476865594785528.a n = A025923 n

end A025923

/-! ## A025923.P5968757199203436864

`Δ[A029128(n+1)-A029442(n+1)-A029442(n)]`
-/

namespace A025923.P5968757199203436864
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029128 (n + 1) - A029442 (n + 1) - A029442 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025923.P5968757199203436864

namespace A025923

/-- `Δ[A029128(n+1)-A029442(n+1)-A029442(n)]` -/
def P5968757199203436864.Spec : Prop :=
  ∀ n, P5968757199203436864.a n = A025923 n

end A025923

/-!
# A025924: Expansion of 1/((1-x^9)*(1-x^10)*(1-x^12)).

The programs for A025924, the canonical program `A025924.P6419062361051786323` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025924 has offset 0).

The definition of A025924 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A025924.P6419062361051786323

`A025823(n)-A005044(A194960(n+1))`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A025924

/-- `A025823(n)-A005044(A194960(n+1))` -/
def P6419062361051786323.Spec : Prop :=
  ∀ n, P6419062361051786323.a n = A025924 n

theorem P6419062361051786323.correct : P6419062361051786323.Spec := by
  intro n
  simp only [A025924]

end A025924

/-! ## A025924.P4859042196192749153

`A025893(n)+A029113(n)-A029102(n)`
-/

namespace A025924.P4859042196192749153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025893 n + (A029113 n - A029102 n)

end

end A025924.P4859042196192749153

namespace A025924

/-- `A025893(n)+A029113(n)-A029102(n)` -/
def P4859042196192749153.Spec : Prop :=
  ∀ n, P4859042196192749153.a n = A025924 n

end A025924

/-! ## A025924.P14231646766763481984

`A029411(n)+A029428(n)-A029388(n)`
-/

namespace A025924.P14231646766763481984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029411 n + (A029428 n - A029388 n)

end

end A025924.P14231646766763481984

namespace A025924

/-- `A029411(n)+A029428(n)-A029388(n)` -/
def P14231646766763481984.Spec : Prop :=
  ∀ n, P14231646766763481984.a n = A025924 n

end A025924

/-! ## A025924.P12060861347057131621

`A029080(n+1)-A029174(n+1)-A005044(A194960(n+1))`
-/

namespace A025924.P12060861347057131621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029080 (n + 1) - A029174 (n + 1) - A005044 (A194960 (n + 1)).toNat

end

end A025924.P12060861347057131621

namespace A025924

/-- `A029080(n+1)-A029174(n+1)-A005044(A194960(n+1))` -/
def P12060861347057131621.Spec : Prop :=
  ∀ n, P12060861347057131621.a n = A025924 n

end A025924

/-! ## A025924.P4887529098842675122

`Δ[A029102(n+4)-A029133(n+4)]`
-/

namespace A025924.P4887529098842675122
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029102 (n + 4) - A029133 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025924.P4887529098842675122

namespace A025924

/-- `Δ[A029102(n+4)-A029133(n+4)]` -/
def P4887529098842675122.Spec : Prop :=
  ∀ n, P4887529098842675122.a n = A025924 n

end A025924

/-!
# A025925: Expansion of 1/((1-x^9)*(1-x^11)*(1-x^12)).

The programs for A025925, the canonical program `A025925.P1140353279712905302` is in `Seq.B005.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025925 has offset 0).

The definition of A025925 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A025925.P1140353279712905302

`A029114(n)+A029411(n)-A029102(n)`

The canonical program, it is in `Seq.B005.C000`.
-/

namespace A025925

/-- `A029114(n)+A029411(n)-A029102(n)` -/
def P1140353279712905302.Spec : Prop :=
  ∀ n, P1140353279712905302.a n = A025925 n

theorem P1140353279712905302.correct : P1140353279712905302.Spec := by
  intro n
  simp only [A025925]

end A025925

/-! ## A025925.P16627473267886421054

`A029376(n)+A029411(n)-A029346(n)`
-/

namespace A025925.P16627473267886421054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029376 n + (A029411 n - A029346 n)

end

end A025925.P16627473267886421054

namespace A025925

/-- `A029376(n)+A029411(n)-A029346(n)` -/
def P16627473267886421054.Spec : Prop :=
  ∀ n, P16627473267886421054.a n = A025925 n

/-- Found by the tactic `unfold_references`. -/
theorem P16627473267886421054.correct : P16627473267886421054.Spec := by
  sequence_tactic Tactics.unfold_references [A025925] [A025925.P16627473267886421054.a, A025925.P1140353279712905302.a] [A029102, A029102.P10098960513258729900.a, A029114, A029114.P4067577314729886120.a, A029346, A029346.P15441236893995981458.a, A029376, A029376.P16706943438829377810.a, A029411, A029411.P3027199765007840635.a, A025875, A025875.P6817867275474269582.a, A029331, A029331.P16509172661417459008.a, A029358, A029358.P6065047460035336274.f1, A029358.P6065047460035336274.a, A029365, A029365.P2100240297090772745.a, A029398, A029398.P4533888177158712386.a, A025796, A025796.P17123033237818759149.a, A025913, A025913.P6872223754574144002.a, A029072, A029072.P16720113097825012275.a, A029209, A029209.P1341891452107396336.a, A029231, A029231.P839251406571888672.a, A029232, A029232.P16177588645430596473.a, A057979, A057979.P16537735927241777837.a, A029123, A029123.P5153650302212498034.f1, A029123.P5153650302212498034.a, A029176, A029176.P13308542210357868413.a, A029182, A029182.P10652830424038977819.a] {features := []}

end A025925

/-! ## A025925.P6125563112553342727

`Δ[A029133(n)-A029446(n)]`
-/

namespace A025925.P6125563112553342727
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029133 n - A029446 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025925.P6125563112553342727

namespace A025925

/-- `Δ[A029133(n)-A029446(n)]` -/
def P6125563112553342727.Spec : Prop :=
  ∀ n, P6125563112553342727.a n = A025925 n

end A025925

/-! ## A025925.P1915065278233852033

`A025922(n+1)-Δ[A029444(n)]`
-/

namespace A025925.P1915065278233852033
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029444 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025922 (n + 1) - (f1 (n + 1) - f1 n)

end

end A025925.P1915065278233852033

namespace A025925

/-- `A025922(n+1)-Δ[A029444(n)]` -/
def P1915065278233852033.Spec : Prop :=
  ∀ n, P1915065278233852033.a n = A025925 n

end A025925

/-! ## A025925.P10822295994193078863

`A025922(n)+Δ[A029240(n)-A029238(n)]`
-/

namespace A025925.P10822295994193078863
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029240 n - A029238 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025922 n + (f1 (n + 1) - f1 n)

end

end A025925.P10822295994193078863

namespace A025925

/-- `A025922(n)+Δ[A029240(n)-A029238(n)]` -/
def P10822295994193078863.Spec : Prop :=
  ∀ n, P10822295994193078863.a n = A025925 n

end A025925

/-!
# A025926: Expansion of 1/((1-x^10)*(1-x^11)*(1-x^12)).

The programs for A025926, the canonical program `A025926.P18037225688025791001` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025926 has offset 0).

The definition of A025926 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A025926.P18037225688025791001

`A029115(n)+A029412(n)-A029104(n)`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A025926

/-- `A029115(n)+A029412(n)-A029104(n)` -/
def P18037225688025791001.Spec : Prop :=
  ∀ n, P18037225688025791001.a n = A025926 n

theorem P18037225688025791001.correct : P18037225688025791001.Spec := by
  intro n
  simp only [A025926]

end A025926

/-! ## A025926.P7484607080664785681

`A029224(n)+A029377(n)-A029192(n)`
-/

namespace A025926.P7484607080664785681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029224 n + (A029377 n - A029192 n)

end

end A025926.P7484607080664785681

namespace A025926

/-- `A029224(n)+A029377(n)-A029192(n)` -/
def P7484607080664785681.Spec : Prop :=
  ∀ n, P7484607080664785681.a n = A025926 n

end A025926

/-! ## A025926.P2809519174295841324

`A029244(n)+A029445(n)-A029240(n)`
-/

namespace A025926.P2809519174295841324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029244 n + (A029445 n - A029240 n)

end

end A025926.P2809519174295841324

namespace A025926

/-- `A029244(n)+A029445(n)-A029240(n)` -/
def P2809519174295841324.Spec : Prop :=
  ∀ n, P2809519174295841324.a n = A025926 n

/-- Found by the tactic `unfold_references`. -/
theorem P2809519174295841324.correct : P2809519174295841324.Spec := by
  sequence_tactic Tactics.unfold_references [A025926] [A025926.P2809519174295841324.a, A025926.P18037225688025791001.a] [A029104, A029104.P9884099918142540300.a, A029115, A029115.P11935386197220723866.a, A029240, A029240.P15289134274771874386.a, A029244, A029244.P8059623005878958167.f1, A029244.P8059623005878958167.a, A029412, A029412.P8218405848832406386.a, A029445, A029445.P17442222994120643145.a, A029213, A029213.P5201621740032638678.a, A029224, A029224.P11078861318480278839.a, A029358, A029358.P6065047460035336274.f1, A029358.P6065047460035336274.a, A029372, A029372.P2672987048635236464.a, A029377, A029377.P9082731251158770194.a, A029391, A029391.P12825542684118861897.a, A025796, A025796.P17123033237818759149.a, A025827, A025827.P17085874073192218021.a, A029072, A029072.P16720113097825012275.a, A029198, A029198.P503402576151086867.a, A029225, A029225.P16486130044195142611.a, A029239, A029239.P14692552077046529193.a, A029290, A029290.P16762149366517590486.a, A029357, A029357.P1479724606091517717.a, A057979, A057979.P16537735927241777837.a, A025895, A025895.P11568081359664457230.a, A029116, A029116.P2286183440171770193.f1, A029116.P2286183440171770193.a, A029130, A029130.P9139947445189529959.a, A029295, A029295.P6904684891100908360.a, A029303, A029303.P996504278850235236.a, A029349, A029349.P5476095844287341884.a] {features := []}

end A025926

/-! ## A025926.P5553395577965345496

`A029377(n)+A029445(n)-A029372(n)`
-/

namespace A025926.P5553395577965345496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029377 n + (A029445 n - A029372 n)

end

end A025926.P5553395577965345496

namespace A025926

/-- `A029377(n)+A029445(n)-A029372(n)` -/
def P5553395577965345496.Spec : Prop :=
  ∀ n, P5553395577965345496.a n = A025926 n

/-- Found by the tactic `unfold_references`. -/
theorem P5553395577965345496.correct : P5553395577965345496.Spec := by
  sequence_tactic Tactics.unfold_references [A025926] [A025926.P5553395577965345496.a, A025926.P18037225688025791001.a] [A029104, A029104.P9884099918142540300.a, A029115, A029115.P11935386197220723866.a, A029372, A029372.P2672987048635236464.a, A029377, A029377.P9082731251158770194.a, A029412, A029412.P8218405848832406386.a, A029445, A029445.P17442222994120643145.a, A029239, A029239.P14692552077046529193.a, A029244, A029244.P8059623005878958167.f1, A029244.P8059623005878958167.a, A029358, A029358.P6065047460035336274.f1, A029358.P6065047460035336274.a, A029391, A029391.P12825542684118861897.a, A025796, A025796.P17123033237818759149.a, A029072, A029072.P16720113097825012275.a, A029130, A029130.P9139947445189529959.a, A029213, A029213.P5201621740032638678.a, A029224, A029224.P11078861318480278839.a, A029290, A029290.P16762149366517590486.a, A057979, A057979.P16537735927241777837.a, A024000, A024000.P8748414335487061084.a, A025827, A025827.P17085874073192218021.a, A025895, A025895.P11568081359664457230.a, A029198, A029198.P503402576151086867.a, A029225, A029225.P16486130044195142611.a, A029237, A029237.P12458243396982577582.a, A029241, A029241.P4809283722259501140.a, A029357, A029357.P1479724606091517717.a] {features := []}

end A025926

/-! ## A025926.P9974401776214358395

`A029412(n)+A029431(n)-A029391(n)`
-/

namespace A025926.P9974401776214358395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029412 n + (A029431 n - A029391 n)

end

end A025926.P9974401776214358395

namespace A025926

/-- `A029412(n)+A029431(n)-A029391(n)` -/
def P9974401776214358395.Spec : Prop :=
  ∀ n, P9974401776214358395.a n = A025926 n

end A025926

/-!
# A025927: Expansion of 1/((1-2*x)*(1-3*x)*(1-4*x)*(1-10*x)).

The programs for A025927, the canonical program `A025927.P65022773241989024` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025927 has offset 0).

The definition of A025927 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-19x+116x^2-284x^3+240x^4))` (program `A025927.P65022773241989024`, by `A025927.P65022773241989024.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025927.P65022773241989024

`ogf(1/(1-19x+116x^2-284x^3+240x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025927

/-- `ogf(1/(1-19x+116x^2-284x^3+240x^4))` -/
def P65022773241989024.Spec : Prop :=
  ∀ n, P65022773241989024.a n = A025927 n

theorem P65022773241989024.correct : P65022773241989024.Spec := by
  intro n
  simp only [A025927]

end A025927

/-! ## A025927.P1460186755607351330

`3^(n+1)-2^(n+1)+14*a(n-1)-40*a(n-2)` with `a(0)=1, a(1)=19`
-/

namespace A025927.P1460186755607351330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 19] fun n a =>
  (3 ^ (n + 1) : ℤ) - (2 ^ (n + 1) : ℤ) + 14 * a (n - 1) - 40 * a (n - 2)

end

end A025927.P1460186755607351330

namespace A025927

/-- `3^(n+1)-2^(n+1)+14*a(n-1)-40*a(n-2)` -/
def P1460186755607351330.Spec : Prop :=
  ∀ n, P1460186755607351330.a n = A025927 n

/-- Found by the tactic `generating_function`. -/
theorem P1460186755607351330.correct : P1460186755607351330.Spec := by
  sequence_tactic Tactics.generating_function [A025927] [A025927.P1460186755607351330.a, A025927.P65022773241989024.a] [] {numerator := [1], denominator := [1, -19, 116, -284, 240], expansion := "canonical", seeds := 2, shifts := [1, 2], features := ["zpow"]}

end A025927

/-! ## A025927.P12290051997484371245

`(10^(n+3)-7*4^(n+4)+16*3^(n+4)-21*2^(n+3))/336`
-/

namespace A025927.P12290051997484371245
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((10 ^ (n + 3) : ℤ) - (7 * 4 ^ (n + 4) : ℤ) + (16 * 3 ^ (n + 4) : ℤ) - (21 * 2 ^ (n + 3) : ℤ) : ℚ) / 336

end

end A025927.P12290051997484371245

namespace A025927

/-- `(10^(n+3)-7*4^(n+4)+16*3^(n+4)-21*2^(n+3))/336` -/
def P12290051997484371245.Spec : Prop :=
  ∀ n, P12290051997484371245.a n = (A025927 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P12290051997484371245.correct : P12290051997484371245.Spec := by
  sequence_tactic Tactics.generating_function [A025927] [A025927.P12290051997484371245.a, A025927.P65022773241989024.a] [] {numerator := [1], denominator := [1, -19, 116, -284, 240], expansion := "canonical", features := ["zpow"]}

end A025927

/-! ## A025927.P10604321747569255314

`A016269(n)+10*a(n-1)` with `a(0)=1`
-/

namespace A025927.P10604321747569255314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016269 n + 10 * a (n - 1)

end

end A025927.P10604321747569255314

namespace A025927

/-- `A016269(n)+10*a(n-1)` -/
def P10604321747569255314.Spec : Prop :=
  ∀ n, P10604321747569255314.a n = A025927 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10604321747569255314.correct : P10604321747569255314.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025927] [A025927.P10604321747569255314.a, A025927.P65022773241989024.a] [A016269, A016269.P629723056826128420.a]

end A025927

/-! ## A025927.P3675857818618576593

`∑[A027650(n)]+10*a(n-1)` with `a(0)=1`
-/

namespace A025927.P3675857818618576593
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027650 n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 10 * a (n - 1)

end

end A025927.P3675857818618576593

namespace A025927

/-- `∑[A027650(n)]+10*a(n-1)` -/
def P3675857818618576593.Spec : Prop :=
  ∀ n, P3675857818618576593.a n = A025927 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P3675857818618576593.correct : P3675857818618576593.Spec := by
  sequence_tactic Tactics.window7_closers_references [A025927] [A025927.P3675857818618576593.f1, A025927.P3675857818618576593.a, A025927.P65022773241989024.a] [A027650, A027650.P18314882017031302540.a]

end A025927

/-! ## A025927.P8480086035365427357

`a(n-1)+A016981(n)+a(n-1)` with `a(0)=1`
-/

namespace A025927.P8480086035365427357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A016981 n + a (n - 1))

end

end A025927.P8480086035365427357

namespace A025927

/-- `a(n-1)+A016981(n)+a(n-1)` -/
def P8480086035365427357.Spec : Prop :=
  ∀ n, P8480086035365427357.a n = A025927 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8480086035365427357.correct : P8480086035365427357.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025927] [A025927.P8480086035365427357.a, A025927.P65022773241989024.a] [A016981, A016981.P17017557752430919804.a]

end A025927

/-! ## A025927.P4952668205701227336

`2*A025934(n)-A025962(n)`
-/

namespace A025927.P4952668205701227336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025934 n - A025962 n

end

end A025927.P4952668205701227336

namespace A025927

/-- `2*A025934(n)-A025962(n)` -/
def P4952668205701227336.Spec : Prop :=
  ∀ n, P4952668205701227336.a n = A025927 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4952668205701227336.correct : P4952668205701227336.Spec := by
  sequence_tactic Tactics.common_recurrence [A025927] [A025927.P4952668205701227336.a, A025927.P65022773241989024.a] [A025934, A025934.P7806361068706034674.a, A025962, A025962.P11549914178098841906.a] {expansion := "canonical", numerator := [1], denominator := [1, -19, 116, -284, 240], common := [1, -39, 627, -5433, 27876, -87144, 162800, -166800, 72000], part := [1, -39, 627, -5433, 27876, -87144, 162800, -166800, 72000], cofactor := [1, -20, 131, -340, 300], base := 8, partial_sum := 0, terms := [[[1], [1, -20, 131, -340, 300], [1, -19, 116, -284, 240], 0, 0, []], [[1], [1, -21, 148, -420, 400], [1, -18, 101, -228, 180], 0, 0, []]]}

end A025927

/-! ## A025927.P8379489005123797780

`A016205(n)+A016215(n)-A016208(n)`
-/

namespace A025927.P8379489005123797780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016205 n + (A016215 n - A016208 n)

end

end A025927.P8379489005123797780

namespace A025927

/-- `A016205(n)+A016215(n)-A016208(n)` -/
def P8379489005123797780.Spec : Prop :=
  ∀ n, P8379489005123797780.a n = A025927 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8379489005123797780.correct : P8379489005123797780.Spec := by
  sequence_tactic Tactics.common_recurrence [A025927] [A025927.P8379489005123797780.a, A025927.P65022773241989024.a] [A016205, A016205.P10468132449793103415.a, A016208, A016208.P12265354449877673901.a, A016215, A016215.P9365550559352683158.a] {expansion := "canonical", numerator := [1], denominator := [1, -19, 116, -284, 240], common := [1, -32, 395, -2420, 8024, -14528, 13360, -4800], part := [1, -32, 395, -2420, 8024, -14528, 13360, -4800], cofactor := [1, -13, 32, -20], base := 7, partial_sum := 0, terms := [[[1], [1, -13, 32, -20], [1, -19, 116, -284, 240], 0, 0, []], [[1], [1, -8, 19, -12], [1, -24, 184, -480, 400], 0, 0, []], [[1], [1, -14, 43, -30], [1, -18, 100, -216, 160], 0, 0, []]]}

end A025927

/-! ## A025927.P9146309743932839859

`A025938(n)+A025949(n)-A028035(n)`
-/

namespace A025927.P9146309743932839859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025938 n + (A025949 n - A028035 n)

end

end A025927.P9146309743932839859

namespace A025927

/-- `A025938(n)+A025949(n)-A028035(n)` -/
def P9146309743932839859.Spec : Prop :=
  ∀ n, P9146309743932839859.a n = A025927 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9146309743932839859.correct : P9146309743932839859.Spec := by
  sequence_tactic Tactics.common_recurrence [A025927] [A025927.P9146309743932839859.a, A025927.P65022773241989024.a] [A025938, A025938.P1078947030807843564.a, A025949, A025949.P18230896524775221650.a, A028035, A028035.P14179390172017265055.a] {expansion := "canonical", numerator := [1], denominator := [1, -19, 116, -284, 240], common := [1, -38, 601, -5168, 26464, -82832, 155184, -159552, 69120], part := [1, -38, 601, -5168, 26464, -82832, 155184, -159552, 69120], cofactor := [1, -19, 124, -324, 288], base := 8, partial_sum := 0, terms := [[[1], [1, -19, 124, -324, 288], [1, -19, 116, -284, 240], 0, 0, []], [[1], [1, -23, 176, -508, 480], [1, -15, 80, -180, 144], 0, 0, []], [[1], [1, -23, 184, -612, 720], [1, -15, 72, -140, 96], 0, 0, []]]}

end A025927

/-! ## A025927.P2303730419604140045

`Δ[A021092(n)-A021049(n)]`
-/

namespace A025927.P2303730419604140045
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021092 n - A021049 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025927.P2303730419604140045

namespace A025927

/-- `Δ[A021092(n)-A021049(n)]` -/
def P2303730419604140045.Spec : Prop :=
  ∀ n, P2303730419604140045.a n = A025927 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2303730419604140045.correct : P2303730419604140045.Spec := by
  sequence_tactic Tactics.common_recurrence [A025927] [A025927.P2303730419604140045.f1, A025927.P2303730419604140045.a, A025927.P65022773241989024.a] [A021049, A021049.P12472805449362523376.a, A021092, A021092.P7941050826969412147.a] {expansion := "canonical", numerator := [1], denominator := [1, -19, 116, -284, 240], common := [1, -35, 491, -3605, 15284, -38600, 56944, -44880, 14400], part := [1, -35, 491, -3605, 15284, -38600, 56944, -44880, 14400], cofactor := [1, -16, 71, -116, 60], base := 8, partial_sum := 0, terms := [[[1], [1, -16, 71, -116, 60], [1, -19, 116, -284, 240], 0, 0, []], [[1], [1, -16, 71, -116, 60], [1, -19, 116, -284, 240], 1, 0, []], [[1], [1, -17, 84, -148, 80], [1, -18, 101, -228, 180], 0, 0, []], [[1], [1, -17, 84, -148, 80], [1, -18, 101, -228, 180], 1, 0, []]]}

end A025927

/-!
# A025928: Expansion of 1/((1-2*x)*(1-3*x)*(1-4*x)*(1-11*x)).

The programs for A025928, the canonical program `A025928.P12448923680843202092` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025928 has offset 0).

The definition of A025928 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-20x+125x^2-310x^3+264x^4))` (program `A025928.P12448923680843202092`, by `A025928.P12448923680843202092.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025928.P12448923680843202092

`ogf(1/(1-20x+125x^2-310x^3+264x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025928

/-- `ogf(1/(1-20x+125x^2-310x^3+264x^4))` -/
def P12448923680843202092.Spec : Prop :=
  ∀ n, P12448923680843202092.a n = A025928 n

theorem P12448923680843202092.correct : P12448923680843202092.Spec := by
  intro n
  simp only [A025928]

end A025928

/-! ## A025928.P9633945233441492197

`3^(n+1)-2^(n+1)+15*a(n-1)-44*a(n-2)` with `a(0)=1, a(1)=20`
-/

namespace A025928.P9633945233441492197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 20] fun n a =>
  (3 ^ (n + 1) : ℤ) - (2 ^ (n + 1) : ℤ) + 15 * a (n - 1) - 44 * a (n - 2)

end

end A025928.P9633945233441492197

namespace A025928

/-- `3^(n+1)-2^(n+1)+15*a(n-1)-44*a(n-2)` -/
def P9633945233441492197.Spec : Prop :=
  ∀ n, P9633945233441492197.a n = A025928 n

/-- Found by the tactic `generating_function`. -/
theorem P9633945233441492197.correct : P9633945233441492197.Spec := by
  sequence_tactic Tactics.generating_function [A025928] [A025928.P9633945233441492197.a, A025928.P12448923680843202092.a] [] {numerator := [1], denominator := [1, -20, 125, -310, 264], expansion := "canonical", seeds := 2, shifts := [1, 2], features := ["zpow"]}

end A025928

/-! ## A025928.P1677446359394642158

`(11^(n+3)-9*4^(n+4)+7*3^(n+5)-7*2^(n+5))/504`
-/

namespace A025928.P1677446359394642158
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((11 ^ (n + 3) : ℤ) - (9 * 4 ^ (n + 4) : ℤ) + (7 * 3 ^ (n + 5) : ℤ) - (7 * 2 ^ (n + 5) : ℤ) : ℚ) / 504

end

end A025928.P1677446359394642158

namespace A025928

/-- `(11^(n+3)-9*4^(n+4)+7*3^(n+5)-7*2^(n+5))/504` -/
def P1677446359394642158.Spec : Prop :=
  ∀ n, P1677446359394642158.a n = (A025928 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P1677446359394642158.correct : P1677446359394642158.Spec := by
  sequence_tactic Tactics.generating_function [A025928] [A025928.P1677446359394642158.a, A025928.P12448923680843202092.a] [] {numerator := [1], denominator := [1, -20, 125, -310, 264], expansion := "canonical", features := ["zpow"]}

end A025928

/-! ## A025928.P7757496489000523001

`A017065(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A025928.P7757496489000523001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A017065 n + 2 * a (n - 1)

end

end A025928.P7757496489000523001

namespace A025928

/-- `A017065(n)+2*a(n-1)` -/
def P7757496489000523001.Spec : Prop :=
  ∀ n, P7757496489000523001.a n = A025928 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7757496489000523001.correct : P7757496489000523001.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025928] [A025928.P7757496489000523001.a, A025928.P12448923680843202092.a] [A017065, A017065.P16261294259500469655.a]

end A025928

/-! ## A025928.P12821441267715602264

`A016293(n)+3*a(n-1)` with `a(0)=1`
-/

namespace A025928.P12821441267715602264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016293 n + 3 * a (n - 1)

end

end A025928.P12821441267715602264

namespace A025928

/-- `A016293(n)+3*a(n-1)` -/
def P12821441267715602264.Spec : Prop :=
  ∀ n, P12821441267715602264.a n = A025928 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12821441267715602264.correct : P12821441267715602264.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025928] [A025928.P12821441267715602264.a, A025928.P12448923680843202092.a] [A016293, A016293.P10745021113694873338.a]

end A025928

/-! ## A025928.P5083118170442126894

`A016269(n)+11*a(n-1)` with `a(0)=1`
-/

namespace A025928.P5083118170442126894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016269 n + 11 * a (n - 1)

end

end A025928.P5083118170442126894

namespace A025928

/-- `A016269(n)+11*a(n-1)` -/
def P5083118170442126894.Spec : Prop :=
  ∀ n, P5083118170442126894.a n = A025928 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5083118170442126894.correct : P5083118170442126894.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025928] [A025928.P5083118170442126894.a, A025928.P12448923680843202092.a] [A016269, A016269.P629723056826128420.a]

end A025928

/-! ## A025928.P12161004612106709680

`∑[A027650(n)+11*a(n-1)]` with `a(0)=1`
-/

namespace A025928.P12161004612106709680
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A027650 n + 11 * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A025928.P12161004612106709680

namespace A025928

/-- `∑[A027650(n)+11*a(n-1)]` -/
def P12161004612106709680.Spec : Prop :=
  ∀ n, P12161004612106709680.a n = A025928 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P12161004612106709680.correct : P12161004612106709680.Spec := by
  sequence_tactic Tactics.window7_closers_references [A025928] [A025928.P12161004612106709680.f1, A025928.P12161004612106709680.a, A025928.P12448923680843202092.a] [A027650, A027650.P18314882017031302540.a]

end A025928

/-! ## A025928.P12030499824643382145

`2*A021394(n)-A021094(n)`
-/

namespace A025928.P12030499824643382145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021394 n - A021094 n

end

end A025928.P12030499824643382145

namespace A025928

/-- `2*A021394(n)-A021094(n)` -/
def P12030499824643382145.Spec : Prop :=
  ∀ n, P12030499824643382145.a n = A025928 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12030499824643382145.correct : P12030499824643382145.Spec := by
  sequence_tactic Tactics.common_recurrence [A025928] [A025928.P12030499824643382145.a, A025928.P12448923680843202092.a] [A021094, A021094.P4765106529237059451.a, A021394, A021394.P4011665387219565409.a] {expansion := "canonical", numerator := [1], denominator := [1, -20, 125, -310, 264], common := [1, -38, 576, -4542, 20547, -54972, 85244, -70048, 23232], part := [1, -38, 576, -4542, 20547, -54972, 85244, -70048, 23232], cofactor := [1, -18, 91, -162, 88], base := 8, partial_sum := 0, terms := [[[1], [1, -18, 91, -162, 88], [1, -20, 125, -310, 264], 0, 0, []], [[1], [1, -19, 107, -221, 132], [1, -19, 108, -236, 176], 0, 0, []]]}

end A025928

/-! ## A025928.P15190970210922308336

`2*A025935(n)-A025963(n)`
-/

namespace A025928.P15190970210922308336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025935 n - A025963 n

end

end A025928.P15190970210922308336

namespace A025928

/-- `2*A025935(n)-A025963(n)` -/
def P15190970210922308336.Spec : Prop :=
  ∀ n, P15190970210922308336.a n = A025928 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15190970210922308336.correct : P15190970210922308336.Spec := by
  sequence_tactic Tactics.common_recurrence [A025928] [A025928.P15190970210922308336.a, A025928.P12448923680843202092.a] [A025935, A025935.P573524739943700715.a, A025963, A025963.P15210157227148246694.a] {expansion := "canonical", numerator := [1], denominator := [1, -20, 125, -310, 264], common := [1, -41, 686, -6126, 32149, -102229, 193484, -200244, 87120], part := [1, -41, 686, -6126, 32149, -102229, 193484, -200244, 87120], cofactor := [1, -21, 141, -371, 330], base := 8, partial_sum := 0, terms := [[[1], [1, -21, 141, -371, 330], [1, -20, 125, -310, 264], 0, 0, []], [[1], [1, -22, 159, -458, 440], [1, -19, 109, -249, 198], 0, 0, []]]}

end A025928

/-! ## A025928.P9866981041263570056

`2*A025941(n)-A028036(n)`
-/

namespace A025928.P9866981041263570056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025941 n - A028036 n

end

end A025928.P9866981041263570056

namespace A025928

/-- `2*A025941(n)-A028036(n)` -/
def P9866981041263570056.Spec : Prop :=
  ∀ n, P9866981041263570056.a n = A025928 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9866981041263570056.correct : P9866981041263570056.Spec := by
  sequence_tactic Tactics.common_recurrence [A025928] [A025928.P9866981041263570056.a, A025928.P12448923680843202092.a] [A025941, A025941.P7086496740029948699.a, A028036, A028036.P949425641134687206.a] {expansion := "canonical", numerator := [1], denominator := [1, -20, 125, -310, 264], common := [1, -42, 722, -6632, 35745, -116398, 224868, -236808, 104544], part := [1, -42, 722, -6632, 35745, -116398, 224868, -236808, 104544], cofactor := [1, -22, 157, -432, 396], base := 8, partial_sum := 0, terms := [[[1], [1, -22, 157, -432, 396], [1, -20, 125, -310, 264], 0, 0, []], [[1], [1, -24, 197, -666, 792], [1, -18, 93, -188, 132], 0, 0, []]]}

end A025928

/-!
# A025929: Expansion of 1/((1-2x)(1-3x)(1-4x)(1-12x)).

The programs for A025929, the canonical program `A025929.P1450500254308624067` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025929 has offset 0).

The definition of A025929 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-21x+134x^2-336x^3+288x^4))` (program `A025929.P1450500254308624067`, by `A025929.P1450500254308624067.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025929.P1589597059844114418

`16*a(n-1)-48*a(n-2)+3^(n+1)-2^(n+1)` with `a(0)=1, a(1)=21`
-/

namespace A025929.P1589597059844114418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 21] fun n a =>
  16 * a (n - 1) - 48 * a (n - 2) + (3 ^ (n + 1) : ℤ) - (2 ^ (n + 1) : ℤ)

end

end A025929.P1589597059844114418

namespace A025929

/-- `16*a(n-1)-48*a(n-2)+3^(n+1)-2^(n+1)` -/
def P1589597059844114418.Spec : Prop :=
  ∀ n, P1589597059844114418.a n = A025929 n

/-- Found by the tactic `generating_function`. -/
theorem P1589597059844114418.correct : P1589597059844114418.Spec := by
  sequence_tactic Tactics.generating_function [A025929] [A025929.P1589597059844114418.a, A025929.P1450500254308624067.a] [] {numerator := [1], denominator := [1, -21, 134, -336, 288], expansion := "canonical", seeds := 2, shifts := [1, 2], features := ["zpow"]}

end A025929

/-! ## A025929.P1450500254308624067

`ogf(1/(1-21x+134x^2-336x^3+288x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025929

/-- `ogf(1/(1-21x+134x^2-336x^3+288x^4))` -/
def P1450500254308624067.Spec : Prop :=
  ∀ n, P1450500254308624067.a n = A025929 n

theorem P1450500254308624067.correct : P1450500254308624067.Spec := by
  intro n
  simp only [A025929]

end A025929

/-! ## A025929.P15700643368413157253

`3^(n+1)-2^(n+1)/5-2^(2*n+2)+12^(n+1)/5`
-/

namespace A025929.P15700643368413157253
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 ^ (n + 1) : ℚ) - (2 ^ (n + 1) : ℚ) / 5 - (2 ^ (2 * n + 2) : ℚ) + (12 ^ (n + 1) : ℚ) / 5

end

end A025929.P15700643368413157253

namespace A025929

/-- `3^(n+1)-2^(n+1)/5-2^(2*n+2)+12^(n+1)/5` -/
def P15700643368413157253.Spec : Prop :=
  ∀ n, P15700643368413157253.a n = (A025929 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P15700643368413157253.correct : P15700643368413157253.Spec := by
  sequence_tactic Tactics.generating_function [A025929] [A025929.P15700643368413157253.a, A025929.P1450500254308624067.a] [] {numerator := [1], denominator := [1, -21, 134, -336, 288], expansion := "canonical", features := []}

end A025929

/-! ## A025929.P4970508316251271291

`Δ[A021104(n)-A021064(n)]`
-/

namespace A025929.P4970508316251271291
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021104 n - A021064 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025929.P4970508316251271291

namespace A025929

/-- `Δ[A021104(n)-A021064(n)]` -/
def P4970508316251271291.Spec : Prop :=
  ∀ n, P4970508316251271291.a n = A025929 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4970508316251271291.correct : P4970508316251271291.Spec := by
  sequence_tactic Tactics.common_recurrence [A025929] [A025929.P4970508316251271291.f1, A025929.P4970508316251271291.a, A025929.P1450500254308624067.a] [A021064, A021064.P6258380572035032374.a, A021104, A021104.P2080204169722371946.a] {expansion := "canonical", numerator := [1], denominator := [1, -21, 134, -336, 288], common := [1, -39, 595, -4629, 20428, -53076, 79920, -63936, 20736], part := [1, -39, 595, -4629, 20428, -53076, 79920, -63936, 20736], cofactor := [1, -18, 83, -138, 72], base := 8, partial_sum := 0, terms := [[[1], [1, -18, 83, -138, 72], [1, -21, 134, -336, 288], 0, 0, []], [[1], [1, -18, 83, -138, 72], [1, -21, 134, -336, 288], 1, 0, []], [[1], [1, -19, 98, -176, 96], [1, -20, 117, -270, 216], 0, 0, []], [[1], [1, -19, 98, -176, 96], [1, -20, 117, -270, 216], 1, 0, []]]}

end A025929

/-!
# A025930: Expansion of 1/((1-2*x)*(1-3*x)*(1-5*x)*(1-6*x)).

The programs for A025930, the canonical program `A025930.P13601756097548245917` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025930 has offset 0).

The definition of A025930 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-16x+91x^2-216x^3+180x^4))` (program `A025930.P13601756097548245917`, by `A025930.P13601756097548245917.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025930.P4010185525275200180

`3^(n+1)-2^(n+1)+11*a(n-1)-30*a(n-2)` with `a(0)=1, a(1)=16`
-/

namespace A025930.P4010185525275200180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 16] fun n a =>
  (3 ^ (n + 1) : ℤ) - (2 ^ (n + 1) : ℤ) + 11 * a (n - 1) - 30 * a (n - 2)

end

end A025930.P4010185525275200180

namespace A025930

/-- `3^(n+1)-2^(n+1)+11*a(n-1)-30*a(n-2)` -/
def P4010185525275200180.Spec : Prop :=
  ∀ n, P4010185525275200180.a n = A025930 n

/-- Found by the tactic `generating_function`. -/
theorem P4010185525275200180.correct : P4010185525275200180.Spec := by
  sequence_tactic Tactics.generating_function [A025930] [A025930.P4010185525275200180.a, A025930.P13601756097548245917.a] [] {numerator := [1], denominator := [1, -16, 91, -216, 180], expansion := "canonical", seeds := 2, shifts := [1, 2], features := ["zpow"]}

end A025930

/-! ## A025930.P12666319995548172999

`3*6^(n+1)-5^(n+3)/6+3^(n+2)/2-2^(n+1)/3`
-/

namespace A025930.P12666319995548172999
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 * 6 ^ (n + 1) : ℚ) - (5 ^ (n + 3) : ℚ) / 6 + (3 ^ (n + 2) : ℚ) / 2 - (2 ^ (n + 1) : ℚ) / 3

end

end A025930.P12666319995548172999

namespace A025930

/-- `3*6^(n+1)-5^(n+3)/6+3^(n+2)/2-2^(n+1)/3` -/
def P12666319995548172999.Spec : Prop :=
  ∀ n, P12666319995548172999.a n = (A025930 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P12666319995548172999.correct : P12666319995548172999.Spec := by
  sequence_tactic Tactics.generating_function [A025930] [A025930.P12666319995548172999.a, A025930.P13601756097548245917.a] [] {numerator := [1], denominator := [1, -16, 91, -216, 180], expansion := "canonical", features := []}

end A025930

/-! ## A025930.P13601756097548245917

`ogf(1/(1-16x+91x^2-216x^3+180x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025930

/-- `ogf(1/(1-16x+91x^2-216x^3+180x^4))` -/
def P13601756097548245917.Spec : Prop :=
  ∀ n, P13601756097548245917.a n = A025930 n

theorem P13601756097548245917.correct : P13601756097548245917.Spec := by
  intro n
  simp only [A025930]

end A025930

/-! ## A025930.P15361600184828597248

`Δ[A021029(n)-A021024(n)]`
-/

namespace A025930.P15361600184828597248
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021029 n - A021024 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025930.P15361600184828597248

namespace A025930

/-- `Δ[A021029(n)-A021024(n)]` -/
def P15361600184828597248.Spec : Prop :=
  ∀ n, P15361600184828597248.a n = A025930 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15361600184828597248.correct : P15361600184828597248.Spec := by
  sequence_tactic Tactics.common_recurrence [A025930] [A025930.P15361600184828597248.f1, A025930.P15361600184828597248.a, A025930.P13601756097548245917.a] [A021024, A021024.P4854971225598141455.a, A021029, A021029.P17291718932762861534.a] {expansion := "canonical", numerator := [1], denominator := [1, -16, 91, -216, 180], common := [1, -27, 308, -1934, 7293, -16867, 23286, -17460, 5400], part := [1, -27, 308, -1934, 7293, -16867, 23286, -17460, 5400], cofactor := [1, -11, 41, -61, 30], base := 8, partial_sum := 0, terms := [[[1], [1, -11, 41, -61, 30], [1, -16, 91, -216, 180], 0, 0, []], [[1], [1, -11, 41, -61, 30], [1, -16, 91, -216, 180], 1, 0, []], [[1], [1, -12, 47, -72, 36], [1, -15, 81, -185, 150], 0, 0, []], [[1], [1, -12, 47, -72, 36], [1, -15, 81, -185, 150], 1, 0, []]]}

end A025930

/-! ## A025930.P14757359268081125481

`Δ[A025933(n)-A021194(n)]`
-/

namespace A025930.P14757359268081125481
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025933 n - A021194 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025930.P14757359268081125481

namespace A025930

/-- `Δ[A025933(n)-A021194(n)]` -/
def P14757359268081125481.Spec : Prop :=
  ∀ n, P14757359268081125481.a n = A025930 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14757359268081125481.correct : P14757359268081125481.Spec := by
  sequence_tactic Tactics.common_recurrence [A025930] [A025930.P14757359268081125481.f1, A025930.P14757359268081125481.a, A025930.P13601756097548245917.a] [A021194, A021194.P16034336651775927824.a, A025933, A025933.P2437984052192019539.a] {expansion := "canonical", numerator := [1], denominator := [1, -16, 91, -216, 180], common := [1, -34, 480, -3662, 16439, -44256, 69480, -57888, 19440], part := [1, -34, 480, -3662, 16439, -44256, 69480, -57888, 19440], cofactor := [1, -18, 101, -192, 108], base := 8, partial_sum := 0, terms := [[[1], [1, -18, 101, -192, 108], [1, -16, 91, -216, 180], 0, 0, []], [[1], [1, -18, 101, -192, 108], [1, -16, 91, -216, 180], 1, 0, []], [[1], [1, -19, 121, -309, 270], [1, -15, 74, -132, 72], 0, 0, []], [[1], [1, -19, 121, -309, 270], [1, -15, 74, -132, 72], 1, 0, []]]}

end A025930

/-! ## A025930.P6987563292636544264

`A028143(n)/2^n`
-/

namespace A025930.P6987563292636544264
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028143 n : ℚ) / (2 ^ n : ℚ)

end

end A025930.P6987563292636544264

namespace A025930

/-- `A028143(n)/2^n` -/
def P6987563292636544264.Spec : Prop :=
  ∀ n, P6987563292636544264.a n = (A025930 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P6987563292636544264.correct : P6987563292636544264.Spec := by
  sequence_tactic Tactics.window7_closers_references [A025930] [A025930.P6987563292636544264.a, A025930.P13601756097548245917.a] [A028143, A028143.P6670243580373800176.a]

end A025930

/-!
# A025931: Expansion of 1/((1-2x)(1-3x)(1-5x)(1-7x)).

The programs for A025931, the canonical program `A025931.P6192433816313007881` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025931 has offset 0).

The definition of A025931 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-17x+101x^2-247x^3+210x^4))` (program `A025931.P6192433816313007881`, by `A025931.P6192433816313007881.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025931.P6192433816313007881

`ogf(1/(1-17x+101x^2-247x^3+210x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025931

/-- `ogf(1/(1-17x+101x^2-247x^3+210x^4))` -/
def P6192433816313007881.Spec : Prop :=
  ∀ n, P6192433816313007881.a n = A025931 n

theorem P6192433816313007881.correct : P6192433816313007881.Spec := by
  intro n
  simp only [A025931]

end A025931

/-! ## A025931.P11962682644410642077

`12*a(n-1)-35*a(n-2)+3^(n+1)-2^(n+1)` with `a(0)=1, a(1)=17`
-/

namespace A025931.P11962682644410642077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 17] fun n a =>
  12 * a (n - 1) - 35 * a (n - 2) + (3 ^ (n + 1) : ℤ) - (2 ^ (n + 1) : ℤ)

end

end A025931.P11962682644410642077

namespace A025931

/-- `12*a(n-1)-35*a(n-2)+3^(n+1)-2^(n+1)` -/
def P11962682644410642077.Spec : Prop :=
  ∀ n, P11962682644410642077.a n = A025931 n

/-- Found by the tactic `generating_function`. -/
theorem P11962682644410642077.correct : P11962682644410642077.Spec := by
  sequence_tactic Tactics.generating_function [A025931] [A025931.P11962682644410642077.a, A025931.P6192433816313007881.a] [] {numerator := [1], denominator := [1, -17, 101, -247, 210], expansion := "canonical", seeds := 2, shifts := [1, 2], features := ["zpow"]}

end A025931

/-! ## A025931.P11152750928792283087

`7^(n+3)/40-2^(n+3)/15+3^(n+3)/8-5^(n+3)/12`
-/

namespace A025931.P11152750928792283087
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (7 ^ (n + 3) : ℚ) / 40 - (2 ^ (n + 3) : ℚ) / 15 + (3 ^ (n + 3) : ℚ) / 8 - (5 ^ (n + 3) : ℚ) / 12

end

end A025931.P11152750928792283087

namespace A025931

/-- `7^(n+3)/40-2^(n+3)/15+3^(n+3)/8-5^(n+3)/12` -/
def P11152750928792283087.Spec : Prop :=
  ∀ n, P11152750928792283087.a n = (A025931 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P11152750928792283087.correct : P11152750928792283087.Spec := by
  sequence_tactic Tactics.generating_function [A025931] [A025931.P11152750928792283087.a, A025931.P6192433816313007881.a] [] {numerator := [1], denominator := [1, -17, 101, -247, 210], expansion := "canonical", features := []}

end A025931

/-! ## A025931.P7395485328306958415

`(A025937(n)+A025930(n))/2`
-/

namespace A025931.P7395485328306958415
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A025937 n + A025930 n : ℚ) / 2

end

end A025931.P7395485328306958415

namespace A025931

/-- `(A025937(n)+A025930(n))/2` -/
def P7395485328306958415.Spec : Prop :=
  ∀ n, P7395485328306958415.a n = (A025931 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P7395485328306958415.correct : P7395485328306958415.Spec := by
  sequence_tactic Tactics.common_recurrence [A025931] [A025931.P7395485328306958415.a, A025931.P6192433816313007881.a] [A025930, A025930.P13601756097548245917.a, A025937, A025937.P16511030986786114502.a] {expansion := "canonical", numerator := [1], denominator := [1, -17, 101, -247, 210], common := [1, -33, 464, -3626, 17205, -50713, 90642, -89820, 37800], part := [1, -33, 464, -3626, 17205, -50713, 90642, -89820, 37800], cofactor := [1, -16, 91, -216, 180], base := 8, partial_sum := 0, terms := [[[1], [1, -16, 91, -216, 180], [1, -17, 101, -247, 210], 0, 0, []], [[1], [1, -18, 113, -288, 252], [1, -15, 81, -185, 150], 0, 0, []]]}

end A025931

/-! ## A025931.P11961054111987110645

`(A016276(n+1)-A016273(n+1))/2`
-/

namespace A025931.P11961054111987110645
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016276 (n + 1) - A016273 (n + 1) : ℚ) / 2

end

end A025931.P11961054111987110645

namespace A025931

/-- `(A016276(n+1)-A016273(n+1))/2` -/
def P11961054111987110645.Spec : Prop :=
  ∀ n, P11961054111987110645.a n = (A025931 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P11961054111987110645.correct : P11961054111987110645.Spec := by
  sequence_tactic Tactics.common_recurrence [A025931] [A025931.P11961054111987110645.a, A025931.P6192433816313007881.a] [A016273, A016273.P7529474171696526174.a, A016276, A016276.P12987353142247608090.a] {expansion := "canonical", numerator := [1], denominator := [1, -17, 101, -247, 210], common := [1, -17, 101, -247, 210], part := [1, -17, 101, -247, 210], cofactor := [1], base := 4, partial_sum := 0, terms := [[[1], [1, -10, 31, -30], [1, -7], 1, 0, []], [[1], [1, -12, 41, -42], [1, -5], 1, 0, []]]}

end A025931

/-! ## A025931.P18063745677517544367

`A124960(A055999(n)+10)`
-/

namespace A025931.P18063745677517544367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124960 (A055999 n + 10).toNat

end

end A025931.P18063745677517544367

namespace A025931

/-- `A124960(A055999(n)+10)` -/
def P18063745677517544367.Spec : Prop :=
  ∀ n, P18063745677517544367.a n = A025931 n

end A025931

/-! ## A025931.P16862561649081987685

`record[A343751(A052905(n))]`
-/

namespace A025931.P16862561649081987685
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343751 (A052905 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A025931.P16862561649081987685

namespace A025931

/-- `record[A343751(A052905(n))]` -/
def P16862561649081987685.Spec : Prop :=
  ∀ n, P16862561649081987685.a n = A025931 n

end A025931

/-! ## A025931.P17633772081934309352

`A343751(A052905(n+2))`
-/

namespace A025931.P17633772081934309352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343751 (A052905 (n + 2)).toNat

end

end A025931.P17633772081934309352

namespace A025931

/-- `A343751(A052905(n+2))` -/
def P17633772081934309352.Spec : Prop :=
  ∀ n, P17633772081934309352.a n = A025931 n

end A025931

/-!
# A025932: Expansion of 1/((1-2*x)*(1-3*x)*(1-5*x)*(1-8*x)).

The programs for A025932, the canonical program `A025932.P6774253899231698380` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025932 has offset 0).

The definition of A025932 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-18x+111x^2-278x^3+240x^4))` (program `A025932.P6774253899231698380`, by `A025932.P6774253899231698380.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025932.P6774253899231698380

`ogf(1/(1-18x+111x^2-278x^3+240x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025932

/-- `ogf(1/(1-18x+111x^2-278x^3+240x^4))` -/
def P6774253899231698380.Spec : Prop :=
  ∀ n, P6774253899231698380.a n = A025932 n

theorem P6774253899231698380.correct : P6774253899231698380.Spec := by
  intro n
  simp only [A025932]

end A025932

/-! ## A025932.P1785981771769670932

`3^(n+1)-2^(n+1)+13*a(n-1)-40*a(n-2)` with `a(0)=1, a(1)=18`
-/

namespace A025932.P1785981771769670932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 18] fun n a =>
  (3 ^ (n + 1) : ℤ) - (2 ^ (n + 1) : ℤ) + 13 * a (n - 1) - 40 * a (n - 2)

end

end A025932.P1785981771769670932

namespace A025932

/-- `3^(n+1)-2^(n+1)+13*a(n-1)-40*a(n-2)` -/
def P1785981771769670932.Spec : Prop :=
  ∀ n, P1785981771769670932.a n = A025932 n

/-- Found by the tactic `generating_function`. -/
theorem P1785981771769670932.correct : P1785981771769670932.Spec := by
  sequence_tactic Tactics.generating_function [A025932] [A025932.P1785981771769670932.a, A025932.P6774253899231698380.a] [] {numerator := [1], denominator := [1, -18, 111, -278, 240], expansion := "canonical", seeds := 2, shifts := [1, 2], features := ["zpow"]}

end A025932

/-! ## A025932.P404040176345678689

`A016277(n)+5*a(n-1)` with `a(0)=1`
-/

namespace A025932.P404040176345678689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016277 n + 5 * a (n - 1)

end

end A025932.P404040176345678689

namespace A025932

/-- `A016277(n)+5*a(n-1)` -/
def P404040176345678689.Spec : Prop :=
  ∀ n, P404040176345678689.a n = A025932 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P404040176345678689.correct : P404040176345678689.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025932] [A025932.P404040176345678689.a, A025932.P6774253899231698380.a] [A016277, A016277.P16052130479154128871.a]

end A025932

/-! ## A025932.P8622591715358239679

`a(n-1)+A017521(n)+a(n-1)` with `a(0)=1`
-/

namespace A025932.P8622591715358239679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A017521 n + a (n - 1))

end

end A025932.P8622591715358239679

namespace A025932

/-- `a(n-1)+A017521(n)+a(n-1)` -/
def P8622591715358239679.Spec : Prop :=
  ∀ n, P8622591715358239679.a n = A025932 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8622591715358239679.correct : P8622591715358239679.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025932] [A025932.P8622591715358239679.a, A025932.P6774253899231698380.a] [A017521, A017521.P10679545054611461736.a]

end A025932

/-! ## A025932.P12296642787722747880

`2*A021129(n)-A021044(n)`
-/

namespace A025932.P12296642787722747880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021129 n - A021044 n

end

end A025932.P12296642787722747880

namespace A025932

/-- `2*A021129(n)-A021044(n)` -/
def P12296642787722747880.Spec : Prop :=
  ∀ n, P12296642787722747880.a n = A025932 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12296642787722747880.correct : P12296642787722747880.Spec := by
  sequence_tactic Tactics.common_recurrence [A025932] [A025932.P12296642787722747880.a, A025932.P6774253899231698380.a] [A021044, A021044.P7725288055420087983.a, A021129, A021129.P11801104752661509616.a] {expansion := "canonical", numerator := [1], denominator := [1, -18, 111, -278, 240], common := [1, -32, 422, -2988, 12421, -31060, 45620, -35904, 11520], part := [1, -32, 422, -2988, 12421, -31060, 45620, -35904, 11520], cofactor := [1, -14, 59, -94, 48], base := 8, partial_sum := 0, terms := [[[1], [1, -14, 59, -94, 48], [1, -18, 111, -278, 240], 0, 0, []], [[1], [1, -16, 81, -146, 80], [1, -16, 85, -186, 144], 0, 0, []]]}

end A025932

/-! ## A025932.P11579255195496249102

`A025934(n)+A025949(n)-A025998(n)`
-/

namespace A025932.P11579255195496249102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025934 n + (A025949 n - A025998 n)

end

end A025932.P11579255195496249102

namespace A025932

/-- `A025934(n)+A025949(n)-A025998(n)` -/
def P11579255195496249102.Spec : Prop :=
  ∀ n, P11579255195496249102.a n = A025932 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11579255195496249102.correct : P11579255195496249102.Spec := by
  sequence_tactic Tactics.common_recurrence [A025932] [A025932.P11579255195496249102.a, A025932.P6774253899231698380.a] [A025934, A025934.P7806361068706034674.a, A025949, A025949.P18230896524775221650.a, A025998, A025998.P7992914598017662114.a] {expansion := "canonical", numerator := [1], denominator := [1, -18, 111, -278, 240], common := [1, -38, 602, -5196, 26761, -84358, 159260, -165000, 72000], part := [1, -38, 602, -5196, 26761, -84358, 159260, -165000, 72000], cofactor := [1, -20, 131, -340, 300], base := 8, partial_sum := 0, terms := [[[1], [1, -20, 131, -340, 300], [1, -18, 111, -278, 240], 0, 0, []], [[1], [1, -23, 176, -508, 480], [1, -15, 81, -185, 150], 0, 0, []], [[1], [1, -25, 216, -740, 800], [1, -13, 61, -123, 90], 0, 0, []]]}

end A025932

/-! ## A025932.P6858215321289289738

`2*A025935(n)-A025950(n)`
-/

namespace A025932.P6858215321289289738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025935 n - A025950 n

end

end A025932.P6858215321289289738

namespace A025932

/-- `2*A025935(n)-A025950(n)` -/
def P6858215321289289738.Spec : Prop :=
  ∀ n, P6858215321289289738.a n = A025932 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6858215321289289738.correct : P6858215321289289738.Spec := by
  sequence_tactic Tactics.common_recurrence [A025932] [A025932.P6858215321289289738.a, A025932.P6774253899231698380.a] [A025935, A025935.P573524739943700715.a, A025950, A025950.P8020826076332995931.a] {expansion := "canonical", numerator := [1], denominator := [1, -18, 111, -278, 240], common := [1, -39, 630, -5518, 28737, -91359, 173608, -180780, 79200], part := [1, -39, 630, -5518, 28737, -91359, 173608, -180780, 79200], cofactor := [1, -21, 141, -371, 330], base := 8, partial_sum := 0, terms := [[[1], [1, -21, 141, -371, 330], [1, -18, 111, -278, 240], 0, 0, []], [[1], [1, -24, 189, -554, 528], [1, -15, 81, -185, 150], 0, 0, []]]}

end A025932

/-! ## A025932.P18271078055073351061

`A025935(n)-(A028066(n)-A025950(n))`
-/

namespace A025932.P18271078055073351061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025935 n - (A028066 n - A025950 n)

end

end A025932.P18271078055073351061

namespace A025932

/-- `A025935(n)-(A028066(n)-A025950(n))` -/
def P18271078055073351061.Spec : Prop :=
  ∀ n, P18271078055073351061.a n = A025932 n

end A025932

/-!
# A025933: Expansion of 1/((1-2*x)*(1-3*x)*(1-5*x)*(1-9*x)).

The programs for A025933, the canonical program `A025933.P2437984052192019539` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025933 has offset 0).

The definition of A025933 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-19x+121x^2-309x^3+270x^4))` (program `A025933.P2437984052192019539`, by `A025933.P2437984052192019539.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025933.P2437984052192019539

`ogf(1/(1-19x+121x^2-309x^3+270x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025933

/-- `ogf(1/(1-19x+121x^2-309x^3+270x^4))` -/
def P2437984052192019539.Spec : Prop :=
  ∀ n, P2437984052192019539.a n = A025933 n

theorem P2437984052192019539.correct : P2437984052192019539.Spec := by
  intro n
  simp only [A025933]

end A025933

/-! ## A025933.P531526044728121233

`3^(n+1)-2^(n+1)+14*a(n-1)-45*a(n-2)` with `a(0)=1, a(1)=19`
-/

namespace A025933.P531526044728121233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 19] fun n a =>
  (3 ^ (n + 1) : ℤ) - (2 ^ (n + 1) : ℤ) + 14 * a (n - 1) - 45 * a (n - 2)

end

end A025933.P531526044728121233

namespace A025933

/-- `3^(n+1)-2^(n+1)+14*a(n-1)-45*a(n-2)` -/
def P531526044728121233.Spec : Prop :=
  ∀ n, P531526044728121233.a n = A025933 n

/-- Found by the tactic `generating_function`. -/
theorem P531526044728121233.correct : P531526044728121233.Spec := by
  sequence_tactic Tactics.generating_function [A025933] [A025933.P531526044728121233.a, A025933.P2437984052192019539.a] [] {numerator := [1], denominator := [1, -19, 121, -309, 270], expansion := "canonical", seeds := 2, shifts := [1, 2], features := ["zpow"]}

end A025933

/-! ## A025933.P2737992040799316321

`(9^(n+3)-7*5^(n+3)+14*3^(n+3)-8*2^(n+3))/168`
-/

namespace A025933.P2737992040799316321
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((9 ^ (n + 3) : ℤ) - (7 * 5 ^ (n + 3) : ℤ) + (14 * 3 ^ (n + 3) : ℤ) - (8 * 2 ^ (n + 3) : ℤ) : ℚ) / 168

end

end A025933.P2737992040799316321

namespace A025933

/-- `(9^(n+3)-7*5^(n+3)+14*3^(n+3)-8*2^(n+3))/168` -/
def P2737992040799316321.Spec : Prop :=
  ∀ n, P2737992040799316321.a n = (A025933 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P2737992040799316321.correct : P2737992040799316321.Spec := by
  sequence_tactic Tactics.generating_function [A025933] [A025933.P2737992040799316321.a, A025933.P2437984052192019539.a] [] {numerator := [1], denominator := [1, -19, 121, -309, 270], expansion := "canonical", features := ["zpow"]}

end A025933

/-! ## A025933.P6470061855104981909

`A016298(n)+3*a(n-1)` with `a(0)=1`
-/

namespace A025933.P6470061855104981909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016298 n + 3 * a (n - 1)

end

end A025933.P6470061855104981909

namespace A025933

/-- `A016298(n)+3*a(n-1)` -/
def P6470061855104981909.Spec : Prop :=
  ∀ n, P6470061855104981909.a n = A025933 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6470061855104981909.correct : P6470061855104981909.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025933] [A025933.P6470061855104981909.a, A025933.P2437984052192019539.a] [A016298, A016298.P4630635340952147726.a]

end A025933

/-! ## A025933.P10683564046933657694

`A016278(n)+5*a(n-1)` with `a(0)=1`
-/

namespace A025933.P10683564046933657694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016278 n + 5 * a (n - 1)

end

end A025933.P10683564046933657694

namespace A025933

/-- `A016278(n)+5*a(n-1)` -/
def P10683564046933657694.Spec : Prop :=
  ∀ n, P10683564046933657694.a n = A025933 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10683564046933657694.correct : P10683564046933657694.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025933] [A025933.P10683564046933657694.a, A025933.P2437984052192019539.a] [A016278, A016278.P17667329446787708800.a]

end A025933

/-! ## A025933.P13265959591607132602

`a(n-1)+A017897(n)+a(n-1)` with `a(0)=1`
-/

namespace A025933.P13265959591607132602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A017897 n + a (n - 1))

end

end A025933.P13265959591607132602

namespace A025933

/-- `a(n-1)+A017897(n)+a(n-1)` -/
def P13265959591607132602.Spec : Prop :=
  ∀ n, P13265959591607132602.a n = A025933 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13265959591607132602.correct : P13265959591607132602.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025933] [A025933.P13265959591607132602.a, A025933.P2437984052192019539.a] [A017897, A017897.P2525584108871972668.a]

end A025933

/-! ## A025933.P17806671564193803717

`2*A021048(n)-A021024(n)`
-/

namespace A025933.P17806671564193803717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021048 n - A021024 n

end

end A025933.P17806671564193803717

namespace A025933

/-- `2*A021048(n)-A021024(n)` -/
def P17806671564193803717.Spec : Prop :=
  ∀ n, P17806671564193803717.a n = A025933 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17806671564193803717.correct : P17806671564193803717.Spec := by
  sequence_tactic Tactics.common_recurrence [A025933] [A025933.P17806671564193803717.a, A025933.P2437984052192019539.a] [A021024, A021024.P4854971225598141455.a, A021048, A021048.P10855668712314099658.a] {expansion := "canonical", numerator := [1], denominator := [1, -19, 121, -309, 270], common := [1, -30, 371, -2480, 9819, -23590, 33549, -25740, 8100], part := [1, -30, 371, -2480, 9819, -23590, 33549, -25740, 8100], cofactor := [1, -11, 41, -61, 30], base := 8, partial_sum := 0, terms := [[[1], [1, -11, 41, -61, 30], [1, -19, 121, -309, 270], 0, 0, []], [[1], [1, -15, 65, -105, 54], [1, -15, 81, -185, 150], 0, 0, []]]}

end A025933

/-! ## A025933.P9230789155972663803

`2*A025944(n)-A025993(n)`
-/

namespace A025933.P9230789155972663803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025944 n - A025993 n

end

end A025933.P9230789155972663803

namespace A025933

/-- `2*A025944(n)-A025993(n)` -/
def P9230789155972663803.Spec : Prop :=
  ∀ n, P9230789155972663803.a n = A025933 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9230789155972663803.correct : P9230789155972663803.Spec := by
  sequence_tactic Tactics.common_recurrence [A025933] [A025933.P9230789155972663803.a, A025933.P2437984052192019539.a] [A025944, A025944.P1272182225050074504.a, A025993, A025993.P17603860264064529613.a] {expansion := "canonical", numerator := [1], denominator := [1, -19, 121, -309, 270], common := [1, -40, 669, -6092, 32975, -108624, 212967, -227772, 102060], part := [1, -40, 669, -6092, 32975, -108624, 212967, -227772, 102060], cofactor := [1, -21, 149, -411, 378], base := 8, partial_sum := 0, terms := [[[1], [1, -21, 149, -411, 378], [1, -19, 121, -309, 270], 0, 0, []], [[1], [1, -23, 185, -601, 630], [1, -17, 93, -207, 162], 0, 0, []]]}

end A025933

/-! ## A025933.P6697797044136780559

`A025937(n)+A025993(n)-A025988(n)`
-/

namespace A025933.P6697797044136780559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025937 n + (A025993 n - A025988 n)

end

end A025933.P6697797044136780559

namespace A025933

/-- `A025937(n)+A025993(n)-A025988(n)` -/
def P6697797044136780559.Spec : Prop :=
  ∀ n, P6697797044136780559.a n = A025933 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6697797044136780559.correct : P6697797044136780559.Spec := by
  sequence_tactic Tactics.common_recurrence [A025933] [A025933.P6697797044136780559.a, A025933.P2437984052192019539.a] [A025937, A025937.P16511030986786114502.a, A025988, A025988.P17696563055670888345.a, A025993, A025993.P17603860264064529613.a] {expansion := "canonical", numerator := [1], denominator := [1, -19, 121, -309, 270], common := [1, -37, 576, -4922, 25229, -79413, 149994, -155628, 68040], part := [1, -37, 576, -4922, 25229, -79413, 149994, -155628, 68040], cofactor := [1, -18, 113, -288, 252], base := 8, partial_sum := 0, terms := [[[1], [1, -18, 113, -288, 252], [1, -19, 121, -309, 270], 0, 0, []], [[1], [1, -22, 169, -528, 540], [1, -15, 77, -165, 126], 0, 0, []], [[1], [1, -23, 185, -601, 630], [1, -14, 69, -144, 108], 0, 0, []]]}

end A025933

/-!
# A025934: Expansion of 1/((1-2*x)*(1-3*x)*(1-5*x)*(1-10*x)).

The programs for A025934, the canonical program `A025934.P7806361068706034674` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025934 has offset 0).

The definition of A025934 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-20x+131x^2-340x^3+300x^4))` (program `A025934.P7806361068706034674`, by `A025934.P7806361068706034674.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025934.P80961721417612360

`3^(n+1)-2^(n+1)+15*a(n-1)-50*a(n-2)` with `a(0)=1, a(1)=20`
-/

namespace A025934.P80961721417612360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 20] fun n a =>
  (3 ^ (n + 1) : ℤ) - (2 ^ (n + 1) : ℤ) + 15 * a (n - 1) - 50 * a (n - 2)

end

end A025934.P80961721417612360

namespace A025934

/-- `3^(n+1)-2^(n+1)+15*a(n-1)-50*a(n-2)` -/
def P80961721417612360.Spec : Prop :=
  ∀ n, P80961721417612360.a n = A025934 n

/-- Found by the tactic `generating_function`. -/
theorem P80961721417612360.correct : P80961721417612360.Spec := by
  sequence_tactic Tactics.generating_function [A025934] [A025934.P80961721417612360.a, A025934.P7806361068706034674.a] [] {numerator := [1], denominator := [1, -20, 131, -340, 300], expansion := "canonical", seeds := 2, shifts := [1, 2], features := ["zpow"]}

end A025934

/-! ## A025934.P7806361068706034674

`ogf(1/(1-20x+131x^2-340x^3+300x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025934

/-- `ogf(1/(1-20x+131x^2-340x^3+300x^4))` -/
def P7806361068706034674.Spec : Prop :=
  ∀ n, P7806361068706034674.a n = A025934 n

theorem P7806361068706034674.correct : P7806361068706034674.Spec := by
  intro n
  simp only [A025934]

end A025934

/-! ## A025934.P18251923673346951610

`A017916(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A025934.P18251923673346951610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A017916 n + 2 * a (n - 1)

end

end A025934.P18251923673346951610

namespace A025934

/-- `A017916(n)+2*a(n-1)` -/
def P18251923673346951610.Spec : Prop :=
  ∀ n, P18251923673346951610.a n = A025934 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18251923673346951610.correct : P18251923673346951610.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025934] [A025934.P18251923673346951610.a, A025934.P7806361068706034674.a] [A017916, A017916.P17752855849960324387.a]

end A025934

/-! ## A025934.P7126587167476574933

`A016273(n)+10*a(n-1)` with `a(0)=1`
-/

namespace A025934.P7126587167476574933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016273 n + 10 * a (n - 1)

end

end A025934.P7126587167476574933

namespace A025934

/-- `A016273(n)+10*a(n-1)` -/
def P7126587167476574933.Spec : Prop :=
  ∀ n, P7126587167476574933.a n = A025934 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7126587167476574933.correct : P7126587167476574933.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025934] [A025934.P7126587167476574933.a, A025934.P7806361068706034674.a] [A016273, A016273.P7529474171696526174.a]

end A025934

/-! ## A025934.P16851152268467588529

`2*A016279(n)-A016273(n)`
-/

namespace A025934.P16851152268467588529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016279 n - A016273 n

end

end A025934.P16851152268467588529

namespace A025934

/-- `2*A016279(n)-A016273(n)` -/
def P16851152268467588529.Spec : Prop :=
  ∀ n, P16851152268467588529.a n = A025934 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16851152268467588529.correct : P16851152268467588529.Spec := by
  sequence_tactic Tactics.common_recurrence [A025934] [A025934.P16851152268467588529.a, A025934.P7806361068706034674.a] [A016273, A016273.P7529474171696526174.a, A016279, A016279.P18218203448534516739.a] {expansion := "canonical", numerator := [1], denominator := [1, -20, 131, -340, 300], common := [1, -20, 131, -340, 300], part := [1, -20, 131, -340, 300], cofactor := [1], base := 4, partial_sum := 0, terms := [[[1], [1, -10, 31, -30], [1, -10], 0, 0, []], [[1], [1, -15, 56, -60], [1, -5], 0, 0, []]]}

end A025934

/-! ## A025934.P11693579533956375841

`2*A021144(n)-A021049(n)`
-/

namespace A025934.P11693579533956375841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021144 n - A021049 n

end

end A025934.P11693579533956375841

namespace A025934

/-- `2*A021144(n)-A021049(n)` -/
def P11693579533956375841.Spec : Prop :=
  ∀ n, P11693579533956375841.a n = A025934 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11693579533956375841.correct : P11693579533956375841.Spec := by
  sequence_tactic Tactics.common_recurrence [A025934] [A025934.P11693579533956375841.a, A025934.P7806361068706034674.a] [A021049, A021049.P12472805449362523376.a, A021144, A021144.P1040866349038426301.a] {expansion := "canonical", numerator := [1], denominator := [1, -20, 131, -340, 300], common := [1, -36, 522, -3972, 17421, -45336, 68600, -55200, 18000], part := [1, -36, 522, -3972, 17421, -45336, 68600, -55200, 18000], cofactor := [1, -16, 71, -116, 60], base := 8, partial_sum := 0, terms := [[[1], [1, -16, 71, -116, 60], [1, -20, 131, -340, 300], 0, 0, []], [[1], [1, -18, 97, -180, 100], [1, -18, 101, -228, 180], 0, 0, []]]}

end A025934

/-! ## A025934.P7753159860097793648

`2*A021464(n)-A021144(n)`
-/

namespace A025934.P7753159860097793648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021464 n - A021144 n

end

end A025934.P7753159860097793648

namespace A025934

/-- `2*A021464(n)-A021144(n)` -/
def P7753159860097793648.Spec : Prop :=
  ∀ n, P7753159860097793648.a n = A025934 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7753159860097793648.correct : P7753159860097793648.Spec := by
  sequence_tactic Tactics.common_recurrence [A025934] [A025934.P7753159860097793648.a, A025934.P7806361068706034674.a] [A021144, A021144.P1040866349038426301.a, A021464, A021464.P15147923074116986162.a] {expansion := "canonical", numerator := [1], denominator := [1, -20, 131, -340, 300], common := [1, -38, 588, -4818, 22827, -63960, 103400, -88000, 30000], part := [1, -38, 588, -4818, 22827, -63960, 103400, -88000, 30000], cofactor := [1, -18, 97, -180, 100], base := 8, partial_sum := 0, terms := [[[1], [1, -18, 97, -180, 100], [1, -20, 131, -340, 300], 0, 0, []], [[1], [1, -19, 113, -245, 150], [1, -19, 114, -260, 200], 0, 0, []]]}

end A025934

/-! ## A025934.P6865410846790494367

`Δ[A021464(n)-A021144(n)]`
-/

namespace A025934.P6865410846790494367
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021464 n - A021144 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025934.P6865410846790494367

namespace A025934

/-- `Δ[A021464(n)-A021144(n)]` -/
def P6865410846790494367.Spec : Prop :=
  ∀ n, P6865410846790494367.a n = A025934 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6865410846790494367.correct : P6865410846790494367.Spec := by
  sequence_tactic Tactics.common_recurrence [A025934] [A025934.P6865410846790494367.f1, A025934.P6865410846790494367.a, A025934.P7806361068706034674.a] [A021144, A021144.P1040866349038426301.a, A021464, A021464.P15147923074116986162.a] {expansion := "canonical", numerator := [1], denominator := [1, -20, 131, -340, 300], common := [1, -38, 588, -4818, 22827, -63960, 103400, -88000, 30000], part := [1, -38, 588, -4818, 22827, -63960, 103400, -88000, 30000], cofactor := [1, -18, 97, -180, 100], base := 8, partial_sum := 0, terms := [[[1], [1, -18, 97, -180, 100], [1, -20, 131, -340, 300], 0, 0, []], [[1], [1, -18, 97, -180, 100], [1, -20, 131, -340, 300], 1, 0, []], [[1], [1, -19, 113, -245, 150], [1, -19, 114, -260, 200], 0, 0, []], [[1], [1, -19, 113, -245, 150], [1, -19, 114, -260, 200], 1, 0, []]]}

end A025934

/-! ## A025934.P17799157542419452671

`A025932(n)+A025998(n)-A025949(n)`
-/

namespace A025934.P17799157542419452671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025932 n + (A025998 n - A025949 n)

end

end A025934.P17799157542419452671

namespace A025934

/-- `A025932(n)+A025998(n)-A025949(n)` -/
def P17799157542419452671.Spec : Prop :=
  ∀ n, P17799157542419452671.a n = A025934 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17799157542419452671.correct : P17799157542419452671.Spec := by
  sequence_tactic Tactics.common_recurrence [A025934] [A025934.P17799157542419452671.a, A025934.P7806361068706034674.a] [A025932, A025932.P6774253899231698380.a, A025949, A025949.P18230896524775221650.a, A025998, A025998.P7992914598017662114.a] {expansion := "canonical", numerator := [1], denominator := [1, -20, 131, -340, 300], common := [1, -38, 602, -5196, 26761, -84358, 159260, -165000, 72000], part := [1, -38, 602, -5196, 26761, -84358, 159260, -165000, 72000], cofactor := [1, -18, 111, -278, 240], base := 8, partial_sum := 0, terms := [[[1], [1, -18, 111, -278, 240], [1, -20, 131, -340, 300], 0, 0, []], [[1], [1, -23, 176, -508, 480], [1, -15, 81, -185, 150], 0, 0, []], [[1], [1, -25, 216, -740, 800], [1, -13, 61, -123, 90], 0, 0, []]]}

end A025934

/-! ## A025934.P6487786975743469604

`A025936(n)+A025956(n)-A026241(n)`
-/

namespace A025934.P6487786975743469604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025936 n + (A025956 n - A026241 n)

end

end A025934.P6487786975743469604

namespace A025934

/-- `A025936(n)+A025956(n)-A026241(n)` -/
def P6487786975743469604.Spec : Prop :=
  ∀ n, P6487786975743469604.a n = A025934 n

end A025934

/-!
# A025935: Expansion of 1/((1-2*x)*(1-3*x)*(1-5*x)*(1-11*x)).

The programs for A025935, the canonical program `A025935.P573524739943700715` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025935 has offset 0).

The definition of A025935 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-21x+141x^2-371x^3+330x^4))` (program `A025935.P573524739943700715`, by `A025935.P573524739943700715.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025935.P573524739943700715

`ogf(1/(1-21x+141x^2-371x^3+330x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025935

/-- `ogf(1/(1-21x+141x^2-371x^3+330x^4))` -/
def P573524739943700715.Spec : Prop :=
  ∀ n, P573524739943700715.a n = A025935 n

theorem P573524739943700715.correct : P573524739943700715.Spec := by
  intro n
  simp only [A025935]

end A025935

/-! ## A025935.P13333816258714506073

`3^(n+1)-2^(n+1)+16*a(n-1)-55*a(n-2)` with `a(0)=1, a(1)=21`
-/

namespace A025935.P13333816258714506073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 21] fun n a =>
  (3 ^ (n + 1) : ℤ) - (2 ^ (n + 1) : ℤ) + 16 * a (n - 1) - 55 * a (n - 2)

end

end A025935.P13333816258714506073

namespace A025935

/-- `3^(n+1)-2^(n+1)+16*a(n-1)-55*a(n-2)` -/
def P13333816258714506073.Spec : Prop :=
  ∀ n, P13333816258714506073.a n = A025935 n

/-- Found by the tactic `generating_function`. -/
theorem P13333816258714506073.correct : P13333816258714506073.Spec := by
  sequence_tactic Tactics.generating_function [A025935] [A025935.P13333816258714506073.a, A025935.P573524739943700715.a] [] {numerator := [1], denominator := [1, -21, 141, -371, 330], expansion := "canonical", seeds := 2, shifts := [1, 2], features := ["zpow"]}

end A025935

/-! ## A025935.P1010173707739431780

`3^(n+3)/16+11^(n+3)/432-2^(n+3)/27-5^(n+3)/36`
-/

namespace A025935.P1010173707739431780
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 ^ (n + 3) : ℚ) / 16 + (11 ^ (n + 3) : ℚ) / 432 - (2 ^ (n + 3) : ℚ) / 27 - (5 ^ (n + 3) : ℚ) / 36

end

end A025935.P1010173707739431780

namespace A025935

/-- `3^(n+3)/16+11^(n+3)/432-2^(n+3)/27-5^(n+3)/36` -/
def P1010173707739431780.Spec : Prop :=
  ∀ n, P1010173707739431780.a n = (A025935 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P1010173707739431780.correct : P1010173707739431780.Spec := by
  sequence_tactic Tactics.generating_function [A025935] [A025935.P1010173707739431780.a, A025935.P573524739943700715.a] [] {numerator := [1], denominator := [1, -21, 141, -371, 330], expansion := "canonical", features := []}

end A025935

/-! ## A025935.P9713336548855022338

`(A025950(n)+A025932(n))/2`
-/

namespace A025935.P9713336548855022338
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A025950 n + A025932 n : ℚ) / 2

end

end A025935.P9713336548855022338

namespace A025935

/-- `(A025950(n)+A025932(n))/2` -/
def P9713336548855022338.Spec : Prop :=
  ∀ n, P9713336548855022338.a n = (A025935 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P9713336548855022338.correct : P9713336548855022338.Spec := by
  sequence_tactic Tactics.common_recurrence [A025935] [A025935.P9713336548855022338.a, A025935.P573524739943700715.a] [A025932, A025932.P6774253899231698380.a, A025950, A025950.P8020826076332995931.a] {expansion := "canonical", numerator := [1], denominator := [1, -21, 141, -371, 330], common := [1, -39, 630, -5518, 28737, -91359, 173608, -180780, 79200], part := [1, -39, 630, -5518, 28737, -91359, 173608, -180780, 79200], cofactor := [1, -18, 111, -278, 240], base := 8, partial_sum := 0, terms := [[[1], [1, -18, 111, -278, 240], [1, -21, 141, -371, 330], 0, 0, []], [[1], [1, -24, 189, -554, 528], [1, -15, 81, -185, 150], 0, 0, []]]}

end A025935

/-! ## A025935.P12298669325874582837

`(A025963(n)+A025928(n))/2`
-/

namespace A025935.P12298669325874582837
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A025963 n + A025928 n : ℚ) / 2

end

end A025935.P12298669325874582837

namespace A025935

/-- `(A025963(n)+A025928(n))/2` -/
def P12298669325874582837.Spec : Prop :=
  ∀ n, P12298669325874582837.a n = (A025935 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P12298669325874582837.correct : P12298669325874582837.Spec := by
  sequence_tactic Tactics.common_recurrence [A025935] [A025935.P12298669325874582837.a, A025935.P573524739943700715.a] [A025928, A025928.P12448923680843202092.a, A025963, A025963.P15210157227148246694.a] {expansion := "canonical", numerator := [1], denominator := [1, -21, 141, -371, 330], common := [1, -41, 686, -6126, 32149, -102229, 193484, -200244, 87120], part := [1, -41, 686, -6126, 32149, -102229, 193484, -200244, 87120], cofactor := [1, -20, 125, -310, 264], base := 8, partial_sum := 0, terms := [[[1], [1, -20, 125, -310, 264], [1, -21, 141, -371, 330], 0, 0, []], [[1], [1, -22, 159, -458, 440], [1, -19, 109, -249, 198], 0, 0, []]]}

end A025935

/-! ## A025935.P17457725628086911299

`(A025995(n)+A025931(n))/2`
-/

namespace A025935.P17457725628086911299
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A025995 n + A025931 n : ℚ) / 2

end

end A025935.P17457725628086911299

namespace A025935

/-- `(A025995(n)+A025931(n))/2` -/
def P17457725628086911299.Spec : Prop :=
  ∀ n, P17457725628086911299.a n = (A025935 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P17457725628086911299.correct : P17457725628086911299.Spec := by
  sequence_tactic Tactics.common_recurrence [A025935] [A025935.P17457725628086911299.a, A025935.P573524739943700715.a] [A025931, A025931.P6192433816313007881.a, A025995, A025995.P15709415879383879307.a] {expansion := "canonical", numerator := [1], denominator := [1, -21, 141, -371, 330], common := [1, -38, 599, -5136, 26275, -82318, 154577, -159420, 69300], part := [1, -38, 599, -5136, 26275, -82318, 154577, -159420, 69300], cofactor := [1, -17, 101, -247, 210], base := 8, partial_sum := 0, terms := [[[1], [1, -17, 101, -247, 210], [1, -21, 141, -371, 330], 0, 0, []], [[1], [1, -25, 213, -719, 770], [1, -13, 61, -123, 90], 0, 0, []]]}

end A025935

/-!
# A025936: Expansion of g.f. 1/((1-2*x)*(1-3*x)*(1-5*x)*(1-12*x)).

The programs for A025936, the canonical program `A025936.P16454778568757350075` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025936 has offset 0).

The definition of A025936 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-22x+151x^2-402x^3+360x^4))` (program `A025936.P16454778568757350075`, by `A025936.P16454778568757350075.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025936.P14480381255101287396

`3^(n+1)-2^(n+1)+17*a(n-1)-60*a(n-2)` with `a(0)=1, a(1)=22`
-/

namespace A025936.P14480381255101287396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 22] fun n a =>
  (3 ^ (n + 1) : ℤ) - (2 ^ (n + 1) : ℤ) + 17 * a (n - 1) - 60 * a (n - 2)

end

end A025936.P14480381255101287396

namespace A025936

/-- `3^(n+1)-2^(n+1)+17*a(n-1)-60*a(n-2)` -/
def P14480381255101287396.Spec : Prop :=
  ∀ n, P14480381255101287396.a n = A025936 n

/-- Found by the tactic `generating_function`. -/
theorem P14480381255101287396.correct : P14480381255101287396.Spec := by
  sequence_tactic Tactics.generating_function [A025936] [A025936.P14480381255101287396.a, A025936.P16454778568757350075.a] [] {numerator := [1], denominator := [1, -22, 151, -402, 360], expansion := "canonical", seeds := 2, shifts := [1, 2], features := ["zpow"]}

end A025936

/-! ## A025936.P16454778568757350075

`ogf(1/(1-22x+151x^2-402x^3+360x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025936

/-- `ogf(1/(1-22x+151x^2-402x^3+360x^4))` -/
def P16454778568757350075.Spec : Prop :=
  ∀ n, P16454778568757350075.a n = A025936 n

theorem P16454778568757350075.correct : P16454778568757350075.Spec := by
  intro n
  simp only [A025936]

end A025936

/-! ## A025936.P14210667018804080527

`96*12^n/35+3^(n+1)/2-2^(n+2)/15-5^(n+3)/42`
-/

namespace A025936.P14210667018804080527
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (96 * 12 ^ n : ℚ) / 35 + (3 ^ (n + 1) : ℚ) / 2 - (2 ^ (n + 2) : ℚ) / 15 - (5 ^ (n + 3) : ℚ) / 42

end

end A025936.P14210667018804080527

namespace A025936

/-- `96*12^n/35+3^(n+1)/2-2^(n+2)/15-5^(n+3)/42` -/
def P14210667018804080527.Spec : Prop :=
  ∀ n, P14210667018804080527.a n = (A025936 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P14210667018804080527.correct : P14210667018804080527.Spec := by
  sequence_tactic Tactics.generating_function [A025936] [A025936.P14210667018804080527.a, A025936.P16454778568757350075.a] [] {numerator := [1], denominator := [1, -22, 151, -402, 360], expansion := "canonical", features := []}

end A025936

/-! ## A025936.P9326164131272762852

`(A025964(n)+A025929(n))/2`
-/

namespace A025936.P9326164131272762852
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A025964 n + A025929 n : ℚ) / 2

end

end A025936.P9326164131272762852

namespace A025936

/-- `(A025964(n)+A025929(n))/2` -/
def P9326164131272762852.Spec : Prop :=
  ∀ n, P9326164131272762852.a n = (A025936 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P9326164131272762852.correct : P9326164131272762852.Spec := by
  sequence_tactic Tactics.common_recurrence [A025936] [A025936.P9326164131272762852.a, A025936.P16454778568757350075.a] [A025929, A025929.P1450500254308624067.a, A025964, A025964.P5490970805256872022.a] {expansion := "canonical", numerator := [1], denominator := [1, -22, 151, -402, 360], common := [1, -43, 747, -6857, 36716, -118500, 226800, -236736, 103680], part := [1, -43, 747, -6857, 36716, -118500, 226800, -236736, 103680], cofactor := [1, -21, 134, -336, 288], base := 8, partial_sum := 0, terms := [[[1], [1, -21, 134, -336, 288], [1, -22, 151, -402, 360], 0, 0, []], [[1], [1, -23, 170, -496, 480], [1, -20, 117, -270, 216], 0, 0, []]]}

end A025936

/-! ## A025936.P5350987646050626552

`(A028063(n)+A025931(n))/2`
-/

namespace A025936.P5350987646050626552
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028063 n + A025931 n : ℚ) / 2

end

end A025936.P5350987646050626552

namespace A025936

/-- `(A028063(n)+A025931(n))/2` -/
def P5350987646050626552.Spec : Prop :=
  ∀ n, P5350987646050626552.a n = (A025936 n : ℚ)

end A025936

/-!
# A025937: Expansion of 1/((1-2*x)*(1-3*x)*(1-6*x)*(1-7*x)).

The programs for A025937, the canonical program `A025937.P16511030986786114502` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025937 has offset 0).

The definition of A025937 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-18x+113x^2-288x^3+252x^4))` (program `A025937.P16511030986786114502`, by `A025937.P16511030986786114502.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025937.P16511030986786114502

`ogf(1/(1-18x+113x^2-288x^3+252x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025937

/-- `ogf(1/(1-18x+113x^2-288x^3+252x^4))` -/
def P16511030986786114502.Spec : Prop :=
  ∀ n, P16511030986786114502.a n = A025937 n

theorem P16511030986786114502.correct : P16511030986786114502.Spec := by
  intro n
  simp only [A025937]

end A025937

/-! ## A025937.P10421305209714180165

`3^(n+1)-2^(n+1)+13*a(n-1)-42*a(n-2)` with `a(0)=1, a(1)=18`
-/

namespace A025937.P10421305209714180165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 18] fun n a =>
  (3 ^ (n + 1) : ℤ) - (2 ^ (n + 1) : ℤ) + 13 * a (n - 1) - 42 * a (n - 2)

end

end A025937.P10421305209714180165

namespace A025937

/-- `3^(n+1)-2^(n+1)+13*a(n-1)-42*a(n-2)` -/
def P10421305209714180165.Spec : Prop :=
  ∀ n, P10421305209714180165.a n = A025937 n

/-- Found by the tactic `generating_function`. -/
theorem P10421305209714180165.correct : P10421305209714180165.Spec := by
  sequence_tactic Tactics.generating_function [A025937] [A025937.P10421305209714180165.a, A025937.P16511030986786114502.a] [] {numerator := [1], denominator := [1, -18, 113, -288, 252], expansion := "canonical", seeds := 2, shifts := [1, 2], features := ["zpow"]}

end A025937

/-! ## A025937.P11359240619842648877

`A017931(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A025937.P11359240619842648877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A017931 n + 2 * a (n - 1)

end

end A025937.P11359240619842648877

namespace A025937

/-- `A017931(n)+2*a(n-1)` -/
def P11359240619842648877.Spec : Prop :=
  ∀ n, P11359240619842648877.a n = A025937 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11359240619842648877.correct : P11359240619842648877.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025937] [A025937.P11359240619842648877.a, A025937.P16511030986786114502.a] [A017931, A017931.P12225333675931654244.a]

end A025937

/-! ## A025937.P5445552336311247065

`A016304(n)+3*a(n-1)` with `a(0)=1`
-/

namespace A025937.P5445552336311247065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016304 n + 3 * a (n - 1)

end

end A025937.P5445552336311247065

namespace A025937

/-- `A016304(n)+3*a(n-1)` -/
def P5445552336311247065.Spec : Prop :=
  ∀ n, P5445552336311247065.a n = A025937 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5445552336311247065.correct : P5445552336311247065.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025937] [A025937.P5445552336311247065.a, A025937.P16511030986786114502.a] [A016304, A016304.P17050932384313392448.a]

end A025937

/-! ## A025937.P5257295265950414130

`Δ[A021034(n)-A021029(n)]`
-/

namespace A025937.P5257295265950414130
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021034 n - A021029 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025937.P5257295265950414130

namespace A025937

/-- `Δ[A021034(n)-A021029(n)]` -/
def P5257295265950414130.Spec : Prop :=
  ∀ n, P5257295265950414130.a n = A025937 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5257295265950414130.correct : P5257295265950414130.Spec := by
  sequence_tactic Tactics.common_recurrence [A025937] [A025937.P5257295265950414130.f1, A025937.P5257295265950414130.a, A025937.P16511030986786114502.a] [A021029, A021029.P17291718932762861534.a, A021034, A021034.P13080570341910062862.a] {expansion := "canonical", numerator := [1], denominator := [1, -18, 113, -288, 252], common := [1, -30, 376, -2562, 10351, -25344, 36648, -28512, 9072], part := [1, -30, 376, -2562, 10351, -25344, 36648, -28512, 9072], cofactor := [1, -12, 47, -72, 36], base := 8, partial_sum := 0, terms := [[[1], [1, -12, 47, -72, 36], [1, -18, 113, -288, 252], 0, 0, []], [[1], [1, -12, 47, -72, 36], [1, -18, 113, -288, 252], 1, 0, []], [[1], [1, -13, 53, -83, 42], [1, -17, 102, -252, 216], 0, 0, []], [[1], [1, -13, 53, -83, 42], [1, -17, 102, -252, 216], 1, 0, []]]}

end A025937

/-! ## A025937.P14817577307565314769

`2*A016304(n)-A016276(n)`
-/

namespace A025937.P14817577307565314769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016304 n - A016276 n

end

end A025937.P14817577307565314769

namespace A025937

/-- `2*A016304(n)-A016276(n)` -/
def P14817577307565314769.Spec : Prop :=
  ∀ n, P14817577307565314769.a n = A025937 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14817577307565314769.correct : P14817577307565314769.Spec := by
  sequence_tactic Tactics.common_recurrence [A025937] [A025937.P14817577307565314769.a, A025937.P16511030986786114502.a] [A016276, A016276.P12987353142247608090.a, A016304, A016304.P17050932384313392448.a] {expansion := "canonical", numerator := [1], denominator := [1, -18, 113, -288, 252], common := [1, -18, 113, -288, 252], part := [1, -18, 113, -288, 252], cofactor := [1], base := 4, partial_sum := 0, terms := [[[1], [1, -12, 41, -42], [1, -6], 0, 0, []], [[1], [1, -15, 68, -84], [1, -3], 0, 0, []]]}

end A025937

/-! ## A025937.P2817319765421017604

`2*A025931(n)-A025930(n)`
-/

namespace A025937.P2817319765421017604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025931 n - A025930 n

end

end A025937.P2817319765421017604

namespace A025937

/-- `2*A025931(n)-A025930(n)` -/
def P2817319765421017604.Spec : Prop :=
  ∀ n, P2817319765421017604.a n = A025937 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2817319765421017604.correct : P2817319765421017604.Spec := by
  sequence_tactic Tactics.common_recurrence [A025937] [A025937.P2817319765421017604.a, A025937.P16511030986786114502.a] [A025930, A025930.P13601756097548245917.a, A025931, A025931.P6192433816313007881.a] {expansion := "canonical", numerator := [1], denominator := [1, -18, 113, -288, 252], common := [1, -34, 492, -3950, 19211, -57888, 105480, -106272, 45360], part := [1, -34, 492, -3950, 19211, -57888, 105480, -106272, 45360], cofactor := [1, -16, 91, -216, 180], base := 8, partial_sum := 0, terms := [[[1], [1, -16, 91, -216, 180], [1, -18, 113, -288, 252], 0, 0, []], [[1], [1, -17, 101, -247, 210], [1, -17, 102, -252, 216], 0, 0, []]]}

end A025937

/-! ## A025937.P13290212199646102068

`2*A025965(n)-A028032(n)`
-/

namespace A025937.P13290212199646102068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025965 n - A028032 n

end

end A025937.P13290212199646102068

namespace A025937

/-- `2*A025965(n)-A028032(n)` -/
def P13290212199646102068.Spec : Prop :=
  ∀ n, P13290212199646102068.a n = A025937 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13290212199646102068.correct : P13290212199646102068.Spec := by
  sequence_tactic Tactics.common_recurrence [A025937] [A025937.P13290212199646102068.a, A025937.P16511030986786114502.a] [A025965, A025965.P5113574865928377612.a, A028032, A028032.P3713963102112847.a] {expansion := "canonical", numerator := [1], denominator := [1, -18, 113, -288, 252], common := [1, -37, 583, -5095, 26932, -87928, 172752, -186480, 84672], part := [1, -37, 583, -5095, 26932, -87928, 172752, -186480, 84672], cofactor := [1, -19, 128, -356, 336], base := 8, partial_sum := 0, terms := [[[1], [1, -19, 128, -356, 336], [1, -18, 113, -288, 252], 0, 0, []], [[1], [1, -20, 145, -450, 504], [1, -17, 98, -220, 168], 0, 0, []]]}

end A025937

/-! ## A025937.P10449053365193997655

`2*A025938(n)-A025943(n)`
-/

namespace A025937.P10449053365193997655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025938 n - A025943 n

end

end A025937.P10449053365193997655

namespace A025937

/-- `2*A025938(n)-A025943(n)` -/
def P10449053365193997655.Spec : Prop :=
  ∀ n, P10449053365193997655.a n = A025937 n

/-- Found by the tactic `common_recurrence`. -/
theorem P10449053365193997655.correct : P10449053365193997655.Spec := by
  sequence_tactic Tactics.common_recurrence [A025937] [A025937.P10449053365193997655.a, A025937.P16511030986786114502.a] [A025938, A025938.P1078947030807843564.a, A025943, A025943.P2575977716037337469.a] {expansion := "canonical", numerator := [1], denominator := [1, -18, 113, -288, 252], common := [1, -37, 579, -4991, 25856, -82296, 157104, -164592, 72576], part := [1, -37, 579, -4991, 25856, -82296, 157104, -164592, 72576], cofactor := [1, -19, 124, -324, 288], base := 8, partial_sum := 0, terms := [[[1], [1, -19, 124, -324, 288], [1, -18, 113, -288, 252], 0, 0, []], [[1], [1, -20, 137, -370, 336], [1, -17, 102, -252, 216], 0, 0, []]]}

end A025937

/-!
# A025938: Expansion of 1/((1-2*x)*(1-3*x)*(1-6*x)*(1-8*x)).

The programs for A025938, the canonical program `A025938.P1078947030807843564` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025938 has offset 0).

The definition of A025938 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-19x+124x^2-324x^3+288x^4))` (program `A025938.P1078947030807843564`, by `A025938.P1078947030807843564.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025938.P7080698501870569930

`3^(n+1)-2^(n+1)+14*a(n-1)-48*a(n-2)` with `a(0)=1, a(1)=19`
-/

namespace A025938.P7080698501870569930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 19] fun n a =>
  (3 ^ (n + 1) : ℤ) - (2 ^ (n + 1) : ℤ) + 14 * a (n - 1) - 48 * a (n - 2)

end

end A025938.P7080698501870569930

namespace A025938

/-- `3^(n+1)-2^(n+1)+14*a(n-1)-48*a(n-2)` -/
def P7080698501870569930.Spec : Prop :=
  ∀ n, P7080698501870569930.a n = A025938 n

/-- Found by the tactic `generating_function`. -/
theorem P7080698501870569930.correct : P7080698501870569930.Spec := by
  sequence_tactic Tactics.generating_function [A025938] [A025938.P7080698501870569930.a, A025938.P1078947030807843564.a] [] {numerator := [1], denominator := [1, -19, 124, -324, 288], expansion := "canonical", seeds := 2, shifts := [1, 2], features := ["zpow"]}

end A025938

/-! ## A025938.P1078947030807843564

`ogf(1/(1-19x+124x^2-324x^3+288x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025938

/-- `ogf(1/(1-19x+124x^2-324x^3+288x^4))` -/
def P1078947030807843564.Spec : Prop :=
  ∀ n, P1078947030807843564.a n = A025938 n

theorem P1078947030807843564.correct : P1078947030807843564.Spec := by
  intro n
  simp only [A025938]

end A025938

/-! ## A025938.P5238012112875072856

`A017932(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A025938.P5238012112875072856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A017932 n + 2 * a (n - 1)

end

end A025938.P5238012112875072856

namespace A025938

/-- `A017932(n)+2*a(n-1)` -/
def P5238012112875072856.Spec : Prop :=
  ∀ n, P5238012112875072856.a n = A025938 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5238012112875072856.correct : P5238012112875072856.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025938] [A025938.P5238012112875072856.a, A025938.P1078947030807843564.a] [A017932, A017932.P18289871446614495736.a]

end A025938

/-! ## A025938.P9374253084315520544

`A016277(n)+6*a(n-1)` with `a(0)=1`
-/

namespace A025938.P9374253084315520544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016277 n + 6 * a (n - 1)

end

end A025938.P9374253084315520544

namespace A025938

/-- `A016277(n)+6*a(n-1)` -/
def P9374253084315520544.Spec : Prop :=
  ∀ n, P9374253084315520544.a n = A025938 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9374253084315520544.correct : P9374253084315520544.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025938] [A025938.P9374253084315520544.a, A025938.P1078947030807843564.a] [A016277, A016277.P16052130479154128871.a]

end A025938

/-! ## A025938.P13192839341395099624

`(A025943(n)+A025937(n))/2`
-/

namespace A025938.P13192839341395099624
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A025943 n + A025937 n : ℚ) / 2

end

end A025938.P13192839341395099624

namespace A025938

/-- `(A025943(n)+A025937(n))/2` -/
def P13192839341395099624.Spec : Prop :=
  ∀ n, P13192839341395099624.a n = (A025938 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P13192839341395099624.correct : P13192839341395099624.Spec := by
  sequence_tactic Tactics.common_recurrence [A025938] [A025938.P13192839341395099624.a, A025938.P1078947030807843564.a] [A025937, A025937.P16511030986786114502.a, A025943, A025943.P2575977716037337469.a] {expansion := "canonical", numerator := [1], denominator := [1, -19, 124, -324, 288], common := [1, -37, 579, -4991, 25856, -82296, 157104, -164592, 72576], part := [1, -37, 579, -4991, 25856, -82296, 157104, -164592, 72576], cofactor := [1, -18, 113, -288, 252], base := 8, partial_sum := 0, terms := [[[1], [1, -18, 113, -288, 252], [1, -19, 124, -324, 288], 0, 0, []], [[1], [1, -20, 137, -370, 336], [1, -17, 102, -252, 216], 0, 0, []]]}

end A025938

/-! ## A025938.P16159718889842638930

`2*A025940(n)-A025949(n)`
-/

namespace A025938.P16159718889842638930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025940 n - A025949 n

end

end A025938.P16159718889842638930

namespace A025938

/-- `2*A025940(n)-A025949(n)` -/
def P16159718889842638930.Spec : Prop :=
  ∀ n, P16159718889842638930.a n = A025938 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16159718889842638930.correct : P16159718889842638930.Spec := by
  sequence_tactic Tactics.common_recurrence [A025938] [A025938.P16159718889842638930.a, A025938.P1078947030807843564.a] [A025940, A025940.P3738193732538223966.a, A025949, A025949.P18230896524775221650.a] {expansion := "canonical", numerator := [1], denominator := [1, -19, 124, -324, 288], common := [1, -40, 669, -6098, 33080, -109296, 214992, -230688, 103680], part := [1, -40, 669, -6098, 33080, -109296, 214992, -230688, 103680], cofactor := [1, -21, 146, -396, 360], base := 8, partial_sum := 0, terms := [[[1], [1, -21, 146, -396, 360], [1, -19, 124, -324, 288], 0, 0, []], [[1], [1, -23, 176, -508, 480], [1, -17, 102, -252, 216], 0, 0, []]]}

end A025938

/-! ## A025938.P11587583843273030443

`2*A025949(n)-A028080(n)`
-/

namespace A025938.P11587583843273030443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025949 n - A028080 n

end

end A025938.P11587583843273030443

namespace A025938

/-- `2*A025949(n)-A028080(n)` -/
def P11587583843273030443.Spec : Prop :=
  ∀ n, P11587583843273030443.a n = A025938 n

end A025938

/-! ## A025938.P5041013785733345446

`A025948(n)+A025952(n)-A028080(n)`
-/

namespace A025938.P5041013785733345446
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025948 n + (A025952 n - A028080 n)

end

end A025938.P5041013785733345446

namespace A025938

/-- `A025948(n)+A025952(n)-A028080(n)` -/
def P5041013785733345446.Spec : Prop :=
  ∀ n, P5041013785733345446.a n = A025938 n

end A025938

/-!
# A025939: Expansion of 1/((1-2*x)*(1-3*x)*(1-6*x)*(1-9*x)).

The programs for A025939, the canonical program `A025939.P14170853985063328595` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025939 has offset 0).

The definition of A025939 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-20x+135x^2-360x^3+324x^4))` (program `A025939.P14170853985063328595`, by `A025939.P14170853985063328595.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025939.P14170853985063328595

`ogf(1/(1-20x+135x^2-360x^3+324x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025939

/-- `ogf(1/(1-20x+135x^2-360x^3+324x^4))` -/
def P14170853985063328595.Spec : Prop :=
  ∀ n, P14170853985063328595.a n = A025939 n

theorem P14170853985063328595.correct : P14170853985063328595.Spec := by
  intro n
  simp only [A025939]

end A025939

/-! ## A025939.P1742151839048862043

`3^(n+1)-2^(n+1)+15*a(n-1)-54*a(n-2)` with `a(0)=1, a(1)=20`
-/

namespace A025939.P1742151839048862043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 20] fun n a =>
  (3 ^ (n + 1) : ℤ) - (2 ^ (n + 1) : ℤ) + 15 * a (n - 1) - 54 * a (n - 2)

end

end A025939.P1742151839048862043

namespace A025939

/-- `3^(n+1)-2^(n+1)+15*a(n-1)-54*a(n-2)` -/
def P1742151839048862043.Spec : Prop :=
  ∀ n, P1742151839048862043.a n = A025939 n

/-- Found by the tactic `generating_function`. -/
theorem P1742151839048862043.correct : P1742151839048862043.Spec := by
  sequence_tactic Tactics.generating_function [A025939] [A025939.P1742151839048862043.a, A025939.P14170853985063328595.a] [] {numerator := [1], denominator := [1, -20, 135, -360, 324], expansion := "canonical", seeds := 2, shifts := [1, 2], features := ["zpow"]}

end A025939

/-! ## A025939.P4834542274269157834

`A017933(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A025939.P4834542274269157834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A017933 n + 2 * a (n - 1)

end

end A025939.P4834542274269157834

namespace A025939

/-- `A017933(n)+2*a(n-1)` -/
def P4834542274269157834.Spec : Prop :=
  ∀ n, P4834542274269157834.a n = A025939 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4834542274269157834.correct : P4834542274269157834.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025939] [A025939.P4834542274269157834.a, A025939.P14170853985063328595.a] [A017933, A017933.P12837446611480350974.a]

end A025939

/-! ## A025939.P17239589147808035702

`A084874(n+1)+A016133(n)`
-/

namespace A025939.P17239589147808035702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084874 (n + 1) + A016133 n

end

end A025939.P17239589147808035702

namespace A025939

/-- `A084874(n+1)+A016133(n)` -/
def P17239589147808035702.Spec : Prop :=
  ∀ n, P17239589147808035702.a n = A025939 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17239589147808035702.correct : P17239589147808035702.Spec := by
  sequence_tactic Tactics.common_recurrence [A025939] [A025939.P17239589147808035702.a, A025939.P14170853985063328595.a] [A016133, A016133.P5590822613162043042.a, A084874, A084874.P11482987943151064075.a] {expansion := "canonical", numerator := [1], denominator := [1, -20, 135, -360, 324], common := [1, -20, 135, -360, 324], part := [1, -20, 135, -360, 324], cofactor := [1], base := 4, partial_sum := 0, terms := [[[1], [1, -11, 18], [1, -9, 18], 0, 0, []], [[0, 0, 9], [1, -18, 99, -162], [1, -2], 1, 0, []]]}

end A025939

/-! ## A025939.P17179258135515707663

`2*a(n-1)+A000244(n)*A000392(n+3)` with `a(0)=1`
-/

namespace A025939.P17179258135515707663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * a (n - 1) + A000244 n * A000392 (n + 3)

end

end A025939.P17179258135515707663

namespace A025939

/-- `2*a(n-1)+A000244(n)*A000392(n+3)` -/
def P17179258135515707663.Spec : Prop :=
  ∀ n, P17179258135515707663.a n = A025939 n

end A025939

/-! ## A025939.P1173410489164910280

`2*A025952(n)-A028083(n)`
-/

namespace A025939.P1173410489164910280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025952 n - A028083 n

end

end A025939.P1173410489164910280

namespace A025939

/-- `2*A025952(n)-A028083(n)` -/
def P1173410489164910280.Spec : Prop :=
  ∀ n, P1173410489164910280.a n = A025939 n

end A025939

/-! ## A025939.P14281720273845104361

`2*A025942(n)-A025954(n)`
-/

namespace A025939.P14281720273845104361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025942 n - A025954 n

end

end A025939.P14281720273845104361

namespace A025939

/-- `2*A025942(n)-A025954(n)` -/
def P14281720273845104361.Spec : Prop :=
  ∀ n, P14281720273845104361.a n = A025939 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14281720273845104361.correct : P14281720273845104361.Spec := by
  sequence_tactic Tactics.common_recurrence [A025939] [A025939.P14281720273845104361.a, A025939.P14170853985063328595.a] [A025942, A025942.P2671199277006489010.a, A025954, A025954.P2512566013097796662.a] {expansion := "canonical", numerator := [1], denominator := [1, -20, 135, -360, 324], common := [1, -43, 763, -7293, 41076, -139752, 281232, -307152, 139968], part := [1, -43, 763, -7293, 41076, -139752, 281232, -307152, 139968], cofactor := [1, -23, 168, -468, 432], base := 8, partial_sum := 0, terms := [[[1], [1, -23, 168, -468, 432], [1, -20, 135, -360, 324], 0, 0, []], [[1], [1, -26, 219, -666, 648], [1, -17, 102, -252, 216], 0, 0, []]]}

end A025939

/-!
# A025940: Expansion of 1/((1-2x)(1-3x)(1-6x)(1-10x)).

The programs for A025940, the canonical program `A025940.P3738193732538223966` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025940 has offset 0).

The definition of A025940 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-21x+146x^2-396x^3+360x^4))` (program `A025940.P3738193732538223966`, by `A025940.P3738193732538223966.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025940.P3738193732538223966

`ogf(1/(1-21x+146x^2-396x^3+360x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025940

/-- `ogf(1/(1-21x+146x^2-396x^3+360x^4))` -/
def P3738193732538223966.Spec : Prop :=
  ∀ n, P3738193732538223966.a n = A025940 n

theorem P3738193732538223966.correct : P3738193732538223966.Spec := by
  intro n
  simp only [A025940]

end A025940

/-! ## A025940.P11243219932794800172

`A001240(n+1)+10*a(n-1)` with `a(0)=1`
-/

namespace A025940.P11243219932794800172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A001240 (n + 1) + 10 * a (n - 1)

end

end A025940.P11243219932794800172

namespace A025940

/-- `A001240(n+1)+10*a(n-1)` -/
def P11243219932794800172.Spec : Prop :=
  ∀ n, P11243219932794800172.a n = A025940 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11243219932794800172.correct : P11243219932794800172.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025940] [A025940.P11243219932794800172.a, A025940.P3738193732538223966.a] [A001240, A001240.P11469628122582966680.a]

end A025940

/-! ## A025940.P8399843138403606928

`a(n-1)+A017952(n)+a(n-1)` with `a(0)=1`
-/

namespace A025940.P8399843138403606928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A017952 n + a (n - 1))

end

end A025940.P8399843138403606928

namespace A025940

/-- `a(n-1)+A017952(n)+a(n-1)` -/
def P8399843138403606928.Spec : Prop :=
  ∀ n, P8399843138403606928.a n = A025940 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8399843138403606928.correct : P8399843138403606928.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025940] [A025940.P8399843138403606928.a, A025940.P3738193732538223966.a] [A017952, A017952.P11060375886441398411.a]

end A025940

/-! ## A025940.P6201359713315508308

`2*A021514(n)-A021202(n)`
-/

namespace A025940.P6201359713315508308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021514 n - A021202 n

end

end A025940.P6201359713315508308

namespace A025940

/-- `2*A021514(n)-A021202(n)` -/
def P6201359713315508308.Spec : Prop :=
  ∀ n, P6201359713315508308.a n = A025940 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6201359713315508308.correct : P6201359713315508308.Spec := by
  sequence_tactic Tactics.common_recurrence [A025940] [A025940.P6201359713315508308.a, A025940.P3738193732538223966.a] [A021202, A021202.P12794142064880947507.a, A021514, A021514.P17346643647973288659.a] {expansion := "canonical", numerator := [1], denominator := [1, -21, 146, -396, 360], common := [1, -40, 655, -5692, 28516, -83872, 141072, -123840, 43200], part := [1, -40, 655, -5692, 28516, -83872, 141072, -123840, 43200], cofactor := [1, -19, 110, -212, 120], base := 8, partial_sum := 0, terms := [[[1], [1, -19, 110, -212, 120], [1, -21, 146, -396, 360], 0, 0, []], [[1], [1, -20, 127, -288, 180], [1, -20, 128, -304, 240], 0, 0, []]]}

end A025940

/-! ## A025940.P16510866718790811328

`(A025949(n)+A025938(n))/2`
-/

namespace A025940.P16510866718790811328
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A025949 n + A025938 n : ℚ) / 2

end

end A025940.P16510866718790811328

namespace A025940

/-- `(A025949(n)+A025938(n))/2` -/
def P16510866718790811328.Spec : Prop :=
  ∀ n, P16510866718790811328.a n = (A025940 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P16510866718790811328.correct : P16510866718790811328.Spec := by
  sequence_tactic Tactics.common_recurrence [A025940] [A025940.P16510866718790811328.a, A025940.P3738193732538223966.a] [A025938, A025938.P1078947030807843564.a, A025949, A025949.P18230896524775221650.a] {expansion := "canonical", numerator := [1], denominator := [1, -21, 146, -396, 360], common := [1, -40, 669, -6098, 33080, -109296, 214992, -230688, 103680], part := [1, -40, 669, -6098, 33080, -109296, 214992, -230688, 103680], cofactor := [1, -19, 124, -324, 288], base := 8, partial_sum := 0, terms := [[[1], [1, -19, 124, -324, 288], [1, -21, 146, -396, 360], 0, 0, []], [[1], [1, -23, 176, -508, 480], [1, -17, 102, -252, 216], 0, 0, []]]}

end A025940

/-! ## A025940.P461930235164431322

`3*a(n-1)+A000079(n)*A016209(n)` with `a(0)=1`
-/

namespace A025940.P461930235164431322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  3 * a (n - 1) + A000079 n * A016209 n

end

end A025940.P461930235164431322

namespace A025940

/-- `3*a(n-1)+A000079(n)*A016209(n)` -/
def P461930235164431322.Spec : Prop :=
  ∀ n, P461930235164431322.a n = A025940 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P461930235164431322.correct : P461930235164431322.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025940] [A025940.P461930235164431322.a, A025940.P3738193732538223966.a] [A000079, A000079.P10855139691139572931.a, A016209, A016209.P3978607685772921139.a]

end A025940

/-! ## A025940.P5997293011575249548

`(A025949(n)+(A025943(n)+A025937(n))/2)/2`
-/

namespace A025940.P5997293011575249548
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A025949 n : ℚ) + (A025943 n + A025937 n : ℚ) / 2) / 2

end

end A025940.P5997293011575249548

namespace A025940

/-- `(A025949(n)+(A025943(n)+A025937(n))/2)/2` -/
def P5997293011575249548.Spec : Prop :=
  ∀ n, P5997293011575249548.a n = (A025940 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P5997293011575249548.correct : P5997293011575249548.Spec := by
  sequence_tactic Tactics.common_recurrence [A025940] [A025940.P5997293011575249548.a, A025940.P3738193732538223966.a] [A025937, A025937.P16511030986786114502.a, A025943, A025943.P2575977716037337469.a, A025949, A025949.P18230896524775221650.a] {expansion := "canonical", numerator := [1], denominator := [1, -21, 146, -396, 360], common := [1, -59, 1554, -24138, 246021, -1731927, 8629544, -30653668, 77044656, -133671312, 152064000, -101932992, 30481920], part := [1, -59, 1554, -24138, 246021, -1731927, 8629544, -30653668, 77044656, -133671312, 152064000, -101932992, 30481920], cofactor := [1, -38, 610, -5384, 28489, -92354, 179052, -190008, 84672], base := 12, partial_sum := 0, terms := [[[1], [1, -18, 113, -288, 252], [1, -41, 703, -6563, 36388, -122528, 244896, -266256, 120960], 0, 0, []], [[1], [1, -20, 137, -370, 336], [1, -39, 637, -5685, 30286, -98568, 191520, -203472, 90720], 0, 0, []], [[1], [1, -23, 176, -508, 480], [1, -36, 550, -4644, 23641, -74160, 139896, -145152, 63504], 0, 0, []]]}

end A025940

/-! ## A025940.P6715675887176671012

`Δ[A021514(n)-A021202(n)]`
-/

namespace A025940.P6715675887176671012
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021514 n - A021202 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025940.P6715675887176671012

namespace A025940

/-- `Δ[A021514(n)-A021202(n)]` -/
def P6715675887176671012.Spec : Prop :=
  ∀ n, P6715675887176671012.a n = A025940 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6715675887176671012.correct : P6715675887176671012.Spec := by
  sequence_tactic Tactics.common_recurrence [A025940] [A025940.P6715675887176671012.f1, A025940.P6715675887176671012.a, A025940.P3738193732538223966.a] [A021202, A021202.P12794142064880947507.a, A021514, A021514.P17346643647973288659.a] {expansion := "canonical", numerator := [1], denominator := [1, -21, 146, -396, 360], common := [1, -40, 655, -5692, 28516, -83872, 141072, -123840, 43200], part := [1, -40, 655, -5692, 28516, -83872, 141072, -123840, 43200], cofactor := [1, -19, 110, -212, 120], base := 8, partial_sum := 0, terms := [[[1], [1, -19, 110, -212, 120], [1, -21, 146, -396, 360], 0, 0, []], [[1], [1, -19, 110, -212, 120], [1, -21, 146, -396, 360], 1, 0, []], [[1], [1, -20, 127, -288, 180], [1, -20, 128, -304, 240], 0, 0, []], [[1], [1, -20, 127, -288, 180], [1, -20, 128, -304, 240], 1, 0, []]]}

end A025940

/-!
# A025941: Expansion of 1/((1-2*x)*(1-3*x)*(1-6*x)*(1-11*x)).

The programs for A025941, the canonical program `A025941.P7086496740029948699` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025941 has offset 0).

The definition of A025941 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-22x+157x^2-432x^3+396x^4))` (program `A025941.P7086496740029948699`, by `A025941.P7086496740029948699.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025941.P13230524929069646317

`3^(n+1)-2^(n+1)+17*a(n-1)-66*a(n-2)` with `a(0)=1, a(1)=22`
-/

namespace A025941.P13230524929069646317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 22] fun n a =>
  (3 ^ (n + 1) : ℤ) - (2 ^ (n + 1) : ℤ) + 17 * a (n - 1) - 66 * a (n - 2)

end

end A025941.P13230524929069646317

namespace A025941

/-- `3^(n+1)-2^(n+1)+17*a(n-1)-66*a(n-2)` -/
def P13230524929069646317.Spec : Prop :=
  ∀ n, P13230524929069646317.a n = A025941 n

/-- Found by the tactic `generating_function`. -/
theorem P13230524929069646317.correct : P13230524929069646317.Spec := by
  sequence_tactic Tactics.generating_function [A025941] [A025941.P13230524929069646317.a, A025941.P7086496740029948699.a] [] {numerator := [1], denominator := [1, -22, 157, -432, 396], expansion := "canonical", seeds := 2, shifts := [1, 2], features := ["zpow"]}

end A025941

/-! ## A025941.P7086496740029948699

`ogf(1/(1-22x+157x^2-432x^3+396x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025941

/-- `ogf(1/(1-22x+157x^2-432x^3+396x^4))` -/
def P7086496740029948699.Spec : Prop :=
  ∀ n, P7086496740029948699.a n = A025941 n

theorem P7086496740029948699.correct : P7086496740029948699.Spec := by
  intro n
  simp only [A025941]

end A025941

/-! ## A025941.P9152115166388958912

`a(n-1)+A017953(n)+a(n-1)` with `a(0)=1`
-/

namespace A025941.P9152115166388958912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A017953 n + a (n - 1))

end

end A025941.P9152115166388958912

namespace A025941

/-- `a(n-1)+A017953(n)+a(n-1)` -/
def P9152115166388958912.Spec : Prop :=
  ∀ n, P9152115166388958912.a n = A025941 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9152115166388958912.correct : P9152115166388958912.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025941] [A025941.P9152115166388958912.a, A025941.P7086496740029948699.a] [A017953, A017953.P5120431649738422472.a]

end A025941

/-! ## A025941.P2661567457933368254

`2*A021054(n)-A021029(n)`
-/

namespace A025941.P2661567457933368254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021054 n - A021029 n

end

end A025941.P2661567457933368254

namespace A025941

/-- `2*A021054(n)-A021029(n)` -/
def P2661567457933368254.Spec : Prop :=
  ∀ n, P2661567457933368254.a n = A025941 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2661567457933368254.correct : P2661567457933368254.Spec := by
  sequence_tactic Tactics.common_recurrence [A025941] [A025941.P2661567457933368254.a, A025941.P7086496740029948699.a] [A021029, A021029.P17291718932762861534.a, A021054, A021054.P14000400931807523759.a] {expansion := "canonical", numerator := [1], denominator := [1, -22, 157, -432, 396], common := [1, -34, 468, -3422, 14579, -37152, 55368, -44064, 14256], part := [1, -34, 468, -3422, 14579, -37152, 55368, -44064, 14256], cofactor := [1, -12, 47, -72, 36], base := 8, partial_sum := 0, terms := [[[1], [1, -12, 47, -72, 36], [1, -22, 157, -432, 396], 0, 0, []], [[1], [1, -17, 77, -127, 66], [1, -17, 102, -252, 216], 0, 0, []]]}

end A025941

/-! ## A025941.P7077130006285566184

`2*A021524(n)-A021204(n)`
-/

namespace A025941.P7077130006285566184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021524 n - A021204 n

end

end A025941.P7077130006285566184

namespace A025941

/-- `2*A021524(n)-A021204(n)` -/
def P7077130006285566184.Spec : Prop :=
  ∀ n, P7077130006285566184.a n = A025941 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7077130006285566184.correct : P7077130006285566184.Spec := by
  sequence_tactic Tactics.common_recurrence [A025941] [A025941.P7077130006285566184.a, A025941.P7086496740029948699.a] [A021204, A021204.P9941965411782220331.a, A021524, A021524.P3776971432909060263.a] {expansion := "canonical", numerator := [1], denominator := [1, -22, 157, -432, 396], common := [1, -42, 716, -6422, 32955, -98656, 168072, -148896, 52272], part := [1, -42, 716, -6422, 32955, -98656, 168072, -148896, 52272], cofactor := [1, -20, 119, -232, 132], base := 8, partial_sum := 0, terms := [[[1], [1, -20, 119, -232, 132], [1, -22, 157, -432, 396], 0, 0, []], [[1], [1, -21, 137, -315, 198], [1, -21, 138, -332, 264], 0, 0, []]]}

end A025941

/-! ## A025941.P640634695328355508

`(A028036(n)+A025928(n))/2`
-/

namespace A025941.P640634695328355508
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028036 n + A025928 n : ℚ) / 2

end

end A025941.P640634695328355508

namespace A025941

/-- `(A028036(n)+A025928(n))/2` -/
def P640634695328355508.Spec : Prop :=
  ∀ n, P640634695328355508.a n = (A025941 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P640634695328355508.correct : P640634695328355508.Spec := by
  sequence_tactic Tactics.common_recurrence [A025941] [A025941.P640634695328355508.a, A025941.P7086496740029948699.a] [A025928, A025928.P12448923680843202092.a, A028036, A028036.P949425641134687206.a] {expansion := "canonical", numerator := [1], denominator := [1, -22, 157, -432, 396], common := [1, -42, 722, -6632, 35745, -116398, 224868, -236808, 104544], part := [1, -42, 722, -6632, 35745, -116398, 224868, -236808, 104544], cofactor := [1, -20, 125, -310, 264], base := 8, partial_sum := 0, terms := [[[1], [1, -20, 125, -310, 264], [1, -22, 157, -432, 396], 0, 0, []], [[1], [1, -24, 197, -666, 792], [1, -18, 93, -188, 132], 0, 0, []]]}

end A025941

/-! ## A025941.P7230588271055395118

`2*A025969(n)-A028036(n)`
-/

namespace A025941.P7230588271055395118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025969 n - A028036 n

end

end A025941.P7230588271055395118

namespace A025941

/-- `2*A025969(n)-A028036(n)` -/
def P7230588271055395118.Spec : Prop :=
  ∀ n, P7230588271055395118.a n = A025941 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7230588271055395118.correct : P7230588271055395118.Spec := by
  sequence_tactic Tactics.common_recurrence [A025941] [A025941.P7230588271055395118.a, A025941.P7086496740029948699.a] [A025969, A025969.P9085330704218293080.a, A028036, A028036.P949425641134687206.a] {expansion := "canonical", numerator := [1], denominator := [1, -22, 157, -432, 396], common := [1, -45, 839, -8447, 50196, -180280, 382416, -438768, 209088], part := [1, -45, 839, -8447, 50196, -180280, 382416, -438768, 209088], cofactor := [1, -23, 176, -532, 528], base := 8, partial_sum := 0, terms := [[[1], [1, -23, 176, -532, 528], [1, -22, 157, -432, 396], 0, 0, []], [[1], [1, -24, 197, -666, 792], [1, -21, 138, -332, 264], 0, 0, []]]}

end A025941

/-! ## A025941.P13960063831451528320

`2*A025953(n)-A028000(n)`
-/

namespace A025941.P13960063831451528320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025953 n - A028000 n

end

end A025941.P13960063831451528320

namespace A025941

/-- `2*A025953(n)-A028000(n)` -/
def P13960063831451528320.Spec : Prop :=
  ∀ n, P13960063831451528320.a n = A025941 n

end A025941

/-! ## A025941.P15932188126722138995

`A025952(n)+A025955(n)-A028000(n)`
-/

namespace A025941.P15932188126722138995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025952 n + (A025955 n - A028000 n)

end

end A025941.P15932188126722138995

namespace A025941

/-- `A025952(n)+A025955(n)-A028000(n)` -/
def P15932188126722138995.Spec : Prop :=
  ∀ n, P15932188126722138995.a n = A025941 n

end A025941

/-!
# A025942: Expansion of 1/((1-2*x)*(1-3*x)*(1-6*x)*(1-12*x)).

The programs for A025942, the canonical program `A025942.P2671199277006489010` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025942 has offset 0).

The definition of A025942 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-23x+168x^2-468x^3+432x^4))` (program `A025942.P2671199277006489010`, by `A025942.P2671199277006489010.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025942.P9607198866429691530

`3^(n+1)-2^(n+1)+18*a(n-1)-72*a(n-2)` with `a(0)=1, a(1)=23`
-/

namespace A025942.P9607198866429691530
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 23] fun n a =>
  (3 ^ (n + 1) : ℤ) - (2 ^ (n + 1) : ℤ) + 18 * a (n - 1) - 72 * a (n - 2)

end

end A025942.P9607198866429691530

namespace A025942

/-- `3^(n+1)-2^(n+1)+18*a(n-1)-72*a(n-2)` -/
def P9607198866429691530.Spec : Prop :=
  ∀ n, P9607198866429691530.a n = A025942 n

/-- Found by the tactic `generating_function`. -/
theorem P9607198866429691530.correct : P9607198866429691530.Spec := by
  sequence_tactic Tactics.generating_function [A025942] [A025942.P9607198866429691530.a, A025942.P2671199277006489010.a] [] {numerator := [1], denominator := [1, -23, 168, -468, 432], expansion := "canonical", seeds := 2, shifts := [1, 2], features := ["zpow"]}

end A025942

/-! ## A025942.P2671199277006489010

`ogf(1/(1-23x+168x^2-468x^3+432x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025942

/-- `ogf(1/(1-23x+168x^2-468x^3+432x^4))` -/
def P2671199277006489010.Spec : Prop :=
  ∀ n, P2671199277006489010.a n = A025942 n

theorem P2671199277006489010.correct : P2671199277006489010.Spec := by
  intro n
  simp only [A025942]

end A025942

/-! ## A025942.P15614818737820504284

`16*12^n/5-3*6^n-2^n/5+3^n`
-/

namespace A025942.P15614818737820504284
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (16 * 12 ^ n : ℚ) / 5 - (3 * 6 ^ n : ℚ) - (2 ^ n : ℚ) / 5 + (3 ^ n : ℚ)

end

end A025942.P15614818737820504284

namespace A025942

/-- `16*12^n/5-3*6^n-2^n/5+3^n` -/
def P15614818737820504284.Spec : Prop :=
  ∀ n, P15614818737820504284.a n = (A025942 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P15614818737820504284.correct : P15614818737820504284.Spec := by
  sequence_tactic Tactics.generating_function [A025942] [A025942.P15614818737820504284.a, A025942.P2671199277006489010.a] [] {numerator := [1], denominator := [1, -23, 168, -468, 432], expansion := "canonical", features := []}

end A025942

/-! ## A025942.P12073460361657154717

`(A025954(n)+A025939(n))/2`
-/

namespace A025942.P12073460361657154717
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A025954 n + A025939 n : ℚ) / 2

end

end A025942.P12073460361657154717

namespace A025942

/-- `(A025954(n)+A025939(n))/2` -/
def P12073460361657154717.Spec : Prop :=
  ∀ n, P12073460361657154717.a n = (A025942 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P12073460361657154717.correct : P12073460361657154717.Spec := by
  sequence_tactic Tactics.common_recurrence [A025942] [A025942.P12073460361657154717.a, A025942.P2671199277006489010.a] [A025939, A025939.P14170853985063328595.a, A025954, A025954.P2512566013097796662.a] {expansion := "canonical", numerator := [1], denominator := [1, -23, 168, -468, 432], common := [1, -43, 763, -7293, 41076, -139752, 281232, -307152, 139968], part := [1, -43, 763, -7293, 41076, -139752, 281232, -307152, 139968], cofactor := [1, -20, 135, -360, 324], base := 8, partial_sum := 0, terms := [[[1], [1, -20, 135, -360, 324], [1, -23, 168, -468, 432], 0, 0, []], [[1], [1, -26, 219, -666, 648], [1, -17, 102, -252, 216], 0, 0, []]]}

end A025942

/-!
# A025943: Expansion of 1/((1-2*x)*(1-3*x)*(1-7*x)*(1-8*x)).

The programs for A025943, the canonical program `A025943.P2575977716037337469` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025943 has offset 0).

The definition of A025943 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-20x+137x^2-370x^3+336x^4))` (program `A025943.P2575977716037337469`, by `A025943.P2575977716037337469.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025943.P15123329424000216871

`3^(n+1)-2^(n+1)+15*a(n-1)-56*a(n-2)` with `a(0)=1, a(1)=20`
-/

namespace A025943.P15123329424000216871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 20] fun n a =>
  (3 ^ (n + 1) : ℤ) - (2 ^ (n + 1) : ℤ) + 15 * a (n - 1) - 56 * a (n - 2)

end

end A025943.P15123329424000216871

namespace A025943

/-- `3^(n+1)-2^(n+1)+15*a(n-1)-56*a(n-2)` -/
def P15123329424000216871.Spec : Prop :=
  ∀ n, P15123329424000216871.a n = A025943 n

/-- Found by the tactic `generating_function`. -/
theorem P15123329424000216871.correct : P15123329424000216871.Spec := by
  sequence_tactic Tactics.generating_function [A025943] [A025943.P15123329424000216871.a, A025943.P2575977716037337469.a] [] {numerator := [1], denominator := [1, -20, 137, -370, 336], expansion := "canonical", seeds := 2, shifts := [1, 2], features := ["zpow"]}

end A025943

/-! ## A025943.P2575977716037337469

`ogf(1/(1-20x+137x^2-370x^3+336x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025943

/-- `ogf(1/(1-20x+137x^2-370x^3+336x^4))` -/
def P2575977716037337469.Spec : Prop :=
  ∀ n, P2575977716037337469.a n = A025943 n

theorem P2575977716037337469.correct : P2575977716037337469.Spec := by
  intro n
  simp only [A025943]

end A025943

/-! ## A025943.P167166993137938529

`A017997(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A025943.P167166993137938529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A017997 n + 2 * a (n - 1)

end

end A025943.P167166993137938529

namespace A025943

/-- `A017997(n)+2*a(n-1)` -/
def P167166993137938529.Spec : Prop :=
  ∀ n, P167166993137938529.a n = A025943 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P167166993137938529.correct : P167166993137938529.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025943] [A025943.P167166993137938529.a, A025943.P2575977716037337469.a] [A017997, A017997.P16156139347493132526.a]

end A025943

/-! ## A025943.P7015555830727350412

`A016311(n)+3*a(n-1)` with `a(0)=1`
-/

namespace A025943.P7015555830727350412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016311 n + 3 * a (n - 1)

end

end A025943.P7015555830727350412

namespace A025943

/-- `A016311(n)+3*a(n-1)` -/
def P7015555830727350412.Spec : Prop :=
  ∀ n, P7015555830727350412.a n = A025943 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7015555830727350412.correct : P7015555830727350412.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025943] [A025943.P7015555830727350412.a, A025943.P2575977716037337469.a] [A016311, A016311.P7022180125595213816.a]

end A025943

/-! ## A025943.P4254899584327694356

`Δ[A021044(n)-A021034(n)]`
-/

namespace A025943.P4254899584327694356
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021044 n - A021034 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025943.P4254899584327694356

namespace A025943

/-- `Δ[A021044(n)-A021034(n)]` -/
def P4254899584327694356.Spec : Prop :=
  ∀ n, P4254899584327694356.a n = A025943 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4254899584327694356.correct : P4254899584327694356.Spec := by
  sequence_tactic Tactics.common_recurrence [A025943] [A025943.P4254899584327694356.f1, A025943.P4254899584327694356.a, A025943.P2575977716037337469.a] [A021034, A021034.P13080570341910062862.a, A021044, A021044.P7725288055420087983.a] {expansion := "canonical", numerator := [1], denominator := [1, -20, 137, -370, 336], common := [1, -33, 450, -3294, 14109, -36189, 54272, -43428, 14112], part := [1, -33, 450, -3294, 14109, -36189, 54272, -43428, 14112], cofactor := [1, -13, 53, -83, 42], base := 8, partial_sum := 0, terms := [[[1], [1, -13, 53, -83, 42], [1, -20, 137, -370, 336], 0, 0, []], [[1], [1, -13, 53, -83, 42], [1, -20, 137, -370, 336], 1, 0, []], [[1], [1, -14, 59, -94, 48], [1, -19, 125, -329, 294], 0, 0, []], [[1], [1, -14, 59, -94, 48], [1, -19, 125, -329, 294], 1, 0, []]]}

end A025943

/-! ## A025943.P7419261037157051159

`Δ[∑[A016277(n)]-A021034(n)]`
-/

namespace A025943.P7419261037157051159
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016277 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - A021034 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025943.P7419261037157051159

namespace A025943

/-- `Δ[∑[A016277(n)]-A021034(n)]` -/
def P7419261037157051159.Spec : Prop :=
  ∀ n, P7419261037157051159.a n = A025943 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7419261037157051159.correct : P7419261037157051159.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025943] [A025943.P7419261037157051159.f2, A025943.P7419261037157051159.f1, A025943.P7419261037157051159.a, A025943.P2575977716037337469.a] [A016277, A016277.P16052130479154128871.a, A021034, A021034.P13080570341910062862.a]

end A025943

/-! ## A025943.P9357717536857792687

`A016277(n+1)-Δ[A021034(n)]`
-/

namespace A025943.P9357717536857792687
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021034 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016277 (n + 1) - (f1 (n + 1) - f1 n)

end

end A025943.P9357717536857792687

namespace A025943

/-- `A016277(n+1)-Δ[A021034(n)]` -/
def P9357717536857792687.Spec : Prop :=
  ∀ n, P9357717536857792687.a n = A025943 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9357717536857792687.correct : P9357717536857792687.Spec := by
  sequence_tactic Tactics.common_recurrence [A025943] [A025943.P9357717536857792687.f1, A025943.P9357717536857792687.a, A025943.P2575977716037337469.a] [A016277, A016277.P16052130479154128871.a, A021034, A021034.P13080570341910062862.a] {expansion := "canonical", numerator := [1], denominator := [1, -20, 137, -370, 336], common := [1, -33, 450, -3294, 14109, -36189, 54272, -43428, 14112], part := [1, -33, 450, -3294, 14109, -36189, 54272, -43428, 14112], cofactor := [1, -13, 53, -83, 42], base := 8, partial_sum := 0, terms := [[[1], [1, -13, 46, -48], [1, -20, 144, -454, 623, -294], 1, 0, []], [[1], [1, -13, 53, -83, 42], [1, -20, 137, -370, 336], 0, 0, []], [[1], [1, -13, 53, -83, 42], [1, -20, 137, -370, 336], 1, 0, []]]}

end A025943

/-! ## A025943.P17497248461703407294

`A016277(n+1)-A016276(n+1)`
-/

namespace A025943.P17497248461703407294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016277 (n + 1) - A016276 (n + 1)

end

end A025943.P17497248461703407294

namespace A025943

/-- `A016277(n+1)-A016276(n+1)` -/
def P17497248461703407294.Spec : Prop :=
  ∀ n, P17497248461703407294.a n = A025943 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17497248461703407294.correct : P17497248461703407294.Spec := by
  sequence_tactic Tactics.common_recurrence [A025943] [A025943.P17497248461703407294.a, A025943.P2575977716037337469.a] [A016276, A016276.P12987353142247608090.a, A016277, A016277.P16052130479154128871.a] {expansion := "canonical", numerator := [1], denominator := [1, -20, 137, -370, 336], common := [1, -20, 137, -370, 336], part := [1, -20, 137, -370, 336], cofactor := [1], base := 4, partial_sum := 0, terms := [[[1], [1, -12, 41, -42], [1, -8], 1, 0, []], [[1], [1, -13, 46, -48], [1, -7], 1, 0, []]]}

end A025943

/-! ## A025943.P2919351922859098407

`2*A025944(n)-A025948(n)`
-/

namespace A025943.P2919351922859098407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025944 n - A025948 n

end

end A025943.P2919351922859098407

namespace A025943

/-- `2*A025944(n)-A025948(n)` -/
def P2919351922859098407.Spec : Prop :=
  ∀ n, P2919351922859098407.a n = A025943 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2919351922859098407.correct : P2919351922859098407.Spec := by
  sequence_tactic Tactics.common_recurrence [A025943] [A025943.P2919351922859098407.a, A025943.P2575977716037337469.a] [A025944, A025944.P1272182225050074504.a, A025948, A025948.P8675465775709391496.a] {expansion := "canonical", numerator := [1], denominator := [1, -20, 137, -370, 336], common := [1, -41, 706, -6638, 37117, -126053, 253920, -277956, 127008], part := [1, -41, 706, -6638, 37117, -126053, 253920, -277956, 127008], cofactor := [1, -21, 149, -411, 378], base := 8, partial_sum := 0, terms := [[[1], [1, -21, 149, -411, 378], [1, -20, 137, -370, 336], 0, 0, []], [[1], [1, -22, 163, -462, 432], [1, -19, 125, -329, 294], 0, 0, []]]}

end A025943

/-!
# A025944: Expansion of 1/((1-2*x)*(1-3*x)*(1-7*x)*(1-9*x)).

The programs for A025944, the canonical program `A025944.P1272182225050074504` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025944 has offset 0).

The definition of A025944 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-21x+149x^2-411x^3+378x^4))` (program `A025944.P1272182225050074504`, by `A025944.P1272182225050074504.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025944.P1272182225050074504

`ogf(1/(1-21x+149x^2-411x^3+378x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025944

/-- `ogf(1/(1-21x+149x^2-411x^3+378x^4))` -/
def P1272182225050074504.Spec : Prop :=
  ∀ n, P1272182225050074504.a n = A025944 n

theorem P1272182225050074504.correct : P1272182225050074504.Spec := by
  intro n
  simp only [A025944]

end A025944

/-! ## A025944.P166838020895912603

`3^(n+1)-2^(n+1)+16*a(n-1)-63*a(n-2)` with `a(0)=1, a(1)=21`
-/

namespace A025944.P166838020895912603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 21] fun n a =>
  (3 ^ (n + 1) : ℤ) - (2 ^ (n + 1) : ℤ) + 16 * a (n - 1) - 63 * a (n - 2)

end

end A025944.P166838020895912603

namespace A025944

/-- `3^(n+1)-2^(n+1)+16*a(n-1)-63*a(n-2)` -/
def P166838020895912603.Spec : Prop :=
  ∀ n, P166838020895912603.a n = A025944 n

/-- Found by the tactic `generating_function`. -/
theorem P166838020895912603.correct : P166838020895912603.Spec := by
  sequence_tactic Tactics.generating_function [A025944] [A025944.P166838020895912603.a, A025944.P1272182225050074504.a] [] {numerator := [1], denominator := [1, -21, 149, -411, 378], expansion := "canonical", seeds := 2, shifts := [1, 2], features := ["zpow"]}

end A025944

/-! ## A025944.P1533244671304273225

`3*a(n-1)+A016312(n)` with `a(0)=1`
-/

namespace A025944.P1533244671304273225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  3 * a (n - 1) + A016312 n

end

end A025944.P1533244671304273225

namespace A025944

/-- `3*a(n-1)+A016312(n)` -/
def P1533244671304273225.Spec : Prop :=
  ∀ n, P1533244671304273225.a n = A025944 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1533244671304273225.correct : P1533244671304273225.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025944] [A025944.P1533244671304273225.a, A025944.P1272182225050074504.a] [A016312, A016312.P11406788407636616888.a]

end A025944

/-! ## A025944.P16529551085943320062

`a(n-1)+A017998(n)+a(n-1)` with `a(0)=1`
-/

namespace A025944.P16529551085943320062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A017998 n + a (n - 1))

end

end A025944.P16529551085943320062

namespace A025944

/-- `a(n-1)+A017998(n)+a(n-1)` -/
def P16529551085943320062.Spec : Prop :=
  ∀ n, P16529551085943320062.a n = A025944 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16529551085943320062.correct : P16529551085943320062.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025944] [A025944.P16529551085943320062.a, A025944.P1272182225050074504.a] [A017998, A017998.P16238274345467564117.a]

end A025944

/-! ## A025944.P13499526006072308431

`2*A025933(n)-A025931(n)`
-/

namespace A025944.P13499526006072308431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025933 n - A025931 n

end

end A025944.P13499526006072308431

namespace A025944

/-- `2*A025933(n)-A025931(n)` -/
def P13499526006072308431.Spec : Prop :=
  ∀ n, P13499526006072308431.a n = A025944 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13499526006072308431.correct : P13499526006072308431.Spec := by
  sequence_tactic Tactics.common_recurrence [A025944] [A025944.P13499526006072308431.a, A025944.P1272182225050074504.a] [A025931, A025931.P6192433816313007881.a, A025933, A025933.P2437984052192019539.a] {expansion := "canonical", numerator := [1], denominator := [1, -21, 149, -411, 378], common := [1, -38, 607, -5312, 27811, -89150, 170985, -179676, 79380], part := [1, -38, 607, -5312, 27811, -89150, 170985, -179676, 79380], cofactor := [1, -17, 101, -247, 210], base := 8, partial_sum := 0, terms := [[[1], [1, -17, 101, -247, 210], [1, -21, 149, -411, 378], 0, 0, []], [[1], [1, -19, 121, -309, 270], [1, -19, 125, -329, 294], 0, 0, []]]}

end A025944

/-! ## A025944.P8546292628294059906

`(A025993(n)+A025933(n))/2`
-/

namespace A025944.P8546292628294059906
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A025993 n + A025933 n : ℚ) / 2

end

end A025944.P8546292628294059906

namespace A025944

/-- `(A025993(n)+A025933(n))/2` -/
def P8546292628294059906.Spec : Prop :=
  ∀ n, P8546292628294059906.a n = (A025944 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P8546292628294059906.correct : P8546292628294059906.Spec := by
  sequence_tactic Tactics.common_recurrence [A025944] [A025944.P8546292628294059906.a, A025944.P1272182225050074504.a] [A025933, A025933.P2437984052192019539.a, A025993, A025993.P17603860264064529613.a] {expansion := "canonical", numerator := [1], denominator := [1, -21, 149, -411, 378], common := [1, -40, 669, -6092, 32975, -108624, 212967, -227772, 102060], part := [1, -40, 669, -6092, 32975, -108624, 212967, -227772, 102060], cofactor := [1, -19, 121, -309, 270], base := 8, partial_sum := 0, terms := [[[1], [1, -19, 121, -309, 270], [1, -21, 149, -411, 378], 0, 0, []], [[1], [1, -23, 185, -601, 630], [1, -17, 93, -207, 162], 0, 0, []]]}

end A025944

/-! ## A025944.P1815380545502813635

`A025930(n)+A025988(n)-A025931(n)`
-/

namespace A025944.P1815380545502813635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025930 n + (A025988 n - A025931 n)

end

end A025944.P1815380545502813635

namespace A025944

/-- `A025930(n)+A025988(n)-A025931(n)` -/
def P1815380545502813635.Spec : Prop :=
  ∀ n, P1815380545502813635.a n = A025944 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1815380545502813635.correct : P1815380545502813635.Spec := by
  sequence_tactic Tactics.common_recurrence [A025944] [A025944.P1815380545502813635.a, A025944.P1272182225050074504.a] [A025930, A025930.P13601756097548245917.a, A025931, A025931.P6192433816313007881.a, A025988, A025988.P17696563055670888345.a] {expansion := "canonical", numerator := [1], denominator := [1, -21, 149, -411, 378], common := [1, -37, 576, -4922, 25229, -79413, 149994, -155628, 68040], part := [1, -37, 576, -4922, 25229, -79413, 149994, -155628, 68040], cofactor := [1, -16, 91, -216, 180], base := 8, partial_sum := 0, terms := [[[1], [1, -16, 91, -216, 180], [1, -21, 149, -411, 378], 0, 0, []], [[1], [1, -17, 101, -247, 210], [1, -20, 135, -360, 324], 0, 0, []], [[1], [1, -22, 169, -528, 540], [1, -15, 77, -165, 126], 0, 0, []]]}

end A025944

/-! ## A025944.P6649605182718761351

`A025931(n)+A025988(n)-A025937(n)`
-/

namespace A025944.P6649605182718761351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025931 n + (A025988 n - A025937 n)

end

end A025944.P6649605182718761351

namespace A025944

/-- `A025931(n)+A025988(n)-A025937(n)` -/
def P6649605182718761351.Spec : Prop :=
  ∀ n, P6649605182718761351.a n = A025944 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6649605182718761351.correct : P6649605182718761351.Spec := by
  sequence_tactic Tactics.common_recurrence [A025944] [A025944.P6649605182718761351.a, A025944.P1272182225050074504.a] [A025931, A025931.P6192433816313007881.a, A025937, A025937.P16511030986786114502.a, A025988, A025988.P17696563055670888345.a] {expansion := "canonical", numerator := [1], denominator := [1, -21, 149, -411, 378], common := [1, -56, 1404, -20820, 203214, -1374396, 6601148, -22679548, 55318425, -93441708, 103804848, -68139792, 20003760], part := [1, -56, 1404, -20820, 203214, -1374396, 6601148, -22679548, 55318425, -93441708, 103804848, -68139792, 20003760], cofactor := [1, -35, 520, -4274, 21217, -65063, 120318, -122724, 52920], base := 12, partial_sum := 0, terms := [[[1], [1, -17, 101, -247, 210], [1, -39, 640, -5754, 30913, -101451, 198630, -212436, 95256], 0, 0, []], [[1], [1, -18, 113, -288, 252], [1, -38, 607, -5312, 27811, -89150, 170985, -179676, 79380], 0, 0, []], [[1], [1, -22, 169, -528, 540], [1, -34, 487, -3832, 18115, -52762, 92673, -89964, 37044], 0, 0, []]]}

end A025944

/-! ## A025944.P3866723704178143917

`2*A025946(n)-A025953(n)`
-/

namespace A025944.P3866723704178143917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025946 n - A025953 n

end

end A025944.P3866723704178143917

namespace A025944

/-- `2*A025946(n)-A025953(n)` -/
def P3866723704178143917.Spec : Prop :=
  ∀ n, P3866723704178143917.a n = A025944 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3866723704178143917.correct : P3866723704178143917.Spec := by
  sequence_tactic Tactics.common_recurrence [A025944] [A025944.P3866723704178143917.a, A025944.P1272182225050074504.a] [A025946, A025946.P9825712097474966841.a, A025953, A025953.P11023742091155807756.a] {expansion := "canonical", numerator := [1], denominator := [1, -21, 149, -411, 378], common := [1, -44, 805, -7964, 46423, -162956, 336855, -376236, 174636], part := [1, -44, 805, -7964, 46423, -162956, 336855, -376236, 174636], cofactor := [1, -23, 173, -493, 462], base := 8, partial_sum := 0, terms := [[[1], [1, -23, 173, -493, 462], [1, -21, 149, -411, 378], 0, 0, []], [[1], [1, -25, 205, -615, 594], [1, -19, 125, -329, 294], 0, 0, []]]}

end A025944

/-! ## A025944.P1890914735594607206

`2*A025953(n)-A028010(n)`
-/

namespace A025944.P1890914735594607206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025953 n - A028010 n

end

end A025944.P1890914735594607206

namespace A025944

/-- `2*A025953(n)-A028010(n)` -/
def P1890914735594607206.Spec : Prop :=
  ∀ n, P1890914735594607206.a n = A025944 n

end A025944

/-!
# A025945: Expansion of 1/((1-2*x)*(1-3*x)*(1-7*x)*(1-10*x)).

The programs for A025945, the canonical program `A025945.P11866499576573147729` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025945 has offset 0).

The definition of A025945 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-22x+161x^2-452x^3+420x^4))` (program `A025945.P11866499576573147729`, by `A025945.P11866499576573147729.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025945.P11866499576573147729

`ogf(1/(1-22x+161x^2-452x^3+420x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025945

/-- `ogf(1/(1-22x+161x^2-452x^3+420x^4))` -/
def P11866499576573147729.Spec : Prop :=
  ∀ n, P11866499576573147729.a n = A025945 n

theorem P11866499576573147729.correct : P11866499576573147729.Spec := by
  intro n
  simp only [A025945]

end A025945

/-! ## A025945.P16621393838525392867

`3^(n+1)-2^(n+1)+17*a(n-1)-70*a(n-2)` with `a(0)=1, a(1)=22`
-/

namespace A025945.P16621393838525392867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 22] fun n a =>
  (3 ^ (n + 1) : ℤ) - (2 ^ (n + 1) : ℤ) + 17 * a (n - 1) - 70 * a (n - 2)

end

end A025945.P16621393838525392867

namespace A025945

/-- `3^(n+1)-2^(n+1)+17*a(n-1)-70*a(n-2)` -/
def P16621393838525392867.Spec : Prop :=
  ∀ n, P16621393838525392867.a n = A025945 n

/-- Found by the tactic `generating_function`. -/
theorem P16621393838525392867.correct : P16621393838525392867.Spec := by
  sequence_tactic Tactics.generating_function [A025945] [A025945.P16621393838525392867.a, A025945.P11866499576573147729.a] [] {numerator := [1], denominator := [1, -22, 161, -452, 420], expansion := "canonical", seeds := 2, shifts := [1, 2], features := ["zpow"]}

end A025945

/-! ## A025945.P14031492030220005492

`125*10^n/21-7^(n+3)/60-2^n/5+3^(n+3)/28`
-/

namespace A025945.P14031492030220005492
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (125 * 10 ^ n : ℚ) / 21 - (7 ^ (n + 3) : ℚ) / 60 - (2 ^ n : ℚ) / 5 + (3 ^ (n + 3) : ℚ) / 28

end

end A025945.P14031492030220005492

namespace A025945

/-- `125*10^n/21-7^(n+3)/60-2^n/5+3^(n+3)/28` -/
def P14031492030220005492.Spec : Prop :=
  ∀ n, P14031492030220005492.a n = (A025945 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P14031492030220005492.correct : P14031492030220005492.Spec := by
  sequence_tactic Tactics.generating_function [A025945] [A025945.P14031492030220005492.a, A025945.P11866499576573147729.a] [] {numerator := [1], denominator := [1, -22, 161, -452, 420], expansion := "canonical", features := []}

end A025945

/-! ## A025945.P15845774626894473118

`Δ[A021604(n)-A021234(n)]`
-/

namespace A025945.P15845774626894473118
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021604 n - A021234 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025945.P15845774626894473118

namespace A025945

/-- `Δ[A021604(n)-A021234(n)]` -/
def P15845774626894473118.Spec : Prop :=
  ∀ n, P15845774626894473118.a n = A025945 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15845774626894473118.correct : P15845774626894473118.Spec := by
  sequence_tactic Tactics.common_recurrence [A025945] [A025945.P15845774626894473118.f1, A025945.P15845774626894473118.a, A025945.P11866499576573147729.a] [A021234, A021234.P15410938248954583349.a, A021604, A021604.P1159854803239867497.a] {expansion := "canonical", numerator := [1], denominator := [1, -22, 161, -452, 420], common := [1, -42, 724, -6622, 34771, -106360, 184488, -165760, 58800], part := [1, -42, 724, -6622, 34771, -106360, 184488, -165760, 58800], cofactor := [1, -20, 123, -244, 140], base := 8, partial_sum := 0, terms := [[[1], [1, -20, 123, -244, 140], [1, -22, 161, -452, 420], 0, 0, []], [[1], [1, -20, 123, -244, 140], [1, -22, 161, -452, 420], 1, 0, []], [[1], [1, -21, 141, -331, 210], [1, -21, 142, -348, 280], 0, 0, []], [[1], [1, -21, 141, -331, 210], [1, -21, 142, -348, 280], 1, 0, []]]}

end A025945

/-! ## A025945.P14143942090148515721

`(A025994(n)+A025934(n))/2`
-/

namespace A025945.P14143942090148515721
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A025994 n + A025934 n : ℚ) / 2

end

end A025945.P14143942090148515721

namespace A025945

/-- `(A025994(n)+A025934(n))/2` -/
def P14143942090148515721.Spec : Prop :=
  ∀ n, P14143942090148515721.a n = (A025945 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P14143942090148515721.correct : P14143942090148515721.Spec := by
  sequence_tactic Tactics.common_recurrence [A025945] [A025945.P14143942090148515721.a, A025945.P11866499576573147729.a] [A025934, A025934.P7806361068706034674.a, A025994, A025994.P1423662015105356385.a] {expansion := "canonical", numerator := [1], denominator := [1, -22, 161, -452, 420], common := [1, -42, 732, -6894, 38331, -128952, 257000, -278400, 126000], part := [1, -42, 732, -6894, 38331, -128952, 257000, -278400, 126000], cofactor := [1, -20, 131, -340, 300], base := 8, partial_sum := 0, terms := [[[1], [1, -20, 131, -340, 300], [1, -22, 161, -452, 420], 0, 0, []], [[1], [1, -24, 199, -660, 700], [1, -18, 101, -228, 180], 0, 0, []]]}

end A025945

/-!
# A025946: Expansion of 1/((1-2*x)*(1-3*x)*(1-7*x)*(1-11*x)).

The programs for A025946, the canonical program `A025946.P9825712097474966841` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025946 has offset 0).

The definition of A025946 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-23x+173x^2-493x^3+462x^4))` (program `A025946.P9825712097474966841`, by `A025946.P9825712097474966841.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025946.P17974883537867634094

`3^(n+1)-2^(n+1)+18*a(n-1)-77*a(n-2)` with `a(0)=1, a(1)=23`
-/

namespace A025946.P17974883537867634094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 23] fun n a =>
  (3 ^ (n + 1) : ℤ) - (2 ^ (n + 1) : ℤ) + 18 * a (n - 1) - 77 * a (n - 2)

end

end A025946.P17974883537867634094

namespace A025946

/-- `3^(n+1)-2^(n+1)+18*a(n-1)-77*a(n-2)` -/
def P17974883537867634094.Spec : Prop :=
  ∀ n, P17974883537867634094.a n = A025946 n

/-- Found by the tactic `generating_function`. -/
theorem P17974883537867634094.correct : P17974883537867634094.Spec := by
  sequence_tactic Tactics.generating_function [A025946] [A025946.P17974883537867634094.a, A025946.P9825712097474966841.a] [] {numerator := [1], denominator := [1, -23, 173, -493, 462], expansion := "canonical", seeds := 2, shifts := [1, 2], features := ["zpow"]}

end A025946

/-! ## A025946.P9825712097474966841

`ogf(1/(1-23x+173x^2-493x^3+462x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025946

/-- `ogf(1/(1-23x+173x^2-493x^3+462x^4))` -/
def P9825712097474966841.Spec : Prop :=
  ∀ n, P9825712097474966841.a n = A025946 n

theorem P9825712097474966841.correct : P9825712097474966841.Spec := by
  intro n
  simp only [A025946]

end A025946

/-! ## A025946.P15236044089951460468

`a(n-1)+A018054(n)+a(n-1)` with `a(0)=1`
-/

namespace A025946.P15236044089951460468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A018054 n + a (n - 1))

end

end A025946.P15236044089951460468

namespace A025946

/-- `a(n-1)+A018054(n)+a(n-1)` -/
def P15236044089951460468.Spec : Prop :=
  ∀ n, P15236044089951460468.a n = A025946 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15236044089951460468.correct : P15236044089951460468.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025946] [A025946.P15236044089951460468.a, A025946.P9825712097474966841.a] [A018054, A018054.P1871058716084968106.a]

end A025946

/-! ## A025946.P8437637059012558295

`(A025953(n)+A025944(n))/2`
-/

namespace A025946.P8437637059012558295
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A025953 n + A025944 n : ℚ) / 2

end

end A025946.P8437637059012558295

namespace A025946

/-- `(A025953(n)+A025944(n))/2` -/
def P8437637059012558295.Spec : Prop :=
  ∀ n, P8437637059012558295.a n = (A025946 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P8437637059012558295.correct : P8437637059012558295.Spec := by
  sequence_tactic Tactics.common_recurrence [A025946] [A025946.P8437637059012558295.a, A025946.P9825712097474966841.a] [A025944, A025944.P1272182225050074504.a, A025953, A025953.P11023742091155807756.a] {expansion := "canonical", numerator := [1], denominator := [1, -23, 173, -493, 462], common := [1, -44, 805, -7964, 46423, -162956, 336855, -376236, 174636], part := [1, -44, 805, -7964, 46423, -162956, 336855, -376236, 174636], cofactor := [1, -21, 149, -411, 378], base := 8, partial_sum := 0, terms := [[[1], [1, -21, 149, -411, 378], [1, -23, 173, -493, 462], 0, 0, []], [[1], [1, -25, 205, -615, 594], [1, -19, 125, -329, 294], 0, 0, []]]}

end A025946

/-! ## A025946.P18016378164908404064

`(A025995(n)+A025935(n))/2`
-/

namespace A025946.P18016378164908404064
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A025995 n + A025935 n : ℚ) / 2

end

end A025946.P18016378164908404064

namespace A025946

/-- `(A025995(n)+A025935(n))/2` -/
def P18016378164908404064.Spec : Prop :=
  ∀ n, P18016378164908404064.a n = (A025946 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P18016378164908404064.correct : P18016378164908404064.Spec := by
  sequence_tactic Tactics.common_recurrence [A025946] [A025946.P18016378164908404064.a, A025946.P9825712097474966841.a] [A025935, A025935.P573524739943700715.a, A025995, A025995.P15709415879383879307.a] {expansion := "canonical", numerator := [1], denominator := [1, -23, 173, -493, 462], common := [1, -44, 797, -7740, 44071, -150988, 305135, -334092, 152460], part := [1, -44, 797, -7740, 44071, -150988, 305135, -334092, 152460], cofactor := [1, -21, 141, -371, 330], base := 8, partial_sum := 0, terms := [[[1], [1, -21, 141, -371, 330], [1, -23, 173, -493, 462], 0, 0, []], [[1], [1, -25, 213, -719, 770], [1, -19, 109, -249, 198], 0, 0, []]]}

end A025946

/-! ## A025946.P16763761428792137033

`2*A025974(n)-A028041(n)`
-/

namespace A025946.P16763761428792137033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025974 n - A028041 n

end

end A025946.P16763761428792137033

namespace A025946

/-- `2*A025974(n)-A028041(n)` -/
def P16763761428792137033.Spec : Prop :=
  ∀ n, P16763761428792137033.a n = A025946 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16763761428792137033.correct : P16763761428792137033.Spec := by
  sequence_tactic Tactics.common_recurrence [A025946] [A025946.P16763761428792137033.a, A025946.P9825712097474966841.a] [A025974, A025974.P15065351837245738236.a, A028041, A028041.P9924817263273570542.a] {expansion := "canonical", numerator := [1], denominator := [1, -23, 173, -493, 462], common := [1, -47, 918, -9690, 60237, -225243, 494492, -583660, 284592], part := [1, -47, 918, -9690, 60237, -225243, 494492, -583660, 284592], cofactor := [1, -24, 193, -606, 616], base := 8, partial_sum := 0, terms := [[[1], [1, -24, 193, -606, 616], [1, -23, 173, -493, 462], 0, 0, []], [[1], [1, -25, 215, -755, 924], [1, -22, 153, -380, 308], 0, 0, []]]}

end A025946

/-! ## A025946.P14248754864546438316

`A025972(n)+A025981(n)-A028041(n)`
-/

namespace A025946.P14248754864546438316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025972 n + (A025981 n - A028041 n)

end

end A025946.P14248754864546438316

namespace A025946

/-- `A025972(n)+A025981(n)-A028041(n)` -/
def P14248754864546438316.Spec : Prop :=
  ∀ n, P14248754864546438316.a n = A025946 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14248754864546438316.correct : P14248754864546438316.Spec := by
  sequence_tactic Tactics.common_recurrence [A025946] [A025946.P14248754864546438316.a, A025946.P9825712097474966841.a] [A025972, A025972.P1650319519629071089.a, A025981, A025981.P12029615965630219693.a, A028041, A028041.P9924817263273570542.a] {expansion := "canonical", numerator := [1], denominator := [1, -23, 173, -493, 462], common := [1, -45, 846, -8646, 52341, -191625, 413804, -482244, 232848], part := [1, -45, 846, -8646, 52341, -191625, 413804, -482244, 232848], cofactor := [1, -22, 167, -506, 504], base := 8, partial_sum := 0, terms := [[[1], [1, -22, 167, -506, 504], [1, -23, 173, -493, 462], 0, 0, []], [[1], [1, -26, 227, -754, 792], [1, -19, 125, -329, 294], 0, 0, []], [[1], [1, -25, 215, -755, 924], [1, -20, 131, -316, 252], 0, 0, []]]}

end A025946

/-! ## A025946.P14165730528106040997

`2*A025974(n)-(2*A021614(n)-A021394(n))`
-/

namespace A025946.P14165730528106040997
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025974 n - (2 * A021614 n - A021394 n)

end

end A025946.P14165730528106040997

namespace A025946

/-- `2*A025974(n)-(2*A021614(n)-A021394(n))` -/
def P14165730528106040997.Spec : Prop :=
  ∀ n, P14165730528106040997.a n = A025946 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14165730528106040997.correct : P14165730528106040997.Spec := by
  sequence_tactic Tactics.common_recurrence [A025946] [A025946.P14165730528106040997.a, A025946.P9825712097474966841.a] [A021394, A021394.P4011665387219565409.a, A021614, A021614.P2490740901977754450.a, A025974, A025974.P15065351837245738236.a] {expansion := "canonical", numerator := [1], denominator := [1, -23, 173, -493, 462], common := [1, -42, 717, -6462, 33555, -102798, 181223, -167178, 60984], part := [1, -42, 717, -6462, 33555, -102798, 181223, -167178, 60984], cofactor := [1, -19, 107, -221, 132], base := 8, partial_sum := 0, terms := [[[1], [1, -19, 107, -221, 132], [1, -23, 173, -493, 462], 0, 0, []], [[1], [1, -22, 152, -362, 231], [1, -20, 125, -310, 264], 0, 0, []], [[1], [1, -24, 193, -606, 616], [1, -18, 92, -174, 99], 0, 0, []]]}

end A025946

/-! ## A025946.P1937104666398144713

`2*A025974(n)-(A021594(n)+A021694(n)-A021394(n))`
-/

namespace A025946.P1937104666398144713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025974 n - (A021594 n + (A021694 n - A021394 n))

end

end A025946.P1937104666398144713

namespace A025946

/-- `2*A025974(n)-(A021594(n)+A021694(n)-A021394(n))` -/
def P1937104666398144713.Spec : Prop :=
  ∀ n, P1937104666398144713.a n = A025946 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1937104666398144713.correct : P1937104666398144713.Spec := by
  sequence_tactic Tactics.common_recurrence [A025946] [A025946.P1937104666398144713.a, A025946.P9825712097474966841.a] [A021394, A021394.P4011665387219565409.a, A021594, A021594.P12796524301981661009.a, A021694, A021694.P3302483967888759343.a, A025974, A025974.P15065351837245738236.a] {expansion := "canonical", numerator := [1], denominator := [1, -23, 173, -493, 462], common := [1, -62, 1687, -26562, 268794, -1836996, 8673446, -28443196, 64144829, -96748542, 92332467, -49891842, 11525976], part := [1, -62, 1687, -26562, 268794, -1836996, 8673446, -28443196, 64144829, -96748542, 92332467, -49891842, 11525976], cofactor := [1, -39, 617, -5131, 24351, -67061, 103683, -81369, 24948], base := 12, partial_sum := 0, terms := [[[1], [1, -19, 107, -221, 132], [1, -43, 763, -7243, 39901, -129577, 240657, -231777, 87318], 0, 0, []], [[1], [1, -20, 130, -300, 189], [1, -42, 717, -6462, 33555, -102798, 181223, -167178, 60984], 0, 0, []], [[1], [1, -24, 182, -456, 297], [1, -38, 593, -4958, 24251, -70922, 120667, -108402, 38808], 0, 0, []], [[1], [1, -24, 193, -606, 616], [1, -38, 582, -4654, 21128, -55602, 82458, -62586, 18711], 0, 0, []]]}

end A025946

/-! ## A025946.P7204867149114801692

`Δ[(A021054(n)-A021034(n))/4]`
-/

namespace A025946.P7204867149114801692
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A021054 n - A021034 n : ℚ) / 4

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025946.P7204867149114801692

namespace A025946

/-- `Δ[(A021054(n)-A021034(n))/4]` -/
def P7204867149114801692.Spec : Prop :=
  ∀ n, P7204867149114801692.a n = (A025946 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P7204867149114801692.correct : P7204867149114801692.Spec := by
  sequence_tactic Tactics.common_recurrence [A025946] [A025946.P7204867149114801692.f1, A025946.P7204867149114801692.a, A025946.P9825712097474966841.a] [A021034, A021034.P13080570341910062862.a, A021054, A021054.P14000400931807523759.a] {expansion := "canonical", numerator := [1], denominator := [1, -23, 173, -493, 462], common := [1, -36, 525, -4044, 17991, -47460, 72671, -59052, 19404], part := [1, -36, 525, -4044, 17991, -47460, 72671, -59052, 19404], cofactor := [1, -13, 53, -83, 42], base := 8, partial_sum := 0, terms := [[[1], [1, -13, 53, -83, 42], [1, -23, 173, -493, 462], 0, 0, []], [[1], [1, -13, 53, -83, 42], [1, -23, 173, -493, 462], 1, 0, []], [[1], [1, -17, 77, -127, 66], [1, -19, 125, -329, 294], 0, 0, []], [[1], [1, -17, 77, -127, 66], [1, -19, 125, -329, 294], 1, 0, []]]}

end A025946

/-!
# A025947: Expansion of 1/((1-2*x)*(1-3*x)*(1-7*x)*(1-12*x)).

The programs for A025947, the canonical program `A025947.P15478292792959248557` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025947 has offset 0).

The definition of A025947 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-24x+185x^2-534x^3+504x^4))` (program `A025947.P15478292792959248557`, by `A025947.P15478292792959248557.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025947.P15478292792959248557

`ogf(1/(1-24x+185x^2-534x^3+504x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025947

/-- `ogf(1/(1-24x+185x^2-534x^3+504x^4))` -/
def P15478292792959248557.Spec : Prop :=
  ∀ n, P15478292792959248557.a n = A025947 n

theorem P15478292792959248557.correct : P15478292792959248557.Spec := by
  intro n
  simp only [A025947]

end A025947

/-! ## A025947.P8254070226024237642

`3^(n+1)-2^(n+1)+19*a(n-1)-84*a(n-2)` with `a(0)=1, a(1)=24`
-/

namespace A025947.P8254070226024237642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 24] fun n a =>
  (3 ^ (n + 1) : ℤ) - (2 ^ (n + 1) : ℤ) + 19 * a (n - 1) - 84 * a (n - 2)

end

end A025947.P8254070226024237642

namespace A025947

/-- `3^(n+1)-2^(n+1)+19*a(n-1)-84*a(n-2)` -/
def P8254070226024237642.Spec : Prop :=
  ∀ n, P8254070226024237642.a n = A025947 n

/-- Found by the tactic `generating_function`. -/
theorem P8254070226024237642.correct : P8254070226024237642.Spec := by
  sequence_tactic Tactics.generating_function [A025947] [A025947.P8254070226024237642.a, A025947.P15478292792959248557.a] [] {numerator := [1], denominator := [1, -24, 185, -534, 504], expansion := "canonical", seeds := 2, shifts := [1, 2], features := ["zpow"]}

end A025947

/-! ## A025947.P13888286630640687581

`A016315(n)+3*a(n-1)` with `a(0)=1`
-/

namespace A025947.P13888286630640687581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016315 n + 3 * a (n - 1)

end

end A025947.P13888286630640687581

namespace A025947

/-- `A016315(n)+3*a(n-1)` -/
def P13888286630640687581.Spec : Prop :=
  ∀ n, P13888286630640687581.a n = A025947 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13888286630640687581.correct : P13888286630640687581.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025947] [A025947.P13888286630640687581.a, A025947.P15478292792959248557.a] [A016315, A016315.P5175093448313470322.a]

end A025947

/-! ## A025947.P5631428949229927222

`A016281(n)+7*a(n-1)` with `a(0)=1`
-/

namespace A025947.P5631428949229927222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016281 n + 7 * a (n - 1)

end

end A025947.P5631428949229927222

namespace A025947

/-- `A016281(n)+7*a(n-1)` -/
def P5631428949229927222.Spec : Prop :=
  ∀ n, P5631428949229927222.a n = A025947 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5631428949229927222.correct : P5631428949229927222.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025947] [A025947.P5631428949229927222.a, A025947.P15478292792959248557.a] [A016281, A016281.P8341315224939399382.a]

end A025947

/-! ## A025947.P16259027509341779573

`A016276(n)+12*a(n-1)` with `a(0)=1`
-/

namespace A025947.P16259027509341779573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016276 n + 12 * a (n - 1)

end

end A025947.P16259027509341779573

namespace A025947

/-- `A016276(n)+12*a(n-1)` -/
def P16259027509341779573.Spec : Prop :=
  ∀ n, P16259027509341779573.a n = A025947 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16259027509341779573.correct : P16259027509341779573.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025947] [A025947.P16259027509341779573.a, A025947.P15478292792959248557.a] [A016276, A016276.P12987353142247608090.a]

end A025947

/-! ## A025947.P2112685622558681225

`a(n-1)+A018055(n)+a(n-1)` with `a(0)=1`
-/

namespace A025947.P2112685622558681225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A018055 n + a (n - 1))

end

end A025947.P2112685622558681225

namespace A025947

/-- `a(n-1)+A018055(n)+a(n-1)` -/
def P2112685622558681225.Spec : Prop :=
  ∀ n, P2112685622558681225.a n = A025947 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2112685622558681225.correct : P2112685622558681225.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025947] [A025947.P2112685622558681225.a, A025947.P15478292792959248557.a] [A018055, A018055.P9376019683650192817.a]

end A025947

/-!
# A025948: Expansion of 1/((1-2*x)*(1-3*x)*(1-8*x)*(1-9*x)).

The programs for A025948, the canonical program `A025948.P8675465775709391496` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025948 has offset 0).

The definition of A025948 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-22x+163x^2-462x^3+432x^4))` (program `A025948.P8675465775709391496`, by `A025948.P8675465775709391496.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025948.P3441698919851631226

`3^(n+1)-2^(n+1)+17*a(n-1)-72*a(n-2)` with `a(0)=1, a(1)=22`
-/

namespace A025948.P3441698919851631226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 22] fun n a =>
  (3 ^ (n + 1) : ℤ) - (2 ^ (n + 1) : ℤ) + 17 * a (n - 1) - 72 * a (n - 2)

end

end A025948.P3441698919851631226

namespace A025948

/-- `3^(n+1)-2^(n+1)+17*a(n-1)-72*a(n-2)` -/
def P3441698919851631226.Spec : Prop :=
  ∀ n, P3441698919851631226.a n = A025948 n

/-- Found by the tactic `generating_function`. -/
theorem P3441698919851631226.correct : P3441698919851631226.Spec := by
  sequence_tactic Tactics.generating_function [A025948] [A025948.P3441698919851631226.a, A025948.P8675465775709391496.a] [] {numerator := [1], denominator := [1, -22, 163, -462, 432], expansion := "canonical", seeds := 2, shifts := [1, 2], features := ["zpow"]}

end A025948

/-! ## A025948.P8675465775709391496

`ogf(1/(1-22x+163x^2-462x^3+432x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025948

/-- `ogf(1/(1-22x+163x^2-462x^3+432x^4))` -/
def P8675465775709391496.Spec : Prop :=
  ∀ n, P8675465775709391496.a n = A025948 n

theorem P8675465775709391496.correct : P8675465775709391496.Spec := by
  intro n
  simp only [A025948]

end A025948

/-! ## A025948.P17412730827754948564

`A016316(n)+3*a(n-1)` with `a(0)=1`
-/

namespace A025948.P17412730827754948564
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016316 n + 3 * a (n - 1)

end

end A025948.P17412730827754948564

namespace A025948

/-- `A016316(n)+3*a(n-1)` -/
def P17412730827754948564.Spec : Prop :=
  ∀ n, P17412730827754948564.a n = A025948 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17412730827754948564.correct : P17412730827754948564.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025948] [A025948.P17412730827754948564.a, A025948.P8675465775709391496.a] [A016316, A016316.P11305439540744214303.a]

end A025948

/-! ## A025948.P7662885527361325856

`a(n-1)+A018056(n)+a(n-1)` with `a(0)=1`
-/

namespace A025948.P7662885527361325856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A018056 n + a (n - 1))

end

end A025948.P7662885527361325856

namespace A025948

/-- `a(n-1)+A018056(n)+a(n-1)` -/
def P7662885527361325856.Spec : Prop :=
  ∀ n, P7662885527361325856.a n = A025948 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7662885527361325856.correct : P7662885527361325856.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025948] [A025948.P7662885527361325856.a, A025948.P8675465775709391496.a] [A018056, A018056.P17713825640660678899.a]

end A025948

/-! ## A025948.P250925956794208286

`Δ[A021048(n)-A021044(n)]`
-/

namespace A025948.P250925956794208286
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021048 n - A021044 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025948.P250925956794208286

namespace A025948

/-- `Δ[A021048(n)-A021044(n)]` -/
def P250925956794208286.Spec : Prop :=
  ∀ n, P250925956794208286.a n = A025948 n

/-- Found by the tactic `common_recurrence`. -/
theorem P250925956794208286.correct : P250925956794208286.Spec := by
  sequence_tactic Tactics.common_recurrence [A025948] [A025948.P250925956794208286.f1, A025948.P250925956794208286.a, A025948.P8675465775709391496.a] [A021044, A021044.P7725288055420087983.a, A021048, A021048.P10855668712314099658.a] {expansion := "canonical", numerator := [1], denominator := [1, -22, 163, -462, 432], common := [1, -36, 530, -4136, 18633, -49684, 76740, -62784, 20736], part := [1, -36, 530, -4136, 18633, -49684, 76740, -62784, 20736], cofactor := [1, -14, 59, -94, 48], base := 8, partial_sum := 0, terms := [[[1], [1, -14, 59, -94, 48], [1, -22, 163, -462, 432], 0, 0, []], [[1], [1, -14, 59, -94, 48], [1, -22, 163, -462, 432], 1, 0, []], [[1], [1, -15, 65, -105, 54], [1, -21, 150, -416, 384], 0, 0, []], [[1], [1, -15, 65, -105, 54], [1, -21, 150, -416, 384], 1, 0, []]]}

end A025948

/-! ## A025948.P8256970108562880274

`2*A021634(n)-A021264(n)`
-/

namespace A025948.P8256970108562880274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021634 n - A021264 n

end

end A025948.P8256970108562880274

namespace A025948

/-- `2*A021634(n)-A021264(n)` -/
def P8256970108562880274.Spec : Prop :=
  ∀ n, P8256970108562880274.a n = A025948 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8256970108562880274.correct : P8256970108562880274.Spec := by
  sequence_tactic Tactics.common_recurrence [A025948] [A025948.P8256970108562880274.a, A025948.P8675465775709391496.a] [A021264, A021264.P9366244983471317747.a, A021634, A021634.P16953132023550520285.a] {expansion := "canonical", numerator := [1], denominator := [1, -22, 163, -462, 432], common := [1, -42, 728, -6722, 35691, -110308, 192972, -174528, 62208], part := [1, -42, 728, -6722, 35691, -110308, 192972, -174528, 62208], cofactor := [1, -20, 125, -250, 144], base := 8, partial_sum := 0, terms := [[[1], [1, -20, 125, -250, 144], [1, -22, 163, -462, 432], 0, 0, []], [[1], [1, -21, 143, -339, 216], [1, -21, 144, -356, 288], 0, 0, []]]}

end A025948

/-! ## A025948.P6655992904210274975

`2*A025944(n)-A025943(n)`
-/

namespace A025948.P6655992904210274975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025944 n - A025943 n

end

end A025948.P6655992904210274975

namespace A025948

/-- `2*A025944(n)-A025943(n)` -/
def P6655992904210274975.Spec : Prop :=
  ∀ n, P6655992904210274975.a n = A025948 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6655992904210274975.correct : P6655992904210274975.Spec := by
  sequence_tactic Tactics.common_recurrence [A025948] [A025948.P6655992904210274975.a, A025948.P8675465775709391496.a] [A025943, A025943.P2575977716037337469.a, A025944, A025944.P1272182225050074504.a] {expansion := "canonical", numerator := [1], denominator := [1, -22, 163, -462, 432], common := [1, -42, 740, -7106, 40479, -139636, 284892, -315072, 145152], part := [1, -42, 740, -7106, 40479, -139636, 284892, -315072, 145152], cofactor := [1, -20, 137, -370, 336], base := 8, partial_sum := 0, terms := [[[1], [1, -20, 137, -370, 336], [1, -22, 163, -462, 432], 0, 0, []], [[1], [1, -21, 149, -411, 378], [1, -21, 150, -416, 384], 0, 0, []]]}

end A025948

/-! ## A025948.P10349797816713969074

`A016278(n+1)-A016277(n+1)`
-/

namespace A025948.P10349797816713969074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016278 (n + 1) - A016277 (n + 1)

end

end A025948.P10349797816713969074

namespace A025948

/-- `A016278(n+1)-A016277(n+1)` -/
def P10349797816713969074.Spec : Prop :=
  ∀ n, P10349797816713969074.a n = A025948 n

/-- Found by the tactic `common_recurrence`. -/
theorem P10349797816713969074.correct : P10349797816713969074.Spec := by
  sequence_tactic Tactics.common_recurrence [A025948] [A025948.P10349797816713969074.a, A025948.P8675465775709391496.a] [A016277, A016277.P16052130479154128871.a, A016278, A016278.P17667329446787708800.a] {expansion := "canonical", numerator := [1], denominator := [1, -22, 163, -462, 432], common := [1, -22, 163, -462, 432], part := [1, -22, 163, -462, 432], cofactor := [1], base := 4, partial_sum := 0, terms := [[[1], [1, -13, 46, -48], [1, -9], 1, 0, []], [[1], [1, -14, 51, -54], [1, -8], 1, 0, []]]}

end A025948

/-! ## A025948.P14762569163133393650

`Δ[A021634(n)-A021264(n)]`
-/

namespace A025948.P14762569163133393650
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021634 n - A021264 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025948.P14762569163133393650

namespace A025948

/-- `Δ[A021634(n)-A021264(n)]` -/
def P14762569163133393650.Spec : Prop :=
  ∀ n, P14762569163133393650.a n = A025948 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14762569163133393650.correct : P14762569163133393650.Spec := by
  sequence_tactic Tactics.common_recurrence [A025948] [A025948.P14762569163133393650.f1, A025948.P14762569163133393650.a, A025948.P8675465775709391496.a] [A021264, A021264.P9366244983471317747.a, A021634, A021634.P16953132023550520285.a] {expansion := "canonical", numerator := [1], denominator := [1, -22, 163, -462, 432], common := [1, -42, 728, -6722, 35691, -110308, 192972, -174528, 62208], part := [1, -42, 728, -6722, 35691, -110308, 192972, -174528, 62208], cofactor := [1, -20, 125, -250, 144], base := 8, partial_sum := 0, terms := [[[1], [1, -20, 125, -250, 144], [1, -22, 163, -462, 432], 0, 0, []], [[1], [1, -20, 125, -250, 144], [1, -22, 163, -462, 432], 1, 0, []], [[1], [1, -21, 143, -339, 216], [1, -21, 144, -356, 288], 0, 0, []], [[1], [1, -21, 143, -339, 216], [1, -21, 144, -356, 288], 1, 0, []]]}

end A025948

/-! ## A025948.P6189491010592880906

`2*A025949(n)-A025952(n)`
-/

namespace A025948.P6189491010592880906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025949 n - A025952 n

end

end A025948.P6189491010592880906

namespace A025948

/-- `2*A025949(n)-A025952(n)` -/
def P6189491010592880906.Spec : Prop :=
  ∀ n, P6189491010592880906.a n = A025948 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6189491010592880906.correct : P6189491010592880906.Spec := by
  sequence_tactic Tactics.common_recurrence [A025948] [A025948.P6189491010592880906.a, A025948.P8675465775709391496.a] [A025949, A025949.P18230896524775221650.a, A025952, A025952.P10502539619752610500.a] {expansion := "canonical", numerator := [1], denominator := [1, -22, 163, -462, 432], common := [1, -45, 845, -8591, 51402, -184612, 388968, -441216, 207360], part := [1, -45, 845, -8591, 51402, -184612, 388968, -441216, 207360], cofactor := [1, -23, 176, -508, 480], base := 8, partial_sum := 0, terms := [[[1], [1, -23, 176, -508, 480], [1, -22, 163, -462, 432], 0, 0, []], [[1], [1, -24, 191, -564, 540], [1, -21, 150, -416, 384], 0, 0, []]]}

end A025948

/-!
# A025949: Expansion of 1/((1-2*x)*(1-3*x)*(1-8*x)*(1-10*x)).

The programs for A025949, the canonical program `A025949.P18230896524775221650` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025949 has offset 0).

The definition of A025949 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-23x+176x^2-508x^3+480x^4))` (program `A025949.P18230896524775221650`, by `A025949.P18230896524775221650.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025949.P18230896524775221650

`ogf(1/(1-23x+176x^2-508x^3+480x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025949

/-- `ogf(1/(1-23x+176x^2-508x^3+480x^4))` -/
def P18230896524775221650.Spec : Prop :=
  ∀ n, P18230896524775221650.a n = A025949 n

theorem P18230896524775221650.correct : P18230896524775221650.Spec := by
  intro n
  simp only [A025949]

end A025949

/-! ## A025949.P17700594514889615468

`3^(n+1)-2^(n+1)+18*a(n-1)-80*a(n-2)` with `a(0)=1, a(1)=23`
-/

namespace A025949.P17700594514889615468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 23] fun n a =>
  (3 ^ (n + 1) : ℤ) - (2 ^ (n + 1) : ℤ) + 18 * a (n - 1) - 80 * a (n - 2)

end

end A025949.P17700594514889615468

namespace A025949

/-- `3^(n+1)-2^(n+1)+18*a(n-1)-80*a(n-2)` -/
def P17700594514889615468.Spec : Prop :=
  ∀ n, P17700594514889615468.a n = A025949 n

/-- Found by the tactic `generating_function`. -/
theorem P17700594514889615468.correct : P17700594514889615468.Spec := by
  sequence_tactic Tactics.generating_function [A025949] [A025949.P17700594514889615468.a, A025949.P18230896524775221650.a] [] {numerator := [1], denominator := [1, -23, 176, -508, 480], expansion := "canonical", seeds := 2, shifts := [1, 2], features := ["zpow"]}

end A025949

/-! ## A025949.P5433648346271327076

`A018069(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A025949.P5433648346271327076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A018069 n + 2 * a (n - 1)

end

end A025949.P5433648346271327076

namespace A025949

/-- `A018069(n)+2*a(n-1)` -/
def P5433648346271327076.Spec : Prop :=
  ∀ n, P5433648346271327076.a n = A025949 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5433648346271327076.correct : P5433648346271327076.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025949] [A025949.P5433648346271327076.a, A025949.P18230896524775221650.a] [A018069, A018069.P13104928307275191755.a]

end A025949

/-! ## A025949.P14592256496555410972

`2*A025940(n)-A025938(n)`
-/

namespace A025949.P14592256496555410972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025940 n - A025938 n

end

end A025949.P14592256496555410972

namespace A025949

/-- `2*A025940(n)-A025938(n)` -/
def P14592256496555410972.Spec : Prop :=
  ∀ n, P14592256496555410972.a n = A025949 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14592256496555410972.correct : P14592256496555410972.Spec := by
  sequence_tactic Tactics.common_recurrence [A025949] [A025949.P14592256496555410972.a, A025949.P18230896524775221650.a] [A025938, A025938.P1078947030807843564.a, A025940, A025940.P3738193732538223966.a] {expansion := "canonical", numerator := [1], denominator := [1, -23, 176, -508, 480], common := [1, -42, 737, -7028, 39696, -135760, 274800, -301824, 138240], part := [1, -42, 737, -7028, 39696, -135760, 274800, -301824, 138240], cofactor := [1, -19, 124, -324, 288], base := 8, partial_sum := 0, terms := [[[1], [1, -19, 124, -324, 288], [1, -23, 176, -508, 480], 0, 0, []], [[1], [1, -21, 146, -396, 360], [1, -21, 150, -416, 384], 0, 0, []]]}

end A025949

/-! ## A025949.P11016101849590315416

`(A025952(n)+A025948(n))/2`
-/

namespace A025949.P11016101849590315416
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A025952 n + A025948 n : ℚ) / 2

end

end A025949.P11016101849590315416

namespace A025949

/-- `(A025952(n)+A025948(n))/2` -/
def P11016101849590315416.Spec : Prop :=
  ∀ n, P11016101849590315416.a n = (A025949 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P11016101849590315416.correct : P11016101849590315416.Spec := by
  sequence_tactic Tactics.common_recurrence [A025949] [A025949.P11016101849590315416.a, A025949.P18230896524775221650.a] [A025948, A025948.P8675465775709391496.a, A025952, A025952.P10502539619752610500.a] {expansion := "canonical", numerator := [1], denominator := [1, -23, 176, -508, 480], common := [1, -45, 845, -8591, 51402, -184612, 388968, -441216, 207360], part := [1, -45, 845, -8591, 51402, -184612, 388968, -441216, 207360], cofactor := [1, -22, 163, -462, 432], base := 8, partial_sum := 0, terms := [[[1], [1, -22, 163, -462, 432], [1, -23, 176, -508, 480], 0, 0, []], [[1], [1, -24, 191, -564, 540], [1, -21, 150, -416, 384], 0, 0, []]]}

end A025949

/-! ## A025949.P11061210277977428862

`(A028080(n)+A025938(n))/2`
-/

namespace A025949.P11061210277977428862
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028080 n + A025938 n : ℚ) / 2

end

end A025949.P11061210277977428862

namespace A025949

/-- `(A028080(n)+A025938(n))/2` -/
def P11061210277977428862.Spec : Prop :=
  ∀ n, P11061210277977428862.a n = (A025949 n : ℚ)

end A025949

/-! ## A025949.P390695627462948938

`A025932(n)+A025998(n)-A025934(n)`
-/

namespace A025949.P390695627462948938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025932 n + (A025998 n - A025934 n)

end

end A025949.P390695627462948938

namespace A025949

/-- `A025932(n)+A025998(n)-A025934(n)` -/
def P390695627462948938.Spec : Prop :=
  ∀ n, P390695627462948938.a n = A025949 n

/-- Found by the tactic `common_recurrence`. -/
theorem P390695627462948938.correct : P390695627462948938.Spec := by
  sequence_tactic Tactics.common_recurrence [A025949] [A025949.P390695627462948938.a, A025949.P18230896524775221650.a] [A025932, A025932.P6774253899231698380.a, A025934, A025934.P7806361068706034674.a, A025998, A025998.P7992914598017662114.a] {expansion := "canonical", numerator := [1], denominator := [1, -23, 176, -508, 480], common := [1, -41, 701, -6507, 35794, -119476, 236744, -255360, 115200], part := [1, -41, 701, -6507, 35794, -119476, 236744, -255360, 115200], cofactor := [1, -18, 111, -278, 240], base := 8, partial_sum := 0, terms := [[[1], [1, -18, 111, -278, 240], [1, -23, 176, -508, 480], 0, 0, []], [[1], [1, -20, 131, -340, 300], [1, -21, 150, -416, 384], 0, 0, []], [[1], [1, -25, 216, -740, 800], [1, -16, 85, -186, 144], 0, 0, []]]}

end A025949

/-!
# A025950: Expansion of 1/((1-2*x)*(1-3*x)*(1-8*x)*(1-11*x)).

The programs for A025950, the canonical program `A025950.P8020826076332995931` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025950 has offset 0).

The definition of A025950 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-24x+189x^2-554x^3+528x^4))` (program `A025950.P8020826076332995931`, by `A025950.P8020826076332995931.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025950.P5012519885792714119

`3^(n+1)-2^(n+1)+19*a(n-1)-88*a(n-2)` with `a(0)=1, a(1)=24`
-/

namespace A025950.P5012519885792714119
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 24] fun n a =>
  (3 ^ (n + 1) : ℤ) - (2 ^ (n + 1) : ℤ) + 19 * a (n - 1) - 88 * a (n - 2)

end

end A025950.P5012519885792714119

namespace A025950

/-- `3^(n+1)-2^(n+1)+19*a(n-1)-88*a(n-2)` -/
def P5012519885792714119.Spec : Prop :=
  ∀ n, P5012519885792714119.a n = A025950 n

/-- Found by the tactic `generating_function`. -/
theorem P5012519885792714119.correct : P5012519885792714119.Spec := by
  sequence_tactic Tactics.generating_function [A025950] [A025950.P5012519885792714119.a, A025950.P8020826076332995931.a] [] {numerator := [1], denominator := [1, -24, 189, -554, 528], expansion := "canonical", seeds := 2, shifts := [1, 2], features := ["zpow"]}

end A025950

/-! ## A025950.P8020826076332995931

`ogf(1/(1-24x+189x^2-554x^3+528x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025950

/-- `ogf(1/(1-24x+189x^2-554x^3+528x^4))` -/
def P8020826076332995931.Spec : Prop :=
  ∀ n, P8020826076332995931.a n = A025950 n

theorem P8020826076332995931.correct : P8020826076332995931.Spec := by
  intro n
  simp only [A025950]

end A025950

/-! ## A025950.P11296205763805812109

`A016318(n)+3*a(n-1)` with `a(0)=1`
-/

namespace A025950.P11296205763805812109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016318 n + 3 * a (n - 1)

end

end A025950.P11296205763805812109

namespace A025950

/-- `A016318(n)+3*a(n-1)` -/
def P11296205763805812109.Spec : Prop :=
  ∀ n, P11296205763805812109.a n = A025950 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11296205763805812109.correct : P11296205763805812109.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025950] [A025950.P11296205763805812109.a, A025950.P8020826076332995931.a] [A016318, A016318.P5603485510193658821.a]

end A025950

/-! ## A025950.P2107525656391274249

`a(n-1)+A018070(n)+a(n-1)` with `a(0)=1`
-/

namespace A025950.P2107525656391274249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A018070 n + a (n - 1))

end

end A025950.P2107525656391274249

namespace A025950

/-- `a(n-1)+A018070(n)+a(n-1)` -/
def P2107525656391274249.Spec : Prop :=
  ∀ n, P2107525656391274249.a n = A025950 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2107525656391274249.correct : P2107525656391274249.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025950] [A025950.P2107525656391274249.a, A025950.P8020826076332995931.a] [A018070, A018070.P15991476063474127924.a]

end A025950

/-! ## A025950.P15734882650004057021

`2*A025935(n)-A025932(n)`
-/

namespace A025950.P15734882650004057021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025935 n - A025932 n

end

end A025950.P15734882650004057021

namespace A025950

/-- `2*A025935(n)-A025932(n)` -/
def P15734882650004057021.Spec : Prop :=
  ∀ n, P15734882650004057021.a n = A025950 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15734882650004057021.correct : P15734882650004057021.Spec := by
  sequence_tactic Tactics.common_recurrence [A025950] [A025950.P15734882650004057021.a, A025950.P8020826076332995931.a] [A025932, A025932.P6774253899231698380.a, A025935, A025935.P573524739943700715.a] {expansion := "canonical", numerator := [1], denominator := [1, -24, 189, -554, 528], common := [1, -42, 732, -6898, 38391, -129300, 257980, -279744, 126720], part := [1, -42, 732, -6898, 38391, -129300, 257980, -279744, 126720], cofactor := [1, -18, 111, -278, 240], base := 8, partial_sum := 0, terms := [[[1], [1, -18, 111, -278, 240], [1, -24, 189, -554, 528], 0, 0, []], [[1], [1, -21, 141, -371, 330], [1, -21, 150, -416, 384], 0, 0, []]]}

end A025950

/-! ## A025950.P6762764417359481556

`A025931(n)+A025995(n)-A025932(n)`
-/

namespace A025950.P6762764417359481556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025931 n + (A025995 n - A025932 n)

end

end A025950.P6762764417359481556

namespace A025950

/-- `A025931(n)+A025995(n)-A025932(n)` -/
def P6762764417359481556.Spec : Prop :=
  ∀ n, P6762764417359481556.a n = A025950 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6762764417359481556.correct : P6762764417359481556.Spec := by
  sequence_tactic Tactics.common_recurrence [A025950] [A025950.P6762764417359481556.a, A025950.P8020826076332995931.a] [A025931, A025931.P6192433816313007881.a, A025932, A025932.P6774253899231698380.a, A025995, A025995.P15709415879383879307.a] {expansion := "canonical", numerator := [1], denominator := [1, -24, 189, -554, 528], common := [1, -41, 698, -6438, 35173, -116653, 229856, -246756, 110880], part := [1, -41, 698, -6438, 35173, -116653, 229856, -246756, 110880], cofactor := [1, -17, 101, -247, 210], base := 8, partial_sum := 0, terms := [[[1], [1, -17, 101, -247, 210], [1, -24, 189, -554, 528], 0, 0, []], [[1], [1, -18, 111, -278, 240], [1, -23, 173, -493, 462], 0, 0, []], [[1], [1, -25, 213, -719, 770], [1, -16, 85, -186, 144], 0, 0, []]]}

end A025950

/-! ## A025950.P7627736300776956826

`A025932(n)-(A025935(n)-A028066(n))`
-/

namespace A025950.P7627736300776956826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025932 n - (A025935 n - A028066 n)

end

end A025950.P7627736300776956826

namespace A025950

/-- `A025932(n)-(A025935(n)-A028066(n))` -/
def P7627736300776956826.Spec : Prop :=
  ∀ n, P7627736300776956826.a n = A025950 n

end A025950

/-! ## A025950.P3470404381289379771

`(A028066(n)+A025935(n))/2`
-/

namespace A025950.P3470404381289379771
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028066 n + A025935 n : ℚ) / 2

end

end A025950.P3470404381289379771

namespace A025950

/-- `(A028066(n)+A025935(n))/2` -/
def P3470404381289379771.Spec : Prop :=
  ∀ n, P3470404381289379771.a n = (A025950 n : ℚ)

end A025950

/-!
# A025951: Expansion of 1/((1-2*x)*(1-3*x)*(1-8*x)*(1-12*x)).

The programs for A025951, the canonical program `A025951.P11118706094859269066` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025951 has offset 0).

The definition of A025951 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-25x+202x^2-600x^3+576x^4))` (program `A025951.P11118706094859269066`, by `A025951.P11118706094859269066.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025951.P11118706094859269066

`ogf(1/(1-25x+202x^2-600x^3+576x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025951

/-- `ogf(1/(1-25x+202x^2-600x^3+576x^4))` -/
def P11118706094859269066.Spec : Prop :=
  ∀ n, P11118706094859269066.a n = A025951 n

theorem P11118706094859269066.correct : P11118706094859269066.Spec := by
  intro n
  simp only [A025951]

end A025951

/-! ## A025951.P5042589742400181646

`3^(n+1)-2^(n+1)+20*a(n-1)-96*a(n-2)` with `a(0)=1, a(1)=25`
-/

namespace A025951.P5042589742400181646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 25] fun n a =>
  (3 ^ (n + 1) : ℤ) - (2 ^ (n + 1) : ℤ) + 20 * a (n - 1) - 96 * a (n - 2)

end

end A025951.P5042589742400181646

namespace A025951

/-- `3^(n+1)-2^(n+1)+20*a(n-1)-96*a(n-2)` -/
def P5042589742400181646.Spec : Prop :=
  ∀ n, P5042589742400181646.a n = A025951 n

/-- Found by the tactic `generating_function`. -/
theorem P5042589742400181646.correct : P5042589742400181646.Spec := by
  sequence_tactic Tactics.generating_function [A025951] [A025951.P5042589742400181646.a, A025951.P11118706094859269066.a] [] {numerator := [1], denominator := [1, -25, 202, -600, 576], expansion := "canonical", seeds := 2, shifts := [1, 2], features := ["zpow"]}

end A025951

/-! ## A025951.P6313849966027221256

`a(n-1)+A018071(n)+a(n-1)` with `a(0)=1`
-/

namespace A025951.P6313849966027221256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A018071 n + a (n - 1))

end

end A025951.P6313849966027221256

namespace A025951

/-- `a(n-1)+A018071(n)+a(n-1)` -/
def P6313849966027221256.Spec : Prop :=
  ∀ n, P6313849966027221256.a n = A025951 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6313849966027221256.correct : P6313849966027221256.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025951] [A025951.P6313849966027221256.a, A025951.P11118706094859269066.a] [A018071, A018071.P7053735517749827158.a]

end A025951

/-! ## A025951.P4114148330249271378

`3*a(n-1)+Δ[A000918(n)]*A016222(n)` with `a(0)=1`
-/

namespace A025951.P4114148330249271378
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000918 n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  3 * a (n - 1) + (f1 (n + 1) - f1 n) * A016222 n

end

end A025951.P4114148330249271378

namespace A025951

/-- `3*a(n-1)+Δ[A000918(n)]*A016222(n)` -/
def P4114148330249271378.Spec : Prop :=
  ∀ n, P4114148330249271378.a n = A025951 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4114148330249271378.correct : P4114148330249271378.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025951] [A025951.P4114148330249271378.f1, A025951.P4114148330249271378.a, A025951.P11118706094859269066.a] [A000918, A000918.P14329454465793069288.a, A016222, A016222.P9048036607457873513.a]

end A025951

/-! ## A025951.P13000129326896519557

`3*a(n-1)+A016222(n)*A017912(2*n)` with `a(0)=1`
-/

namespace A025951.P13000129326896519557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  3 * a (n - 1) + A016222 n * A017912 (2 * n)

end

end A025951.P13000129326896519557

namespace A025951

/-- `3*a(n-1)+A016222(n)*A017912(2*n)` -/
def P13000129326896519557.Spec : Prop :=
  ∀ n, P13000129326896519557.a n = A025951 n

end A025951

/-! ## A025951.P18005252803207057206

`A021674(n)+A021674(n)-A021279(n)`
-/

namespace A025951.P18005252803207057206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021674 n + (A021674 n - A021279 n)

end

end A025951.P18005252803207057206

namespace A025951

/-- `A021674(n)+A021674(n)-A021279(n)` -/
def P18005252803207057206.Spec : Prop :=
  ∀ n, P18005252803207057206.a n = A025951 n

/-- Found by the tactic `common_recurrence`. -/
theorem P18005252803207057206.correct : P18005252803207057206.Spec := by
  sequence_tactic Tactics.common_recurrence [A025951] [A025951.P18005252803207057206.a, A025951.P11118706094859269066.a] [A021279, A021279.P147926018533270593.a, A021674, A021674.P12620095654012294151.a] {expansion := "canonical", numerator := [1], denominator := [1, -25, 202, -600, 576], common := [1, -48, 935, -9524, 54684, -179104, 326592, -304128, 110592], part := [1, -48, 935, -9524, 54684, -179104, 326592, -304128, 110592], cofactor := [1, -23, 158, -328, 192], base := 8, partial_sum := 0, terms := [[[1], [1, -23, 158, -328, 192], [1, -25, 202, -600, 576], 0, 0, []], [[1], [1, -24, 179, -444, 288], [1, -24, 180, -464, 384], 0, 0, []]]}

end A025951

/-! ## A025951.P4739133001148287712

`Δ[A021674(n)-A021279(n)]`
-/

namespace A025951.P4739133001148287712
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021674 n - A021279 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025951.P4739133001148287712

namespace A025951

/-- `Δ[A021674(n)-A021279(n)]` -/
def P4739133001148287712.Spec : Prop :=
  ∀ n, P4739133001148287712.a n = A025951 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4739133001148287712.correct : P4739133001148287712.Spec := by
  sequence_tactic Tactics.common_recurrence [A025951] [A025951.P4739133001148287712.f1, A025951.P4739133001148287712.a, A025951.P11118706094859269066.a] [A021279, A021279.P147926018533270593.a, A021674, A021674.P12620095654012294151.a] {expansion := "canonical", numerator := [1], denominator := [1, -25, 202, -600, 576], common := [1, -48, 935, -9524, 54684, -179104, 326592, -304128, 110592], part := [1, -48, 935, -9524, 54684, -179104, 326592, -304128, 110592], cofactor := [1, -23, 158, -328, 192], base := 8, partial_sum := 0, terms := [[[1], [1, -23, 158, -328, 192], [1, -25, 202, -600, 576], 0, 0, []], [[1], [1, -23, 158, -328, 192], [1, -25, 202, -600, 576], 1, 0, []], [[1], [1, -24, 179, -444, 288], [1, -24, 180, -464, 384], 0, 0, []], [[1], [1, -24, 179, -444, 288], [1, -24, 180, -464, 384], 1, 0, []]]}

end A025951

/-! ## A025951.P93575899351571562

`(A025956(n)+A025949(n))/2`
-/

namespace A025951.P93575899351571562
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A025956 n + A025949 n : ℚ) / 2

end

end A025951.P93575899351571562

namespace A025951

/-- `(A025956(n)+A025949(n))/2` -/
def P93575899351571562.Spec : Prop :=
  ∀ n, P93575899351571562.a n = (A025951 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P93575899351571562.correct : P93575899351571562.Spec := by
  sequence_tactic Tactics.common_recurrence [A025951] [A025951.P93575899351571562.a, A025951.P11118706094859269066.a] [A025949, A025949.P18230896524775221650.a, A025956, A025956.P7500854821474123254.a] {expansion := "canonical", numerator := [1], denominator := [1, -25, 202, -600, 576], common := [1, -48, 953, -10154, 63108, -233464, 503136, -580608, 276480], part := [1, -48, 953, -10154, 63108, -233464, 503136, -580608, 276480], cofactor := [1, -23, 176, -508, 480], base := 8, partial_sum := 0, terms := [[[1], [1, -23, 176, -508, 480], [1, -25, 202, -600, 576], 0, 0, []], [[1], [1, -27, 236, -732, 720], [1, -21, 150, -416, 384], 0, 0, []]]}

end A025951

/-! ## A025951.P10013832329924490904

`(A028067(n)+A025936(n))/2`
-/

namespace A025951.P10013832329924490904
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028067 n + A025936 n : ℚ) / 2

end

end A025951.P10013832329924490904

namespace A025951

/-- `(A028067(n)+A025936(n))/2` -/
def P10013832329924490904.Spec : Prop :=
  ∀ n, P10013832329924490904.a n = (A025951 n : ℚ)

end A025951

/-!
# A025952: Expansion of 1/((1-2*x)*(1-3*x)*(1-9*x)*(1-10*x)).

The programs for A025952, the canonical program `A025952.P10502539619752610500` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025952 has offset 0).

The definition of A025952 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-24x+191x^2-564x^3+540x^4))` (program `A025952.P10502539619752610500`, by `A025952.P10502539619752610500.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025952.P10502539619752610500

`ogf(1/(1-24x+191x^2-564x^3+540x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025952

/-- `ogf(1/(1-24x+191x^2-564x^3+540x^4))` -/
def P10502539619752610500.Spec : Prop :=
  ∀ n, P10502539619752610500.a n = A025952 n

theorem P10502539619752610500.correct : P10502539619752610500.Spec := by
  intro n
  simp only [A025952]

end A025952

/-! ## A025952.P10437461634339574888

`3^(n+1)-2^(n+1)+19*a(n-1)-90*a(n-2)` with `a(0)=1, a(1)=24`
-/

namespace A025952.P10437461634339574888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 24] fun n a =>
  (3 ^ (n + 1) : ℤ) - (2 ^ (n + 1) : ℤ) + 19 * a (n - 1) - 90 * a (n - 2)

end

end A025952.P10437461634339574888

namespace A025952

/-- `3^(n+1)-2^(n+1)+19*a(n-1)-90*a(n-2)` -/
def P10437461634339574888.Spec : Prop :=
  ∀ n, P10437461634339574888.a n = A025952 n

/-- Found by the tactic `generating_function`. -/
theorem P10437461634339574888.correct : P10437461634339574888.Spec := by
  sequence_tactic Tactics.generating_function [A025952] [A025952.P10437461634339574888.a, A025952.P10502539619752610500.a] [] {numerator := [1], denominator := [1, -24, 191, -564, 540], expansion := "canonical", seeds := 2, shifts := [1, 2], features := ["zpow"]}

end A025952

/-! ## A025952.P12498091283359488506

`A016321(n)+3*a(n-1)` with `a(0)=1`
-/

namespace A025952.P12498091283359488506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016321 n + 3 * a (n - 1)

end

end A025952.P12498091283359488506

namespace A025952

/-- `A016321(n)+3*a(n-1)` -/
def P12498091283359488506.Spec : Prop :=
  ∀ n, P12498091283359488506.a n = A025952 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12498091283359488506.correct : P12498091283359488506.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025952] [A025952.P12498091283359488506.a, A025952.P10502539619752610500.a] [A016321, A016321.P9144890870131321632.a]

end A025952

/-! ## A025952.P16972757205198216138

`a(n-1)+A018090(n)+a(n-1)` with `a(0)=1`
-/

namespace A025952.P16972757205198216138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A018090 n + a (n - 1))

end

end A025952.P16972757205198216138

namespace A025952

/-- `a(n-1)+A018090(n)+a(n-1)` -/
def P16972757205198216138.Spec : Prop :=
  ∀ n, P16972757205198216138.a n = A025952 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16972757205198216138.correct : P16972757205198216138.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025952] [A025952.P16972757205198216138.a, A025952.P10502539619752610500.a] [A018090, A018090.P11496031157990514494.a]

end A025952

/-! ## A025952.P3787946863330491868

`Δ[A021049(n)-A021048(n)]`
-/

namespace A025952.P3787946863330491868
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021049 n - A021048 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025952.P3787946863330491868

namespace A025952

/-- `Δ[A021049(n)-A021048(n)]` -/
def P3787946863330491868.Spec : Prop :=
  ∀ n, P3787946863330491868.a n = A025952 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3787946863330491868.correct : P3787946863330491868.Spec := by
  sequence_tactic Tactics.common_recurrence [A025952] [A025952.P3787946863330491868.f1, A025952.P3787946863330491868.a, A025952.P10502539619752610500.a] [A021048, A021048.P10855668712314099658.a, A021049, A021049.P12472805449362523376.a] {expansion := "canonical", numerator := [1], denominator := [1, -24, 191, -564, 540], common := [1, -39, 616, -5094, 23989, -66111, 104634, -87156, 29160], part := [1, -39, 616, -5094, 23989, -66111, 104634, -87156, 29160], cofactor := [1, -15, 65, -105, 54], base := 8, partial_sum := 0, terms := [[[1], [1, -15, 65, -105, 54], [1, -24, 191, -564, 540], 0, 0, []], [[1], [1, -15, 65, -105, 54], [1, -24, 191, -564, 540], 1, 0, []], [[1], [1, -16, 71, -116, 60], [1, -23, 177, -513, 486], 0, 0, []], [[1], [1, -16, 71, -116, 60], [1, -23, 177, -513, 486], 1, 0, []]]}

end A025952

/-! ## A025952.P9634198146048130357

`2*A025949(n)-A025948(n)`
-/

namespace A025952.P9634198146048130357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025949 n - A025948 n

end

end A025952.P9634198146048130357

namespace A025952

/-- `2*A025949(n)-A025948(n)` -/
def P9634198146048130357.Spec : Prop :=
  ∀ n, P9634198146048130357.a n = A025952 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9634198146048130357.correct : P9634198146048130357.Spec := by
  sequence_tactic Tactics.common_recurrence [A025952] [A025952.P9634198146048130357.a, A025952.P10502539619752610500.a] [A025948, A025948.P8675465775709391496.a, A025949, A025949.P18230896524775221650.a] {expansion := "canonical", numerator := [1], denominator := [1, -24, 191, -564, 540], common := [1, -46, 882, -9140, 55601, -202422, 431100, -493128, 233280], part := [1, -46, 882, -9140, 55601, -202422, 431100, -493128, 233280], cofactor := [1, -22, 163, -462, 432], base := 8, partial_sum := 0, terms := [[[1], [1, -22, 163, -462, 432], [1, -24, 191, -564, 540], 0, 0, []], [[1], [1, -23, 176, -508, 480], [1, -23, 177, -513, 486], 0, 0, []]]}

end A025952

/-! ## A025952.P64997344975415544

`A016279(n+1)-Δ[A021048(n)]`
-/

namespace A025952.P64997344975415544
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021048 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016279 (n + 1) - (f1 (n + 1) - f1 n)

end

end A025952.P64997344975415544

namespace A025952

/-- `A016279(n+1)-Δ[A021048(n)]` -/
def P64997344975415544.Spec : Prop :=
  ∀ n, P64997344975415544.a n = A025952 n

/-- Found by the tactic `common_recurrence`. -/
theorem P64997344975415544.correct : P64997344975415544.Spec := by
  sequence_tactic Tactics.common_recurrence [A025952] [A025952.P64997344975415544.f1, A025952.P64997344975415544.a, A025952.P10502539619752610500.a] [A016279, A016279.P18218203448534516739.a, A021048, A021048.P10855668712314099658.a] {expansion := "canonical", numerator := [1], denominator := [1, -24, 191, -564, 540], common := [1, -39, 616, -5094, 23989, -66111, 104634, -87156, 29160], part := [1, -39, 616, -5094, 23989, -66111, 104634, -87156, 29160], cofactor := [1, -15, 65, -105, 54], base := 8, partial_sum := 0, terms := [[[1], [1, -15, 56, -60], [1, -24, 200, -690, 999, -486], 1, 0, []], [[1], [1, -15, 65, -105, 54], [1, -24, 191, -564, 540], 0, 0, []], [[1], [1, -15, 65, -105, 54], [1, -24, 191, -564, 540], 1, 0, []]]}

end A025952

/-! ## A025952.P8723680911708279727

`A016279(n+1)-A016278(n+1)`
-/

namespace A025952.P8723680911708279727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016279 (n + 1) - A016278 (n + 1)

end

end A025952.P8723680911708279727

namespace A025952

/-- `A016279(n+1)-A016278(n+1)` -/
def P8723680911708279727.Spec : Prop :=
  ∀ n, P8723680911708279727.a n = A025952 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8723680911708279727.correct : P8723680911708279727.Spec := by
  sequence_tactic Tactics.common_recurrence [A025952] [A025952.P8723680911708279727.a, A025952.P10502539619752610500.a] [A016278, A016278.P17667329446787708800.a, A016279, A016279.P18218203448534516739.a] {expansion := "canonical", numerator := [1], denominator := [1, -24, 191, -564, 540], common := [1, -24, 191, -564, 540], part := [1, -24, 191, -564, 540], cofactor := [1], base := 4, partial_sum := 0, terms := [[[1], [1, -14, 51, -54], [1, -10], 1, 0, []], [[1], [1, -15, 56, -60], [1, -9], 1, 0, []]]}

end A025952

/-! ## A025952.P9891760444926351697

`2*A025953(n)-A025955(n)`
-/

namespace A025952.P9891760444926351697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025953 n - A025955 n

end

end A025952.P9891760444926351697

namespace A025952

/-- `2*A025953(n)-A025955(n)` -/
def P9891760444926351697.Spec : Prop :=
  ∀ n, P9891760444926351697.a n = A025952 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9891760444926351697.correct : P9891760444926351697.Spec := by
  sequence_tactic Tactics.common_recurrence [A025952] [A025952.P9891760444926351697.a, A025952.P10502539619752610500.a] [A025953, A025953.P11023742091155807756.a, A025955, A025955.P11906350640523825742.a] {expansion := "canonical", numerator := [1], denominator := [1, -24, 191, -564, 540], common := [1, -49, 996, -10874, 69149, -260841, 571014, -667116, 320760], part := [1, -49, 996, -10874, 69149, -260841, 571014, -667116, 320760], cofactor := [1, -25, 205, -615, 594], base := 8, partial_sum := 0, terms := [[[1], [1, -25, 205, -615, 594], [1, -24, 191, -564, 540], 0, 0, []], [[1], [1, -26, 221, -676, 660], [1, -23, 177, -513, 486], 0, 0, []]]}

end A025952

/-!
# A025953: Expansion of g.f. 1/((1-2*x)*(1-3*x)*(1-9*x)*(1-11*x)).

The programs for A025953, the canonical program `A025953.P11023742091155807756` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025953 has offset 0).

The definition of A025953 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-25x+205x^2-615x^3+594x^4))` (program `A025953.P11023742091155807756`, by `A025953.P11023742091155807756.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025953.P11023742091155807756

`ogf(1/(1-25x+205x^2-615x^3+594x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025953

/-- `ogf(1/(1-25x+205x^2-615x^3+594x^4))` -/
def P11023742091155807756.Spec : Prop :=
  ∀ n, P11023742091155807756.a n = A025953 n

theorem P11023742091155807756.correct : P11023742091155807756.Spec := by
  intro n
  simp only [A025953]

end A025953

/-! ## A025953.P1185659471064173016

`3^(n+1)-2^(n+1)+20*a(n-1)-99*a(n-2)` with `a(0)=1, a(1)=25`
-/

namespace A025953.P1185659471064173016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 25] fun n a =>
  (3 ^ (n + 1) : ℤ) - (2 ^ (n + 1) : ℤ) + 20 * a (n - 1) - 99 * a (n - 2)

end

end A025953.P1185659471064173016

namespace A025953

/-- `3^(n+1)-2^(n+1)+20*a(n-1)-99*a(n-2)` -/
def P1185659471064173016.Spec : Prop :=
  ∀ n, P1185659471064173016.a n = A025953 n

/-- Found by the tactic `generating_function`. -/
theorem P1185659471064173016.correct : P1185659471064173016.Spec := by
  sequence_tactic Tactics.generating_function [A025953] [A025953.P1185659471064173016.a, A025953.P11023742091155807756.a] [] {numerator := [1], denominator := [1, -25, 205, -615, 594], expansion := "canonical", seeds := 2, shifts := [1, 2], features := ["zpow"]}

end A025953

/-! ## A025953.P12388548289509754722

`A016278(n)+11*a(n-1)` with `a(0)=1`
-/

namespace A025953.P12388548289509754722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016278 n + 11 * a (n - 1)

end

end A025953.P12388548289509754722

namespace A025953

/-- `A016278(n)+11*a(n-1)` -/
def P12388548289509754722.Spec : Prop :=
  ∀ n, P12388548289509754722.a n = A025953 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12388548289509754722.correct : P12388548289509754722.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025953] [A025953.P12388548289509754722.a, A025953.P11023742091155807756.a] [A016278, A016278.P17667329446787708800.a]

end A025953

/-! ## A025953.P1509535826170372169

`a(n-1)+A018091(n)+a(n-1)` with `a(0)=1`
-/

namespace A025953.P1509535826170372169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A018091 n + a (n - 1))

end

end A025953.P1509535826170372169

namespace A025953

/-- `a(n-1)+A018091(n)+a(n-1)` -/
def P1509535826170372169.Spec : Prop :=
  ∀ n, P1509535826170372169.a n = A025953 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1509535826170372169.correct : P1509535826170372169.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025953] [A025953.P1509535826170372169.a, A025953.P11023742091155807756.a] [A018091, A018091.P12651177346172551002.a]

end A025953

/-! ## A025953.P13303770915105422268

`2*A025946(n)-A025944(n)`
-/

namespace A025953.P13303770915105422268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025946 n - A025944 n

end

end A025953.P13303770915105422268

namespace A025953

/-- `2*A025946(n)-A025944(n)` -/
def P13303770915105422268.Spec : Prop :=
  ∀ n, P13303770915105422268.a n = A025953 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13303770915105422268.correct : P13303770915105422268.Spec := by
  sequence_tactic Tactics.common_recurrence [A025953] [A025953.P13303770915105422268.a, A025953.P11023742091155807756.a] [A025944, A025944.P1272182225050074504.a, A025946, A025946.P9825712097474966841.a] {expansion := "canonical", numerator := [1], denominator := [1, -25, 205, -615, 594], common := [1, -46, 879, -9056, 54707, -197814, 418761, -476604, 224532], part := [1, -46, 879, -9056, 54707, -197814, 418761, -476604, 224532], cofactor := [1, -21, 149, -411, 378], base := 8, partial_sum := 0, terms := [[[1], [1, -21, 149, -411, 378], [1, -25, 205, -615, 594], 0, 0, []], [[1], [1, -23, 173, -493, 462], [1, -23, 177, -513, 486], 0, 0, []]]}

end A025953

/-! ## A025953.P7416491878452890763

`A025935(n)+A025995(n)-A025944(n)`
-/

namespace A025953.P7416491878452890763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025935 n + (A025995 n - A025944 n)

end

end A025953.P7416491878452890763

namespace A025953

/-- `A025935(n)+A025995(n)-A025944(n)` -/
def P7416491878452890763.Spec : Prop :=
  ∀ n, P7416491878452890763.a n = A025953 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7416491878452890763.correct : P7416491878452890763.Spec := by
  sequence_tactic Tactics.common_recurrence [A025953] [A025953.P7416491878452890763.a, A025953.P11023742091155807756.a] [A025935, A025935.P573524739943700715.a, A025944, A025944.P1272182225050074504.a, A025995, A025995.P15709415879383879307.a] {expansion := "canonical", numerator := [1], denominator := [1, -25, 205, -615, 594], common := [1, -67, 1986, -34372, 386218, -2964846, 15936388, -60447136, 160720821, -292555287, 346670226, -240580692, 74095560], part := [1, -67, 1986, -34372, 386218, -2964846, 15936388, -60447136, 160720821, -292555287, 346670226, -240580692, 74095560], cofactor := [1, -42, 731, -6872, 38139, -128098, 254949, -275868, 124740], base := 12, partial_sum := 0, terms := [[[1], [1, -21, 141, -371, 330], [1, -46, 879, -9056, 54707, -197814, 418761, -476604, 224532], 0, 0, []], [[1], [1, -21, 149, -411, 378], [1, -46, 871, -8816, 52019, -183494, 379569, -423324, 196020], 0, 0, []], [[1], [1, -25, 213, -719, 770], [1, -42, 723, -6632, 35451, -113778, 215757, -222588, 96228], 0, 0, []]]}

end A025953

/-! ## A025953.P11365546880558093822

`(A025955(n)+A025952(n))/2`
-/

namespace A025953.P11365546880558093822
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A025955 n + A025952 n : ℚ) / 2

end

end A025953.P11365546880558093822

namespace A025953

/-- `(A025955(n)+A025952(n))/2` -/
def P11365546880558093822.Spec : Prop :=
  ∀ n, P11365546880558093822.a n = (A025953 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P11365546880558093822.correct : P11365546880558093822.Spec := by
  sequence_tactic Tactics.common_recurrence [A025953] [A025953.P11365546880558093822.a, A025953.P11023742091155807756.a] [A025952, A025952.P10502539619752610500.a, A025955, A025955.P11906350640523825742.a] {expansion := "canonical", numerator := [1], denominator := [1, -25, 205, -615, 594], common := [1, -49, 996, -10874, 69149, -260841, 571014, -667116, 320760], part := [1, -49, 996, -10874, 69149, -260841, 571014, -667116, 320760], cofactor := [1, -24, 191, -564, 540], base := 8, partial_sum := 0, terms := [[[1], [1, -24, 191, -564, 540], [1, -25, 205, -615, 594], 0, 0, []], [[1], [1, -26, 221, -676, 660], [1, -23, 177, -513, 486], 0, 0, []]]}

end A025953

/-! ## A025953.P14929724767709298628

`(A028000(n)+A025941(n))/2`
-/

namespace A025953.P14929724767709298628
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028000 n + A025941 n : ℚ) / 2

end

end A025953.P14929724767709298628

namespace A025953

/-- `(A028000(n)+A025941(n))/2` -/
def P14929724767709298628.Spec : Prop :=
  ∀ n, P14929724767709298628.a n = (A025953 n : ℚ)

end A025953

/-!
# A025954: Expansion of 1/((1-2*x)*(1-3*x)*(1-9*x)*(1-12*x)).

The programs for A025954, the canonical program `A025954.P2512566013097796662` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025954 has offset 0).

The definition of A025954 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-26x+219x^2-666x^3+648x^4))` (program `A025954.P2512566013097796662`, by `A025954.P2512566013097796662.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025954.P2512566013097796662

`ogf(1/(1-26x+219x^2-666x^3+648x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025954

/-- `ogf(1/(1-26x+219x^2-666x^3+648x^4))` -/
def P2512566013097796662.Spec : Prop :=
  ∀ n, P2512566013097796662.a n = A025954 n

theorem P2512566013097796662.correct : P2512566013097796662.Spec := by
  intro n
  simp only [A025954]

end A025954

/-! ## A025954.P1828921231372844443

`3^(n+1)-2^(n+1)+21*a(n-1)-108*a(n-2)` with `a(0)=1, a(1)=26`
-/

namespace A025954.P1828921231372844443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 26] fun n a =>
  (3 ^ (n + 1) : ℤ) - (2 ^ (n + 1) : ℤ) + 21 * a (n - 1) - 108 * a (n - 2)

end

end A025954.P1828921231372844443

namespace A025954

/-- `3^(n+1)-2^(n+1)+21*a(n-1)-108*a(n-2)` -/
def P1828921231372844443.Spec : Prop :=
  ∀ n, P1828921231372844443.a n = A025954 n

/-- Found by the tactic `generating_function`. -/
theorem P1828921231372844443.correct : P1828921231372844443.Spec := by
  sequence_tactic Tactics.generating_function [A025954] [A025954.P1828921231372844443.a, A025954.P2512566013097796662.a] [] {numerator := [1], denominator := [1, -26, 219, -666, 648], expansion := "canonical", seeds := 2, shifts := [1, 2], features := ["zpow"]}

end A025954

/-! ## A025954.P87577315951262828

`2*a(n-1)+3^n*∑[4^(n+1)-3^(n+1)]` with `a(0)=1`
-/

namespace A025954.P87577315951262828
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 ^ (n + 1) : ℤ) - (3 ^ (n + 1) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * a (n - 1) + (3 ^ n : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A025954.P87577315951262828

namespace A025954

/-- `2*a(n-1)+3^n*∑[4^(n+1)-3^(n+1)]` -/
def P87577315951262828.Spec : Prop :=
  ∀ n, P87577315951262828.a n = A025954 n

/-- Found by the tactic `generating_function`. -/
theorem P87577315951262828.correct : P87577315951262828.Spec := by
  sequence_tactic Tactics.generating_function [A025954] [A025954.P87577315951262828.f1, A025954.P87577315951262828.a, A025954.P2512566013097796662.a] [] {numerator := [1], denominator := [1, -26, 219, -666, 648], expansion := "canonical", seeds := 1, shifts := [1], features := ["zpow", "sum"]}

end A025954

/-! ## A025954.P7826298487049551890

`A018092(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A025954.P7826298487049551890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A018092 n + 2 * a (n - 1)

end

end A025954.P7826298487049551890

namespace A025954

/-- `A018092(n)+2*a(n-1)` -/
def P7826298487049551890.Spec : Prop :=
  ∀ n, P7826298487049551890.a n = A025954 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7826298487049551890.correct : P7826298487049551890.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025954] [A025954.P7826298487049551890.a, A025954.P2512566013097796662.a] [A018092, A018092.P6580497311117903619.a]

end A025954

/-! ## A025954.P9486701248583653242

`A016324(n)+3*a(n-1)` with `a(0)=1`
-/

namespace A025954.P9486701248583653242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016324 n + 3 * a (n - 1)

end

end A025954.P9486701248583653242

namespace A025954

/-- `A016324(n)+3*a(n-1)` -/
def P9486701248583653242.Spec : Prop :=
  ∀ n, P9486701248583653242.a n = A025954 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9486701248583653242.correct : P9486701248583653242.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025954] [A025954.P9486701248583653242.a, A025954.P2512566013097796662.a] [A016324, A016324.P13160395799458971181.a]

end A025954

/-! ## A025954.P287465099652936465

`2*A025942(n)-A025939(n)`
-/

namespace A025954.P287465099652936465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025942 n - A025939 n

end

end A025954.P287465099652936465

namespace A025954

/-- `2*A025942(n)-A025939(n)` -/
def P287465099652936465.Spec : Prop :=
  ∀ n, P287465099652936465.a n = A025954 n

/-- Found by the tactic `common_recurrence`. -/
theorem P287465099652936465.correct : P287465099652936465.Spec := by
  sequence_tactic Tactics.common_recurrence [A025954] [A025954.P287465099652936465.a, A025954.P2512566013097796662.a] [A025939, A025939.P14170853985063328595.a, A025942, A025942.P2671199277006489010.a] {expansion := "canonical", numerator := [1], denominator := [1, -26, 219, -666, 648], common := [1, -46, 874, -8916, 53217, -190134, 398196, -449064, 209952], part := [1, -46, 874, -8916, 53217, -190134, 398196, -449064, 209952], cofactor := [1, -20, 135, -360, 324], base := 8, partial_sum := 0, terms := [[[1], [1, -20, 135, -360, 324], [1, -26, 219, -666, 648], 0, 0, []], [[1], [1, -23, 168, -468, 432], [1, -23, 177, -513, 486], 0, 0, []]]}

end A025954

/-! ## A025954.P17162319412515384137

`2*(2*A016309(n)-A016281(n))-A025939(n)`
-/

namespace A025954.P17162319412515384137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (2 * A016309 n - A016281 n) - A025939 n

end

end A025954.P17162319412515384137

namespace A025954

/-- `2*(2*A016309(n)-A016281(n))-A025939(n)` -/
def P17162319412515384137.Spec : Prop :=
  ∀ n, P17162319412515384137.a n = A025954 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17162319412515384137.correct : P17162319412515384137.Spec := by
  sequence_tactic Tactics.common_recurrence [A025954] [A025954.P17162319412515384137.a, A025954.P2512566013097796662.a] [A016281, A016281.P8341315224939399382.a, A016309, A016309.P2741069688019761080.a, A025939, A025939.P14170853985063328595.a] {expansion := "canonical", numerator := [1], denominator := [1, -26, 219, -666, 648], common := [1, -46, 847, -7998, 41364, -116424, 165888, -93312], part := [1, -46, 847, -7998, 41364, -116424, 165888, -93312], cofactor := [1, -20, 108, -144], base := 7, partial_sum := 0, terms := [[[1], [1, -17, 66, -72], [1, -29, 288, -1116, 1296], 0, 0, []], [[1], [1, -20, 108, -144], [1, -26, 219, -666, 648], 0, 0, []], [[1], [1, -20, 135, -360, 324], [1, -26, 192, -288], 0, 0, []]]}

end A025954

/-!
# A025955: Expansion of 1/((1-2*x)*(1-3*x)*(1-10*x)*(1-11*x)).

The programs for A025955, the canonical program `A025955.P11906350640523825742` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025955 has offset 0).

The definition of A025955 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-26x+221x^2-676x^3+660x^4))` (program `A025955.P11906350640523825742`, by `A025955.P11906350640523825742.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025955.P11906350640523825742

`ogf(1/(1-26x+221x^2-676x^3+660x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025955

/-- `ogf(1/(1-26x+221x^2-676x^3+660x^4))` -/
def P11906350640523825742.Spec : Prop :=
  ∀ n, P11906350640523825742.a n = A025955 n

theorem P11906350640523825742.correct : P11906350640523825742.Spec := by
  intro n
  simp only [A025955]

end A025955

/-! ## A025955.P6657897226413708940

`3^(n+1)-2^(n+1)+21*a(n-1)-110*a(n-2)` with `a(0)=1, a(1)=26`
-/

namespace A025955.P6657897226413708940
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 26] fun n a =>
  (3 ^ (n + 1) : ℤ) - (2 ^ (n + 1) : ℤ) + 21 * a (n - 1) - 110 * a (n - 2)

end

end A025955.P6657897226413708940

namespace A025955

/-- `3^(n+1)-2^(n+1)+21*a(n-1)-110*a(n-2)` -/
def P6657897226413708940.Spec : Prop :=
  ∀ n, P6657897226413708940.a n = A025955 n

/-- Found by the tactic `generating_function`. -/
theorem P6657897226413708940.correct : P6657897226413708940.Spec := by
  sequence_tactic Tactics.generating_function [A025955] [A025955.P6657897226413708940.a, A025955.P11906350640523825742.a] [] {numerator := [1], denominator := [1, -26, 221, -676, 660], expansion := "canonical", seeds := 2, shifts := [1, 2], features := ["zpow"]}

end A025955

/-! ## A025955.P4108058792362657451

`A018206(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A025955.P4108058792362657451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A018206 n + 2 * a (n - 1)

end

end A025955.P4108058792362657451

namespace A025955

/-- `A018206(n)+2*a(n-1)` -/
def P4108058792362657451.Spec : Prop :=
  ∀ n, P4108058792362657451.a n = A025955 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4108058792362657451.correct : P4108058792362657451.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025955] [A025955.P4108058792362657451.a, A025955.P11906350640523825742.a] [A018206, A018206.P9504858380811336411.a]

end A025955

/-! ## A025955.P17437531413886821985

`Δ[A021054(n)-A021049(n)]`
-/

namespace A025955.P17437531413886821985
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021054 n - A021049 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025955.P17437531413886821985

namespace A025955

/-- `Δ[A021054(n)-A021049(n)]` -/
def P17437531413886821985.Spec : Prop :=
  ∀ n, P17437531413886821985.a n = A025955 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17437531413886821985.correct : P17437531413886821985.Spec := by
  sequence_tactic Tactics.common_recurrence [A025955] [A025955.P17437531413886821985.f1, A025955.P17437531413886821985.a, A025955.P11906350640523825742.a] [A021049, A021049.P12472805449362523376.a, A021054, A021054.P14000400931807523759.a] {expansion := "canonical", numerator := [1], denominator := [1, -26, 221, -676, 660], common := [1, -42, 708, -6174, 30243, -85752, 138536, -117120, 39600], part := [1, -42, 708, -6174, 30243, -85752, 138536, -117120, 39600], cofactor := [1, -16, 71, -116, 60], base := 8, partial_sum := 0, terms := [[[1], [1, -16, 71, -116, 60], [1, -26, 221, -676, 660], 0, 0, []], [[1], [1, -16, 71, -116, 60], [1, -26, 221, -676, 660], 1, 0, []], [[1], [1, -17, 77, -127, 66], [1, -25, 206, -620, 600], 0, 0, []], [[1], [1, -17, 77, -127, 66], [1, -25, 206, -620, 600], 1, 0, []]]}

end A025955

/-! ## A025955.P5296952712891910252

`2*A025953(n)-A025952(n)`
-/

namespace A025955.P5296952712891910252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025953 n - A025952 n

end

end A025955.P5296952712891910252

namespace A025955

/-- `2*A025953(n)-A025952(n)` -/
def P5296952712891910252.Spec : Prop :=
  ∀ n, P5296952712891910252.a n = A025955 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5296952712891910252.correct : P5296952712891910252.Spec := by
  sequence_tactic Tactics.common_recurrence [A025955] [A025955.P5296952712891910252.a, A025955.P11906350640523825742.a] [A025952, A025952.P10502539619752610500.a, A025953, A025953.P11023742091155807756.a] {expansion := "canonical", numerator := [1], denominator := [1, -26, 221, -676, 660], common := [1, -50, 1036, -11510, 74299, -283640, 626664, -737280, 356400], part := [1, -50, 1036, -11510, 74299, -283640, 626664, -737280, 356400], cofactor := [1, -24, 191, -564, 540], base := 8, partial_sum := 0, terms := [[[1], [1, -24, 191, -564, 540], [1, -26, 221, -676, 660], 0, 0, []], [[1], [1, -25, 205, -615, 594], [1, -25, 206, -620, 600], 0, 0, []]]}

end A025955

/-! ## A025955.P1984488856390832585

`Δ[A021054(n)]-A016279(n+1)`
-/

namespace A025955.P1984488856390832585
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021054 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A016279 (n + 1)

end

end A025955.P1984488856390832585

namespace A025955

/-- `Δ[A021054(n)]-A016279(n+1)` -/
def P1984488856390832585.Spec : Prop :=
  ∀ n, P1984488856390832585.a n = A025955 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1984488856390832585.correct : P1984488856390832585.Spec := by
  sequence_tactic Tactics.common_recurrence [A025955] [A025955.P1984488856390832585.f1, A025955.P1984488856390832585.a, A025955.P11906350640523825742.a] [A016279, A016279.P18218203448534516739.a, A021054, A021054.P14000400931807523759.a] {expansion := "canonical", numerator := [1], denominator := [1, -26, 221, -676, 660], common := [1, -43, 740, -6562, 32537, -93055, 151258, -128436, 43560], part := [1, -43, 740, -6562, 32537, -93055, 151258, -128436, 43560], cofactor := [1, -17, 77, -127, 66], base := 8, partial_sum := 0, terms := [[[1], [1, -15, 56, -60], [1, -28, 264, -974, 1463, -726], 1, 0, []], [[1], [1, -17, 77, -127, 66], [1, -26, 221, -676, 660], 0, 0, []], [[1], [1, -17, 77, -127, 66], [1, -26, 221, -676, 660], 1, 0, []]]}

end A025955

/-! ## A025955.P4764094538793430237

`A016280(n+1)-A016279(n+1)`
-/

namespace A025955.P4764094538793430237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016280 (n + 1) - A016279 (n + 1)

end

end A025955.P4764094538793430237

namespace A025955

/-- `A016280(n+1)-A016279(n+1)` -/
def P4764094538793430237.Spec : Prop :=
  ∀ n, P4764094538793430237.a n = A025955 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4764094538793430237.correct : P4764094538793430237.Spec := by
  sequence_tactic Tactics.common_recurrence [A025955] [A025955.P4764094538793430237.a, A025955.P11906350640523825742.a] [A016279, A016279.P18218203448534516739.a, A016280, A016280.P5252343045995162919.a] {expansion := "canonical", numerator := [1], denominator := [1, -26, 221, -676, 660], common := [1, -26, 221, -676, 660], part := [1, -26, 221, -676, 660], cofactor := [1], base := 4, partial_sum := 0, terms := [[[1], [1, -15, 56, -60], [1, -11], 1, 0, []], [[1], [1, -16, 61, -66], [1, -10], 1, 0, []]]}

end A025955

/-! ## A025955.P16145890575579552999

`Δ[A021054(n)-A016279(n)]-A016279(n)`
-/

namespace A025955.P16145890575579552999
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021054 n - A016279 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A016279 n

end

end A025955.P16145890575579552999

namespace A025955

/-- `Δ[A021054(n)-A016279(n)]-A016279(n)` -/
def P16145890575579552999.Spec : Prop :=
  ∀ n, P16145890575579552999.a n = A025955 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16145890575579552999.correct : P16145890575579552999.Spec := by
  sequence_tactic Tactics.common_recurrence [A025955] [A025955.P16145890575579552999.f1, A025955.P16145890575579552999.a, A025955.P11906350640523825742.a] [A016279, A016279.P18218203448534516739.a, A021054, A021054.P14000400931807523759.a] {expansion := "canonical", numerator := [1], denominator := [1, -26, 221, -676, 660], common := [1, -43, 740, -6562, 32537, -93055, 151258, -128436, 43560], part := [1, -43, 740, -6562, 32537, -93055, 151258, -128436, 43560], cofactor := [1, -17, 77, -127, 66], base := 8, partial_sum := 0, terms := [[[1], [1, -15, 56, -60], [1, -28, 264, -974, 1463, -726], 0, 0, []], [[1], [1, -15, 56, -60], [1, -28, 264, -974, 1463, -726], 1, 0, []], [[1], [1, -17, 77, -127, 66], [1, -26, 221, -676, 660], 0, 0, []], [[1], [1, -17, 77, -127, 66], [1, -26, 221, -676, 660], 1, 0, []]]}

end A025955

/-! ## A025955.P9604685338203163876

`2*A025956(n)-A025957(n)`
-/

namespace A025955.P9604685338203163876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025956 n - A025957 n

end

end A025955.P9604685338203163876

namespace A025955

/-- `2*A025956(n)-A025957(n)` -/
def P9604685338203163876.Spec : Prop :=
  ∀ n, P9604685338203163876.a n = A025955 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9604685338203163876.correct : P9604685338203163876.Spec := by
  sequence_tactic Tactics.common_recurrence [A025955] [A025955.P9604685338203163876.a, A025955.P11906350640523825742.a] [A025956, A025956.P7500854821474123254.a, A025957, A025957.P18283095669070996765.a] {expansion := "canonical", numerator := [1], denominator := [1, -26, 221, -676, 660], common := [1, -53, 1159, -13511, 90820, -357848, 809712, -969840, 475200], part := [1, -53, 1159, -13511, 90820, -357848, 809712, -969840, 475200], cofactor := [1, -27, 236, -732, 720], base := 8, partial_sum := 0, terms := [[[1], [1, -27, 236, -732, 720], [1, -26, 221, -676, 660], 0, 0, []], [[1], [1, -28, 253, -798, 792], [1, -25, 206, -620, 600], 0, 0, []]]}

end A025955

/-!
# A025956: Expansion of 1/((1-2*x)*(1-3*x)*(1-10*x)*(1-12*x)).

The programs for A025956, the canonical program `A025956.P7500854821474123254` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025956 has offset 0).

The definition of A025956 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-27x+236x^2-732x^3+720x^4))` (program `A025956.P7500854821474123254`, by `A025956.P7500854821474123254.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025956.P7500854821474123254

`ogf(1/(1-27x+236x^2-732x^3+720x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025956

/-- `ogf(1/(1-27x+236x^2-732x^3+720x^4))` -/
def P7500854821474123254.Spec : Prop :=
  ∀ n, P7500854821474123254.a n = A025956 n

theorem P7500854821474123254.correct : P7500854821474123254.Spec := by
  intro n
  simp only [A025956]

end A025956

/-! ## A025956.P9298458522915286962

`3^(n+1)-2^(n+1)+22*a(n-1)-120*a(n-2)` with `a(0)=1, a(1)=27`
-/

namespace A025956.P9298458522915286962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 27] fun n a =>
  (3 ^ (n + 1) : ℤ) - (2 ^ (n + 1) : ℤ) + 22 * a (n - 1) - 120 * a (n - 2)

end

end A025956.P9298458522915286962

namespace A025956

/-- `3^(n+1)-2^(n+1)+22*a(n-1)-120*a(n-2)` -/
def P9298458522915286962.Spec : Prop :=
  ∀ n, P9298458522915286962.a n = A025956 n

/-- Found by the tactic `generating_function`. -/
theorem P9298458522915286962.correct : P9298458522915286962.Spec := by
  sequence_tactic Tactics.generating_function [A025956] [A025956.P9298458522915286962.a, A025956.P7500854821474123254.a] [] {numerator := [1], denominator := [1, -27, 236, -732, 720], expansion := "canonical", seeds := 2, shifts := [1, 2], features := ["zpow"]}

end A025956

/-! ## A025956.P17886759741601384963

`A018207(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A025956.P17886759741601384963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A018207 n + 2 * a (n - 1)

end

end A025956.P17886759741601384963

namespace A025956

/-- `A018207(n)+2*a(n-1)` -/
def P17886759741601384963.Spec : Prop :=
  ∀ n, P17886759741601384963.a n = A025956 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17886759741601384963.correct : P17886759741601384963.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025956] [A025956.P17886759741601384963.a, A025956.P7500854821474123254.a] [A018207, A018207.P9094921918741007700.a]

end A025956

/-! ## A025956.P6629722299177592265

`A016326(n)+3*a(n-1)` with `a(0)=1`
-/

namespace A025956.P6629722299177592265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016326 n + 3 * a (n - 1)

end

end A025956.P6629722299177592265

namespace A025956

/-- `A016326(n)+3*a(n-1)` -/
def P6629722299177592265.Spec : Prop :=
  ∀ n, P6629722299177592265.a n = A025956 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6629722299177592265.correct : P6629722299177592265.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025956] [A025956.P6629722299177592265.a, A025956.P7500854821474123254.a] [A016326, A016326.P8213885468996060004.a]

end A025956

/-! ## A025956.P14690664788514764193

`2*A025951(n)-A025949(n)`
-/

namespace A025956.P14690664788514764193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025951 n - A025949 n

end

end A025956.P14690664788514764193

namespace A025956

/-- `2*A025951(n)-A025949(n)` -/
def P14690664788514764193.Spec : Prop :=
  ∀ n, P14690664788514764193.a n = A025956 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14690664788514764193.correct : P14690664788514764193.Spec := by
  sequence_tactic Tactics.common_recurrence [A025956] [A025956.P14690664788514764193.a, A025956.P7500854821474123254.a] [A025949, A025949.P18230896524775221650.a, A025951, A025951.P11118706094859269066.a] {expansion := "canonical", numerator := [1], denominator := [1, -27, 236, -732, 720], common := [1, -50, 1033, -11420, 73288, -278240, 611856, -717120, 345600], part := [1, -50, 1033, -11420, 73288, -278240, 611856, -717120, 345600], cofactor := [1, -23, 176, -508, 480], base := 8, partial_sum := 0, terms := [[[1], [1, -23, 176, -508, 480], [1, -27, 236, -732, 720], 0, 0, []], [[1], [1, -25, 202, -600, 576], [1, -25, 206, -620, 600], 0, 0, []]]}

end A025956

/-! ## A025956.P5400337154182585607

`(A025957(n)+A025955(n))/2`
-/

namespace A025956.P5400337154182585607
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A025957 n + A025955 n : ℚ) / 2

end

end A025956.P5400337154182585607

namespace A025956

/-- `(A025957(n)+A025955(n))/2` -/
def P5400337154182585607.Spec : Prop :=
  ∀ n, P5400337154182585607.a n = (A025956 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P5400337154182585607.correct : P5400337154182585607.Spec := by
  sequence_tactic Tactics.common_recurrence [A025956] [A025956.P5400337154182585607.a, A025956.P7500854821474123254.a] [A025955, A025955.P11906350640523825742.a, A025957, A025957.P18283095669070996765.a] {expansion := "canonical", numerator := [1], denominator := [1, -27, 236, -732, 720], common := [1, -53, 1159, -13511, 90820, -357848, 809712, -969840, 475200], part := [1, -53, 1159, -13511, 90820, -357848, 809712, -969840, 475200], cofactor := [1, -26, 221, -676, 660], base := 8, partial_sum := 0, terms := [[[1], [1, -26, 221, -676, 660], [1, -27, 236, -732, 720], 0, 0, []], [[1], [1, -28, 253, -798, 792], [1, -25, 206, -620, 600], 0, 0, []]]}

end A025956

/-! ## A025956.P7964478180997195040

`A025934(n)+A026241(n)-A025936(n)`
-/

namespace A025956.P7964478180997195040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025934 n + (A026241 n - A025936 n)

end

end A025956.P7964478180997195040

namespace A025956

/-- `A025934(n)+A026241(n)-A025936(n)` -/
def P7964478180997195040.Spec : Prop :=
  ∀ n, P7964478180997195040.a n = A025956 n

end A025956

/-!
# A025957: Expansion of 1/((1-2*x)*(1-3*x)*(1-11*x)*(1-12*x)).

The programs for A025957, the canonical program `A025957.P18283095669070996765` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025957 has offset 0).

The definition of A025957 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-28x+253x^2-798x^3+792x^4))` (program `A025957.P18283095669070996765`, by `A025957.P18283095669070996765.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025957.P12170874232360999063

`3^(n+1)-2^(n+1)+23*a(n-1)-132*a(n-2)` with `a(0)=1, a(1)=28`
-/

namespace A025957.P12170874232360999063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 28] fun n a =>
  (3 ^ (n + 1) : ℤ) - (2 ^ (n + 1) : ℤ) + 23 * a (n - 1) - 132 * a (n - 2)

end

end A025957.P12170874232360999063

namespace A025957

/-- `3^(n+1)-2^(n+1)+23*a(n-1)-132*a(n-2)` -/
def P12170874232360999063.Spec : Prop :=
  ∀ n, P12170874232360999063.a n = A025957 n

/-- Found by the tactic `generating_function`. -/
theorem P12170874232360999063.correct : P12170874232360999063.Spec := by
  sequence_tactic Tactics.generating_function [A025957] [A025957.P12170874232360999063.a, A025957.P18283095669070996765.a] [] {numerator := [1], denominator := [1, -28, 253, -798, 792], expansion := "canonical", seeds := 2, shifts := [1, 2], features := ["zpow"]}

end A025957

/-! ## A025957.P18283095669070996765

`ogf(1/(1-28x+253x^2-798x^3+792x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025957

/-- `ogf(1/(1-28x+253x^2-798x^3+792x^4))` -/
def P18283095669070996765.Spec : Prop :=
  ∀ n, P18283095669070996765.a n = A025957 n

theorem P18283095669070996765.correct : P18283095669070996765.Spec := by
  intro n
  simp only [A025957]

end A025957

/-! ## A025957.P6509830876430019975

`A018208(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A025957.P6509830876430019975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A018208 n + 2 * a (n - 1)

end

end A025957.P6509830876430019975

namespace A025957

/-- `A018208(n)+2*a(n-1)` -/
def P6509830876430019975.Spec : Prop :=
  ∀ n, P6509830876430019975.a n = A025957 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6509830876430019975.correct : P6509830876430019975.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025957] [A025957.P6509830876430019975.a, A025957.P18283095669070996765.a] [A018208, A018208.P13233475436891353149.a]

end A025957

/-! ## A025957.P7618107881587093194

`A016633(n)+3*a(n-1)` with `a(0)=1`
-/

namespace A025957.P7618107881587093194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016633 n + 3 * a (n - 1)

end

end A025957.P7618107881587093194

namespace A025957

/-- `A016633(n)+3*a(n-1)` -/
def P7618107881587093194.Spec : Prop :=
  ∀ n, P7618107881587093194.a n = A025957 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7618107881587093194.correct : P7618107881587093194.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025957] [A025957.P7618107881587093194.a, A025957.P18283095669070996765.a] [A016633, A016633.P13745256763483574386.a]

end A025957

/-! ## A025957.P2214037956769580379

`Δ[A021064(n)-A021054(n)]`
-/

namespace A025957.P2214037956769580379
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021064 n - A021054 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025957.P2214037956769580379

namespace A025957

/-- `Δ[A021064(n)-A021054(n)]` -/
def P2214037956769580379.Spec : Prop :=
  ∀ n, P2214037956769580379.a n = A025957 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2214037956769580379.correct : P2214037956769580379.Spec := by
  sequence_tactic Tactics.common_recurrence [A025957] [A025957.P2214037956769580379.f1, A025957.P2214037956769580379.a, A025957.P18283095669070996765.a] [A021054, A021054.P14000400931807523759.a, A021064, A021064.P6258380572035032374.a] {expansion := "canonical", numerator := [1], denominator := [1, -28, 253, -798, 792], common := [1, -45, 806, -7382, 37461, -108889, 179028, -153252, 52272], part := [1, -45, 806, -7382, 37461, -108889, 179028, -153252, 52272], cofactor := [1, -17, 77, -127, 66], base := 8, partial_sum := 0, terms := [[[1], [1, -17, 77, -127, 66], [1, -28, 253, -798, 792], 0, 0, []], [[1], [1, -17, 77, -127, 66], [1, -28, 253, -798, 792], 1, 0, []], [[1], [1, -18, 83, -138, 72], [1, -27, 237, -737, 726], 0, 0, []], [[1], [1, -18, 83, -138, 72], [1, -27, 237, -737, 726], 1, 0, []]]}

end A025957

/-! ## A025957.P14567352848568100975

`2*A021734(n)-A021334(n)`
-/

namespace A025957.P14567352848568100975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021734 n - A021334 n

end

end A025957.P14567352848568100975

namespace A025957

/-- `2*A021734(n)-A021334(n)` -/
def P14567352848568100975.Spec : Prop :=
  ∀ n, P14567352848568100975.a n = A025957 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14567352848568100975.correct : P14567352848568100975.Spec := by
  sequence_tactic Tactics.common_recurrence [A025957] [A025957.P14567352848568100975.a, A025957.P18283095669070996765.a] [A021334, A021334.P6469325585543703025.a, A021734, A021734.P15756033699709224956.a] {expansion := "canonical", numerator := [1], denominator := [1, -28, 253, -798, 792], common := [1, -54, 1184, -13502, 85539, -301804, 580284, -560736, 209088], part := [1, -54, 1184, -13502, 85539, -301804, 580284, -560736, 209088], cofactor := [1, -26, 203, -442, 264], base := 8, partial_sum := 0, terms := [[[1], [1, -26, 203, -442, 264], [1, -28, 253, -798, 792], 0, 0, []], [[1], [1, -27, 227, -597, 396], [1, -27, 228, -620, 528], 0, 0, []]]}

end A025957

/-! ## A025957.P11554158691407276682

`2*A025956(n)-A025955(n)`
-/

namespace A025957.P11554158691407276682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025956 n - A025955 n

end

end A025957.P11554158691407276682

namespace A025957

/-- `2*A025956(n)-A025955(n)` -/
def P11554158691407276682.Spec : Prop :=
  ∀ n, P11554158691407276682.a n = A025957 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11554158691407276682.correct : P11554158691407276682.Spec := by
  sequence_tactic Tactics.common_recurrence [A025957] [A025957.P11554158691407276682.a, A025957.P18283095669070996765.a] [A025955, A025955.P11906350640523825742.a, A025956, A025956.P7500854821474123254.a] {expansion := "canonical", numerator := [1], denominator := [1, -28, 253, -798, 792], common := [1, -54, 1202, -14240, 97041, -386458, 881460, -1062072, 522720], part := [1, -54, 1202, -14240, 97041, -386458, 881460, -1062072, 522720], cofactor := [1, -26, 221, -676, 660], base := 8, partial_sum := 0, terms := [[[1], [1, -26, 221, -676, 660], [1, -28, 253, -798, 792], 0, 0, []], [[1], [1, -27, 236, -732, 720], [1, -27, 237, -737, 726], 0, 0, []]]}

end A025957

/-! ## A025957.P9968382293464051140

`A016281(n+1)-A016280(n+1)`
-/

namespace A025957.P9968382293464051140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016281 (n + 1) - A016280 (n + 1)

end

end A025957.P9968382293464051140

namespace A025957

/-- `A016281(n+1)-A016280(n+1)` -/
def P9968382293464051140.Spec : Prop :=
  ∀ n, P9968382293464051140.a n = A025957 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9968382293464051140.correct : P9968382293464051140.Spec := by
  sequence_tactic Tactics.common_recurrence [A025957] [A025957.P9968382293464051140.a, A025957.P18283095669070996765.a] [A016280, A016280.P5252343045995162919.a, A016281, A016281.P8341315224939399382.a] {expansion := "canonical", numerator := [1], denominator := [1, -28, 253, -798, 792], common := [1, -28, 253, -798, 792], part := [1, -28, 253, -798, 792], cofactor := [1], base := 4, partial_sum := 0, terms := [[[1], [1, -16, 61, -66], [1, -12], 1, 0, []], [[1], [1, -17, 66, -72], [1, -11], 1, 0, []]]}

end A025957

/-! ## A025957.P17962625031134375177

`Δ[A021734(n)-A021334(n)]`
-/

namespace A025957.P17962625031134375177
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021734 n - A021334 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025957.P17962625031134375177

namespace A025957

/-- `Δ[A021734(n)-A021334(n)]` -/
def P17962625031134375177.Spec : Prop :=
  ∀ n, P17962625031134375177.a n = A025957 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17962625031134375177.correct : P17962625031134375177.Spec := by
  sequence_tactic Tactics.common_recurrence [A025957] [A025957.P17962625031134375177.f1, A025957.P17962625031134375177.a, A025957.P18283095669070996765.a] [A021334, A021334.P6469325585543703025.a, A021734, A021734.P15756033699709224956.a] {expansion := "canonical", numerator := [1], denominator := [1, -28, 253, -798, 792], common := [1, -54, 1184, -13502, 85539, -301804, 580284, -560736, 209088], part := [1, -54, 1184, -13502, 85539, -301804, 580284, -560736, 209088], cofactor := [1, -26, 203, -442, 264], base := 8, partial_sum := 0, terms := [[[1], [1, -26, 203, -442, 264], [1, -28, 253, -798, 792], 0, 0, []], [[1], [1, -26, 203, -442, 264], [1, -28, 253, -798, 792], 1, 0, []], [[1], [1, -27, 227, -597, 396], [1, -27, 228, -620, 528], 0, 0, []], [[1], [1, -27, 227, -597, 396], [1, -27, 228, -620, 528], 1, 0, []]]}

end A025957

/-!
# A025958: Expansion of 1/((1-2*x)*(1-4*x)*(1-5*x)*(1-6*x)).

The programs for A025958, the canonical program `A025958.P13277487891375874936` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025958 has offset 0).

The definition of A025958 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-17x+104x^2-268x^3+240x^4))` (program `A025958.P13277487891375874936`, by `A025958.P13277487891375874936.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025958.P356461763715047819

`(4^(n+1)-2^(n+1))/2+11*a(n-1)-30*a(n-2)` with `a(0)=1, a(1)=17`
-/

namespace A025958.P356461763715047819
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 17] fun n a =>
  ((4 ^ (n + 1) : ℤ) - (2 ^ (n + 1) : ℤ) : ℚ) / 2 + 11 * a (n - 1) - 30 * a (n - 2)

end

end A025958.P356461763715047819

namespace A025958

/-- `(4^(n+1)-2^(n+1))/2+11*a(n-1)-30*a(n-2)` -/
def P356461763715047819.Spec : Prop :=
  ∀ n, P356461763715047819.a n = (A025958 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P356461763715047819.correct : P356461763715047819.Spec := by
  sequence_tactic Tactics.generating_function [A025958] [A025958.P356461763715047819.a, A025958.P13277487891375874936.a] [] {numerator := [1], denominator := [1, -17, 104, -268, 240], expansion := "canonical", seeds := 2, shifts := [1, 2], features := ["zpow"]}

end A025958

/-! ## A025958.P13277487891375874936

`ogf(1/(1-17x+104x^2-268x^3+240x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025958

/-- `ogf(1/(1-17x+104x^2-268x^3+240x^4))` -/
def P13277487891375874936.Spec : Prop :=
  ∀ n, P13277487891375874936.a n = A025958 n

theorem P13277487891375874936.correct : P13277487891375874936.Spec := by
  intro n
  simp only [A025958]

end A025958

/-! ## A025958.P8376747636657346538

`A016103(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A025958.P8376747636657346538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016103 n + 2 * a (n - 1)

end

end A025958.P8376747636657346538

namespace A025958

/-- `A016103(n)+2*a(n-1)` -/
def P8376747636657346538.Spec : Prop :=
  ∀ n, P8376747636657346538.a n = A025958 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8376747636657346538.correct : P8376747636657346538.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025958] [A025958.P8376747636657346538.a, A025958.P13277487891375874936.a] [A016103, A016103.P5976294777569307564.a]

end A025958

/-! ## A025958.P434948561458227844

`A016295(n)+4*a(n-1)` with `a(0)=1`
-/

namespace A025958.P434948561458227844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016295 n + 4 * a (n - 1)

end

end A025958.P434948561458227844

namespace A025958

/-- `A016295(n)+4*a(n-1)` -/
def P434948561458227844.Spec : Prop :=
  ∀ n, P434948561458227844.a n = A025958 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P434948561458227844.correct : P434948561458227844.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025958] [A025958.P434948561458227844.a, A025958.P13277487891375874936.a] [A016295, A016295.P3620322207642147741.a]

end A025958

/-! ## A025958.P9040417360297295343

`Δ[A021076(n)-A021074(n)]`
-/

namespace A025958.P9040417360297295343
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021076 n - A021074 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025958.P9040417360297295343

namespace A025958

/-- `Δ[A021076(n)-A021074(n)]` -/
def P9040417360297295343.Spec : Prop :=
  ∀ n, P9040417360297295343.a n = A025958 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9040417360297295343.correct : P9040417360297295343.Spec := by
  sequence_tactic Tactics.common_recurrence [A025958] [A025958.P9040417360297295343.f1, A025958.P9040417360297295343.a, A025958.P13277487891375874936.a] [A021074, A021074.P7040385720536305455.a, A021076, A021076.P3940765071836404375.a] {expansion := "canonical", numerator := [1], denominator := [1, -17, 104, -268, 240], common := [1, -29, 357, -2427, 9918, -24804, 36824, -29440, 9600], part := [1, -29, 357, -2427, 9918, -24804, 36824, -29440, 9600], cofactor := [1, -12, 49, -78, 40], base := 8, partial_sum := 0, terms := [[[1], [1, -12, 49, -78, 40], [1, -17, 104, -268, 240], 0, 0, []], [[1], [1, -12, 49, -78, 40], [1, -17, 104, -268, 240], 1, 0, []], [[1], [1, -13, 56, -92, 48], [1, -16, 93, -230, 200], 0, 0, []], [[1], [1, -13, 56, -92, 48], [1, -16, 93, -230, 200], 1, 0, []]]}

end A025958

/-! ## A025958.P9983426957634422340

`Δ[A021114(n)-A021076(n)]`
-/

namespace A025958.P9983426957634422340
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021114 n - A021076 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025958.P9983426957634422340

namespace A025958

/-- `Δ[A021114(n)-A021076(n)]` -/
def P9983426957634422340.Spec : Prop :=
  ∀ n, P9983426957634422340.a n = A025958 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9983426957634422340.correct : P9983426957634422340.Spec := by
  sequence_tactic Tactics.common_recurrence [A025958] [A025958.P9983426957634422340.f1, A025958.P9983426957634422340.a, A025958.P13277487891375874936.a] [A021076, A021076.P3940765071836404375.a, A021114, A021114.P3316533125534690387.a] {expansion := "canonical", numerator := [1], denominator := [1, -17, 104, -268, 240], common := [1, -30, 381, -2664, 11160, -28512, 43088, -34944, 11520], part := [1, -30, 381, -2664, 11160, -28512, 43088, -34944, 11520], cofactor := [1, -13, 56, -92, 48], base := 8, partial_sum := 0, terms := [[[1], [1, -13, 56, -92, 48], [1, -17, 104, -268, 240], 0, 0, []], [[1], [1, -13, 56, -92, 48], [1, -17, 104, -268, 240], 1, 0, []], [[1], [1, -14, 65, -112, 60], [1, -16, 92, -224, 192], 0, 0, []], [[1], [1, -14, 65, -112, 60], [1, -16, 92, -224, 192], 1, 0, []]]}

end A025958

/-! ## A025958.P11591935864649951427

`Δ[(A021114(n)-A021074(n))/2]`
-/

namespace A025958.P11591935864649951427
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A021114 n - A021074 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025958.P11591935864649951427

namespace A025958

/-- `Δ[(A021114(n)-A021074(n))/2]` -/
def P11591935864649951427.Spec : Prop :=
  ∀ n, P11591935864649951427.a n = (A025958 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P11591935864649951427.correct : P11591935864649951427.Spec := by
  sequence_tactic Tactics.common_recurrence [A025958] [A025958.P11591935864649951427.f1, A025958.P11591935864649951427.a, A025958.P13277487891375874936.a] [A021074, A021074.P7040385720536305455.a, A021114, A021114.P3316533125534690387.a] {expansion := "canonical", numerator := [1], denominator := [1, -17, 104, -268, 240], common := [1, -29, 357, -2427, 9918, -24804, 36824, -29440, 9600], part := [1, -29, 357, -2427, 9918, -24804, 36824, -29440, 9600], cofactor := [1, -12, 49, -78, 40], base := 8, partial_sum := 0, terms := [[[1], [1, -12, 49, -78, 40], [1, -17, 104, -268, 240], 0, 0, []], [[1], [1, -12, 49, -78, 40], [1, -17, 104, -268, 240], 1, 0, []], [[1], [1, -14, 65, -112, 60], [1, -15, 82, -192, 160], 0, 0, []], [[1], [1, -14, 65, -112, 60], [1, -15, 82, -192, 160], 1, 0, []]]}

end A025958

/-! ## A025958.P1966712999551156478

`(A016295(n+1)-A016282(n+1))/2`
-/

namespace A025958.P1966712999551156478
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016295 (n + 1) - A016282 (n + 1) : ℚ) / 2

end

end A025958.P1966712999551156478

namespace A025958

/-- `(A016295(n+1)-A016282(n+1))/2` -/
def P1966712999551156478.Spec : Prop :=
  ∀ n, P1966712999551156478.a n = (A025958 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P1966712999551156478.correct : P1966712999551156478.Spec := by
  sequence_tactic Tactics.common_recurrence [A025958] [A025958.P1966712999551156478.a, A025958.P13277487891375874936.a] [A016282, A016282.P13695704468692177965.a, A016295, A016295.P3620322207642147741.a] {expansion := "canonical", numerator := [1], denominator := [1, -17, 104, -268, 240], common := [1, -17, 104, -268, 240], part := [1, -17, 104, -268, 240], cofactor := [1], base := 4, partial_sum := 0, terms := [[[1], [1, -11, 38, -40], [1, -6], 1, 0, []], [[1], [1, -13, 52, -60], [1, -4], 1, 0, []]]}

end A025958

/-! ## A025958.P15410965952710491434

`∑[A016103(n)/A000079(n)]*A000079(n)`
-/

namespace A025958.P15410965952710491434
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016103 n : ℚ) / (A000079 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * (A000079 n : ℚ)

end

end A025958.P15410965952710491434

namespace A025958

/-- `∑[A016103(n)/A000079(n)]*A000079(n)` -/
def P15410965952710491434.Spec : Prop :=
  ∀ n, P15410965952710491434.a n = (A025958 n : ℚ)

end A025958

/-! ## A025958.P17427419674760856318

`2*A025959(n)-A025965(n)`
-/

namespace A025958.P17427419674760856318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025959 n - A025965 n

end

end A025958.P17427419674760856318

namespace A025958

/-- `2*A025959(n)-A025965(n)` -/
def P17427419674760856318.Spec : Prop :=
  ∀ n, P17427419674760856318.a n = A025958 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17427419674760856318.correct : P17427419674760856318.Spec := by
  sequence_tactic Tactics.common_recurrence [A025958] [A025958.P17427419674760856318.a, A025958.P13277487891375874936.a] [A025959, A025959.P5075423728799466021.a, A025965, A025965.P5113574865928377612.a] {expansion := "canonical", numerator := [1], denominator := [1, -17, 104, -268, 240], common := [1, -35, 525, -4401, 22506, -71724, 138728, -148480, 67200], part := [1, -35, 525, -4401, 22506, -71724, 138728, -148480, 67200], cofactor := [1, -18, 115, -306, 280], base := 8, partial_sum := 0, terms := [[[1], [1, -18, 115, -306, 280], [1, -17, 104, -268, 240], 0, 0, []], [[1], [1, -19, 128, -356, 336], [1, -16, 93, -230, 200], 0, 0, []]]}

end A025958

/-! ## A025958.P16083416933020877731

`2*A025960(n)-A025987(n)`
-/

namespace A025958.P16083416933020877731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025960 n - A025987 n

end

end A025958.P16083416933020877731

namespace A025958

/-- `2*A025960(n)-A025987(n)` -/
def P16083416933020877731.Spec : Prop :=
  ∀ n, P16083416933020877731.a n = A025958 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16083416933020877731.correct : P16083416933020877731.Spec := by
  sequence_tactic Tactics.common_recurrence [A025958] [A025958.P16083416933020877731.a, A025958.P13277487891375874936.a] [A025960, A025960.P3532011996270707064.a, A025987, A025987.P5637967950194534393.a] {expansion := "canonical", numerator := [1], denominator := [1, -17, 104, -268, 240], common := [1, -36, 553, -4730, 24604, -79544, 155712, -168320, 76800], part := [1, -36, 553, -4730, 24604, -79544, 155712, -168320, 76800], cofactor := [1, -19, 126, -344, 320], base := 8, partial_sum := 0, terms := [[[1], [1, -19, 126, -344, 320], [1, -17, 104, -268, 240], 0, 0, []], [[1], [1, -21, 156, -476, 480], [1, -15, 82, -192, 160], 0, 0, []]]}

end A025958

/-!
# A025959: Expansion of 1/((1-2*x)*(1-4*x)*(1-5*x)*(1-7*x)).

The programs for A025959, the canonical program `A025959.P5075423728799466021` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025959 has offset 0).

The definition of A025959 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-18x+115x^2-306x^3+280x^4))` (program `A025959.P5075423728799466021`, by `A025959.P5075423728799466021.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025959.P5075423728799466021

`ogf(1/(1-18x+115x^2-306x^3+280x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025959

/-- `ogf(1/(1-18x+115x^2-306x^3+280x^4))` -/
def P5075423728799466021.Spec : Prop :=
  ∀ n, P5075423728799466021.a n = A025959 n

theorem P5075423728799466021.correct : P5075423728799466021.Spec := by
  intro n
  simp only [A025959]

end A025959

/-! ## A025959.P1313783626749430714

`(4^(n+1)-2^(n+1))/2+12*a(n-1)-35*a(n-2)` with `a(0)=1, a(1)=18`
-/

namespace A025959.P1313783626749430714
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 18] fun n a =>
  ((4 ^ (n + 1) : ℤ) - (2 ^ (n + 1) : ℤ) : ℚ) / 2 + 12 * a (n - 1) - 35 * a (n - 2)

end

end A025959.P1313783626749430714

namespace A025959

/-- `(4^(n+1)-2^(n+1))/2+12*a(n-1)-35*a(n-2)` -/
def P1313783626749430714.Spec : Prop :=
  ∀ n, P1313783626749430714.a n = (A025959 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P1313783626749430714.correct : P1313783626749430714.Spec := by
  sequence_tactic Tactics.generating_function [A025959] [A025959.P1313783626749430714.a, A025959.P5075423728799466021.a] [] {numerator := [1], denominator := [1, -18, 115, -306, 280], expansion := "canonical", seeds := 2, shifts := [1, 2], features := ["zpow"]}

end A025959

/-! ## A025959.P13652877075368662069

`A016296(n)+4*a(n-1)` with `a(0)=1`
-/

namespace A025959.P13652877075368662069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016296 n + 4 * a (n - 1)

end

end A025959.P13652877075368662069

namespace A025959

/-- `A016296(n)+4*a(n-1)` -/
def P13652877075368662069.Spec : Prop :=
  ∀ n, P13652877075368662069.a n = A025959 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13652877075368662069.correct : P13652877075368662069.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025959] [A025959.P13652877075368662069.a, A025959.P5075423728799466021.a] [A016296, A016296.P14472339762622013823.a]

end A025959

/-! ## A025959.P10164422434558960585

`A016285(n)+5*a(n-1)` with `a(0)=1`
-/

namespace A025959.P10164422434558960585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016285 n + 5 * a (n - 1)

end

end A025959.P10164422434558960585

namespace A025959

/-- `A016285(n)+5*a(n-1)` -/
def P10164422434558960585.Spec : Prop :=
  ∀ n, P10164422434558960585.a n = A025959 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10164422434558960585.correct : P10164422434558960585.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025959] [A025959.P10164422434558960585.a, A025959.P5075423728799466021.a] [A016285, A016285.P10250052277916323569.a]

end A025959

/-! ## A025959.P6168714669300667824

`A016282(n)+7*a(n-1)` with `a(0)=1`
-/

namespace A025959.P6168714669300667824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016282 n + 7 * a (n - 1)

end

end A025959.P6168714669300667824

namespace A025959

/-- `A016282(n)+7*a(n-1)` -/
def P6168714669300667824.Spec : Prop :=
  ∀ n, P6168714669300667824.a n = A025959 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6168714669300667824.correct : P6168714669300667824.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025959] [A025959.P6168714669300667824.a, A025959.P5075423728799466021.a] [A016282, A016282.P13695704468692177965.a]

end A025959

/-! ## A025959.P12251164865329539553

`a(n-1)+A018209(n)+a(n-1)` with `a(0)=1`
-/

namespace A025959.P12251164865329539553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A018209 n + a (n - 1))

end

end A025959.P12251164865329539553

namespace A025959

/-- `a(n-1)+A018209(n)+a(n-1)` -/
def P12251164865329539553.Spec : Prop :=
  ∀ n, P12251164865329539553.a n = A025959 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12251164865329539553.correct : P12251164865329539553.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025959] [A025959.P12251164865329539553.a, A025959.P5075423728799466021.a] [A018209, A018209.P8709893859122572830.a]

end A025959

/-! ## A025959.P13227994701873228715

`2*A021124(n)-A021074(n)`
-/

namespace A025959.P13227994701873228715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021124 n - A021074 n

end

end A025959.P13227994701873228715

namespace A025959

/-- `2*A021124(n)-A021074(n)` -/
def P13227994701873228715.Spec : Prop :=
  ∀ n, P13227994701873228715.a n = A025959 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13227994701873228715.correct : P13227994701873228715.Spec := by
  sequence_tactic Tactics.common_recurrence [A025959] [A025959.P13227994701873228715.a, A025959.P5075423728799466021.a] [A021074, A021074.P7040385720536305455.a, A021124, A021124.P13976478902979080514.a] {expansion := "canonical", numerator := [1], denominator := [1, -18, 115, -306, 280], common := [1, -30, 380, -2646, 11031, -28044, 42188, -34080, 11200], part := [1, -30, 380, -2646, 11031, -28044, 42188, -34080, 11200], cofactor := [1, -12, 49, -78, 40], base := 8, partial_sum := 0, terms := [[[1], [1, -12, 49, -78, 40], [1, -18, 115, -306, 280], 0, 0, []], [[1], [1, -15, 73, -129, 70], [1, -15, 82, -192, 160], 0, 0, []]]}

end A025959

/-! ## A025959.P14753008502155546488

`Δ[A021124(n)-A021079(n)]`
-/

namespace A025959.P14753008502155546488
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021124 n - A021079 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025959.P14753008502155546488

namespace A025959

/-- `Δ[A021124(n)-A021079(n)]` -/
def P14753008502155546488.Spec : Prop :=
  ∀ n, P14753008502155546488.a n = A025959 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14753008502155546488.correct : P14753008502155546488.Spec := by
  sequence_tactic Tactics.common_recurrence [A025959] [A025959.P14753008502155546488.f1, A025959.P14753008502155546488.a, A025959.P5075423728799466021.a] [A021079, A021079.P17985615466560573406.a, A021124, A021124.P13976478902979080514.a] {expansion := "canonical", numerator := [1], denominator := [1, -18, 115, -306, 280], common := [1, -32, 430, -3156, 13773, -36396, 56516, -46816, 15680], part := [1, -32, 430, -3156, 13773, -36396, 56516, -46816, 15680], cofactor := [1, -14, 63, -106, 56], base := 8, partial_sum := 0, terms := [[[1], [1, -14, 63, -106, 56], [1, -18, 115, -306, 280], 0, 0, []], [[1], [1, -14, 63, -106, 56], [1, -18, 115, -306, 280], 1, 0, []], [[1], [1, -15, 73, -129, 70], [1, -17, 102, -256, 224], 0, 0, []], [[1], [1, -15, 73, -129, 70], [1, -17, 102, -256, 224], 1, 0, []]]}

end A025959

/-! ## A025959.P7017844742194042616

`(A025965(n)+A025958(n))/2`
-/

namespace A025959.P7017844742194042616
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A025965 n + A025958 n : ℚ) / 2

end

end A025959.P7017844742194042616

namespace A025959

/-- `(A025965(n)+A025958(n))/2` -/
def P7017844742194042616.Spec : Prop :=
  ∀ n, P7017844742194042616.a n = (A025959 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P7017844742194042616.correct : P7017844742194042616.Spec := by
  sequence_tactic Tactics.common_recurrence [A025959] [A025959.P7017844742194042616.a, A025959.P5075423728799466021.a] [A025958, A025958.P13277487891375874936.a, A025965, A025965.P5113574865928377612.a] {expansion := "canonical", numerator := [1], denominator := [1, -18, 115, -306, 280], common := [1, -35, 525, -4401, 22506, -71724, 138728, -148480, 67200], part := [1, -35, 525, -4401, 22506, -71724, 138728, -148480, 67200], cofactor := [1, -17, 104, -268, 240], base := 8, partial_sum := 0, terms := [[[1], [1, -17, 104, -268, 240], [1, -18, 115, -306, 280], 0, 0, []], [[1], [1, -19, 128, -356, 336], [1, -16, 93, -230, 200], 0, 0, []]]}

end A025959

/-! ## A025959.P6964123477395617934

`2*A025965(n)-A025986(n)`
-/

namespace A025959.P6964123477395617934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025965 n - A025986 n

end

end A025959.P6964123477395617934

namespace A025959

/-- `2*A025965(n)-A025986(n)` -/
def P6964123477395617934.Spec : Prop :=
  ∀ n, P6964123477395617934.a n = A025959 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6964123477395617934.correct : P6964123477395617934.Spec := by
  sequence_tactic Tactics.common_recurrence [A025959] [A025959.P6964123477395617934.a, A025959.P5075423728799466021.a] [A025965, A025965.P5113574865928377612.a, A025986, A025986.P8880151194657952995.a] {expansion := "canonical", numerator := [1], denominator := [1, -18, 115, -306, 280], common := [1, -37, 585, -5151, 27558, -91476, 183416, -202496, 94080], part := [1, -37, 585, -5151, 27558, -91476, 183416, -202496, 94080], cofactor := [1, -19, 128, -356, 336], base := 8, partial_sum := 0, terms := [[[1], [1, -19, 128, -356, 336], [1, -18, 115, -306, 280], 0, 0, []], [[1], [1, -20, 143, -424, 420], [1, -17, 102, -256, 224], 0, 0, []]]}

end A025959

/-! ## A025959.P3354302592070017602

`A021744(n)+A022111(n)-A021224(n)`
-/

namespace A025959.P3354302592070017602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021744 n + (A022111 n - A021224 n)

end

end A025959.P3354302592070017602

namespace A025959

/-- `A021744(n)+A022111(n)-A021224(n)` -/
def P3354302592070017602.Spec : Prop :=
  ∀ n, P3354302592070017602.a n = A025959 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3354302592070017602.correct : P3354302592070017602.Spec := by
  sequence_tactic Tactics.common_recurrence [A025959] [A025959.P3354302592070017602.a, A025959.P5075423728799466021.a] [A021224, A021224.P759418163543006549.a, A021744, A021744.P16595495495281196083.a, A022111, A022111.P12627249272922212342.a] {expansion := "canonical", numerator := [1], denominator := [1, -18, 115, -306, 280], common := [1, -52, 1207, -16498, 147499, -905848, 3904385, -11851562, 25029980, -35695160, 32472128, -16849280, 3763200], part := [1, -52, 1207, -16498, 147499, -905848, 3904385, -11851562, 25029980, -35695160, 32472128, -16849280, 3763200], cofactor := [1, -34, 480, -3642, 16059, -41556, 60740, -45488, 13440], base := 12, partial_sum := 0, terms := [[[1], [1, -18, 103, -198, 112], [1, -34, 492, -3942, 19023, -56184, 98084, -91040, 33600], 0, 0, []], [[1], [1, -16, 89, -194, 120], [1, -36, 542, -4428, 21309, -61344, 102308, -89712, 31360], 0, 0, []], [[1], [1, -20, 137, -358, 240], [1, -32, 430, -3156, 13773, -36396, 56516, -46816, 15680], 0, 0, []]]}

end A025959

/-!
# A025960: Expansion of 1/((1-2*x)*(1-4*x)*(1-5*x)*(1-8*x)).

The programs for A025960, the canonical program `A025960.P3532011996270707064` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025960 has offset 0).

The definition of A025960 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-19x+126x^2-344x^3+320x^4))` (program `A025960.P3532011996270707064`, by `A025960.P3532011996270707064.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025960.P3532011996270707064

`ogf(1/(1-19x+126x^2-344x^3+320x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025960

/-- `ogf(1/(1-19x+126x^2-344x^3+320x^4))` -/
def P3532011996270707064.Spec : Prop :=
  ∀ n, P3532011996270707064.a n = A025960 n

theorem P3532011996270707064.correct : P3532011996270707064.Spec := by
  intro n
  simp only [A025960]

end A025960

/-! ## A025960.P13524474515365845194

`(4^(n+1)-2^(n+1))/2+13*a(n-1)-40*a(n-2)` with `a(0)=1, a(1)=19`
-/

namespace A025960.P13524474515365845194
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 19] fun n a =>
  ((4 ^ (n + 1) : ℤ) - (2 ^ (n + 1) : ℤ) : ℚ) / 2 + 13 * a (n - 1) - 40 * a (n - 2)

end

end A025960.P13524474515365845194

namespace A025960

/-- `(4^(n+1)-2^(n+1))/2+13*a(n-1)-40*a(n-2)` -/
def P13524474515365845194.Spec : Prop :=
  ∀ n, P13524474515365845194.a n = (A025960 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P13524474515365845194.correct : P13524474515365845194.Spec := by
  sequence_tactic Tactics.generating_function [A025960] [A025960.P13524474515365845194.a, A025960.P3532011996270707064.a] [] {numerator := [1], denominator := [1, -19, 126, -344, 320], expansion := "canonical", seeds := 2, shifts := [1, 2], features := ["zpow"]}

end A025960

/-! ## A025960.P2743936715157769490

`(8^(n+3)-8*5^(n+3)+9*4^(n+3)-2^(n+4))/72`
-/

namespace A025960.P2743936715157769490
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((8 ^ (n + 3) : ℤ) - (8 * 5 ^ (n + 3) : ℤ) + (9 * 4 ^ (n + 3) : ℤ) - (2 ^ (n + 4) : ℤ) : ℚ) / 72

end

end A025960.P2743936715157769490

namespace A025960

/-- `(8^(n+3)-8*5^(n+3)+9*4^(n+3)-2^(n+4))/72` -/
def P2743936715157769490.Spec : Prop :=
  ∀ n, P2743936715157769490.a n = (A025960 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P2743936715157769490.correct : P2743936715157769490.Spec := by
  sequence_tactic Tactics.generating_function [A025960] [A025960.P2743936715157769490.a, A025960.P3532011996270707064.a] [] {numerator := [1], denominator := [1, -19, 126, -344, 320], expansion := "canonical", features := ["zpow"]}

end A025960

/-! ## A025960.P12662162110308826319

`A016290(n)+5*a(n-1)` with `a(0)=1`
-/

namespace A025960.P12662162110308826319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016290 n + 5 * a (n - 1)

end

end A025960.P12662162110308826319

namespace A025960

/-- `A016290(n)+5*a(n-1)` -/
def P12662162110308826319.Spec : Prop :=
  ∀ n, P12662162110308826319.a n = A025960 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12662162110308826319.correct : P12662162110308826319.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025960] [A025960.P12662162110308826319.a, A025960.P3532011996270707064.a] [A016290, A016290.P7348309858514203977.a]

end A025960

/-! ## A025960.P12316498261115942769

`a(n-1)+A018250(n)+a(n-1)` with `a(0)=1`
-/

namespace A025960.P12316498261115942769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A018250 n + a (n - 1))

end

end A025960.P12316498261115942769

namespace A025960

/-- `a(n-1)+A018250(n)+a(n-1)` -/
def P12316498261115942769.Spec : Prop :=
  ∀ n, P12316498261115942769.a n = A025960 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12316498261115942769.correct : P12316498261115942769.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025960] [A025960.P12316498261115942769.a, A025960.P3532011996270707064.a] [A018250, A018250.P3632611745006472584.a]

end A025960

/-! ## A025960.P1764876948512426208

`2*A016297(n)-A016282(n)`
-/

namespace A025960.P1764876948512426208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016297 n - A016282 n

end

end A025960.P1764876948512426208

namespace A025960

/-- `2*A016297(n)-A016282(n)` -/
def P1764876948512426208.Spec : Prop :=
  ∀ n, P1764876948512426208.a n = A025960 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1764876948512426208.correct : P1764876948512426208.Spec := by
  sequence_tactic Tactics.common_recurrence [A025960] [A025960.P1764876948512426208.a, A025960.P3532011996270707064.a] [A016282, A016282.P13695704468692177965.a, A016297, A016297.P4364611020213193519.a] {expansion := "canonical", numerator := [1], denominator := [1, -19, 126, -344, 320], common := [1, -19, 126, -344, 320], part := [1, -19, 126, -344, 320], cofactor := [1], base := 4, partial_sum := 0, terms := [[[1], [1, -11, 38, -40], [1, -8], 0, 0, []], [[1], [1, -15, 66, -80], [1, -4], 0, 0, []]]}

end A025960

/-! ## A025960.P12696807105329824763

`2*A025966(n)-A025987(n)`
-/

namespace A025960.P12696807105329824763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025966 n - A025987 n

end

end A025960.P12696807105329824763

namespace A025960

/-- `2*A025966(n)-A025987(n)` -/
def P12696807105329824763.Spec : Prop :=
  ∀ n, P12696807105329824763.a n = A025960 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12696807105329824763.correct : P12696807105329824763.Spec := by
  sequence_tactic Tactics.common_recurrence [A025960] [A025960.P12696807105329824763.a, A025960.P3532011996270707064.a] [A025966, A025966.P8109251221758973105.a, A025987, A025987.P5637967950194534393.a] {expansion := "canonical", numerator := [1], denominator := [1, -19, 126, -344, 320], common := [1, -39, 646, -5924, 32824, -112256, 230784, -260096, 122880], part := [1, -39, 646, -5924, 32824, -112256, 230784, -260096, 122880], cofactor := [1, -20, 140, -400, 384], base := 8, partial_sum := 0, terms := [[[1], [1, -20, 140, -400, 384], [1, -19, 126, -344, 320], 0, 0, []], [[1], [1, -21, 156, -476, 480], [1, -18, 112, -288, 256], 0, 0, []]]}

end A025960

/-! ## A025960.P9493164221226747948

`A016297(n+1)-A016290(n+1)`
-/

namespace A025960.P9493164221226747948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016297 (n + 1) - A016290 (n + 1)

end

end A025960.P9493164221226747948

namespace A025960

/-- `A016297(n+1)-A016290(n+1)` -/
def P9493164221226747948.Spec : Prop :=
  ∀ n, P9493164221226747948.a n = A025960 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9493164221226747948.correct : P9493164221226747948.Spec := by
  sequence_tactic Tactics.common_recurrence [A025960] [A025960.P9493164221226747948.a, A025960.P3532011996270707064.a] [A016290, A016290.P7348309858514203977.a, A016297, A016297.P4364611020213193519.a] {expansion := "canonical", numerator := [1], denominator := [1, -19, 126, -344, 320], common := [1, -19, 126, -344, 320], part := [1, -19, 126, -344, 320], cofactor := [1], base := 4, partial_sum := 0, terms := [[[1], [1, -14, 56, -64], [1, -5], 1, 0, []], [[1], [1, -15, 66, -80], [1, -4], 1, 0, []]]}

end A025960

/-! ## A025960.P8329442257358486002

`A025965(n)+A025971(n)-A025987(n)`
-/

namespace A025960.P8329442257358486002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025965 n + (A025971 n - A025987 n)

end

end A025960.P8329442257358486002

namespace A025960

/-- `A025965(n)+A025971(n)-A025987(n)` -/
def P8329442257358486002.Spec : Prop :=
  ∀ n, P8329442257358486002.a n = A025960 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8329442257358486002.correct : P8329442257358486002.Spec := by
  sequence_tactic Tactics.common_recurrence [A025960] [A025960.P8329442257358486002.a, A025960.P3532011996270707064.a] [A025965, A025965.P5113574865928377612.a, A025971, A025971.P7842669097513433991.a, A025987, A025987.P5637967950194534393.a] {expansion := "canonical", numerator := [1], denominator := [1, -19, 126, -344, 320], common := [1, -38, 615, -5526, 30084, -101352, 205760, -229504, 107520], part := [1, -38, 615, -5526, 30084, -101352, 205760, -229504, 107520], cofactor := [1, -19, 128, -356, 336], base := 8, partial_sum := 0, terms := [[[1], [1, -19, 128, -356, 336], [1, -19, 126, -344, 320], 0, 0, []], [[1], [1, -21, 154, -456, 448], [1, -17, 104, -268, 240], 0, 0, []], [[1], [1, -21, 156, -476, 480], [1, -17, 102, -256, 224], 0, 0, []]]}

end A025960

/-!
# A025961: Expansion of 1/((1-2*x)*(1-4*x)*(1-5*x)*(1-9*x)).

The programs for A025961, the canonical program `A025961.P4097358069495997664` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025961 has offset 0).

The definition of A025961 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-20x+137x^2-382x^3+360x^4))` (program `A025961.P4097358069495997664`, by `A025961.P4097358069495997664.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025961.P4097358069495997664

`ogf(1/(1-20x+137x^2-382x^3+360x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025961

/-- `ogf(1/(1-20x+137x^2-382x^3+360x^4))` -/
def P4097358069495997664.Spec : Prop :=
  ∀ n, P4097358069495997664.a n = A025961 n

theorem P4097358069495997664.correct : P4097358069495997664.Spec := by
  intro n
  simp only [A025961]

end A025961

/-! ## A025961.P14833435218161651429

`(4^(n+1)-2^(n+1))/2+14*a(n-1)-45*a(n-2)` with `a(0)=1, a(1)=20`
-/

namespace A025961.P14833435218161651429
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 20] fun n a =>
  ((4 ^ (n + 1) : ℤ) - (2 ^ (n + 1) : ℤ) : ℚ) / 2 + 14 * a (n - 1) - 45 * a (n - 2)

end

end A025961.P14833435218161651429

namespace A025961

/-- `(4^(n+1)-2^(n+1))/2+14*a(n-1)-45*a(n-2)` -/
def P14833435218161651429.Spec : Prop :=
  ∀ n, P14833435218161651429.a n = (A025961 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P14833435218161651429.correct : P14833435218161651429.Spec := by
  sequence_tactic Tactics.generating_function [A025961] [A025961.P14833435218161651429.a, A025961.P4097358069495997664.a] [] {numerator := [1], denominator := [1, -20, 137, -382, 360], expansion := "canonical", seeds := 2, shifts := [1, 2], features := ["zpow"]}

end A025961

/-! ## A025961.P12171103926382203916

`A016298(n)+4*a(n-1)` with `a(0)=1`
-/

namespace A025961.P12171103926382203916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016298 n + 4 * a (n - 1)

end

end A025961.P12171103926382203916

namespace A025961

/-- `A016298(n)+4*a(n-1)` -/
def P12171103926382203916.Spec : Prop :=
  ∀ n, P12171103926382203916.a n = A025961 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12171103926382203916.correct : P12171103926382203916.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025961] [A025961.P12171103926382203916.a, A025961.P4097358069495997664.a] [A016298, A016298.P4630635340952147726.a]

end A025961

/-! ## A025961.P15800861075192764590

`a(n-1)+A018911(n)+a(n-1)` with `a(0)=1`
-/

namespace A025961.P15800861075192764590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A018911 n + a (n - 1))

end

end A025961.P15800861075192764590

namespace A025961

/-- `a(n-1)+A018911(n)+a(n-1)` -/
def P15800861075192764590.Spec : Prop :=
  ∀ n, P15800861075192764590.a n = A025961 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15800861075192764590.correct : P15800861075192764590.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025961] [A025961.P15800861075192764590.a, A025961.P4097358069495997664.a] [A018911, A018911.P16464515263861955408.a]

end A025961

/-! ## A025961.P6430835278300956624

`2*A021084(n)-A021074(n)`
-/

namespace A025961.P6430835278300956624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021084 n - A021074 n

end

end A025961.P6430835278300956624

namespace A025961

/-- `2*A021084(n)-A021074(n)` -/
def P6430835278300956624.Spec : Prop :=
  ∀ n, P6430835278300956624.a n = A025961 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6430835278300956624.correct : P6430835278300956624.Spec := by
  sequence_tactic Tactics.common_recurrence [A025961] [A025961.P6430835278300956624.a, A025961.P4097358069495997664.a] [A021074, A021074.P7040385720536305455.a, A021084, A021084.P18326648266188707244.a] {expansion := "canonical", numerator := [1], denominator := [1, -20, 137, -382, 360], common := [1, -32, 426, -3084, 13257, -34524, 52916, -43360, 14400], part := [1, -32, 426, -3084, 13257, -34524, 52916, -43360, 14400], cofactor := [1, -12, 49, -78, 40], base := 8, partial_sum := 0, terms := [[[1], [1, -12, 49, -78, 40], [1, -20, 137, -382, 360], 0, 0, []], [[1], [1, -16, 77, -134, 72], [1, -16, 93, -230, 200], 0, 0, []]]}

end A025961

/-! ## A025961.P9869551952961114955

`A016291(n)+A016298(n)-A016282(n)`
-/

namespace A025961.P9869551952961114955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016291 n + (A016298 n - A016282 n)

end

end A025961.P9869551952961114955

namespace A025961

/-- `A016291(n)+A016298(n)-A016282(n)` -/
def P9869551952961114955.Spec : Prop :=
  ∀ n, P9869551952961114955.a n = A025961 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9869551952961114955.correct : P9869551952961114955.Spec := by
  sequence_tactic Tactics.common_recurrence [A025961] [A025961.P9869551952961114955.a, A025961.P4097358069495997664.a] [A016282, A016282.P13695704468692177965.a, A016291, A016291.P9334884809034888499.a, A016298, A016298.P4630635340952147726.a] {expansion := "canonical", numerator := [1], denominator := [1, -20, 137, -382, 360], common := [1, -20, 137, -382, 360], part := [1, -20, 137, -382, 360], cofactor := [1], base := 4, partial_sum := 0, terms := [[[1], [1, -11, 38, -40], [1, -9], 0, 0, []], [[1], [1, -15, 62, -72], [1, -5], 0, 0, []], [[1], [1, -16, 73, -90], [1, -4], 0, 0, []]]}

end A025961

/-! ## A025961.P13546942332709492179

`Δ[A021134(n)-A021084(n)]`
-/

namespace A025961.P13546942332709492179
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021134 n - A021084 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025961.P13546942332709492179

namespace A025961

/-- `Δ[A021134(n)-A021084(n)]` -/
def P13546942332709492179.Spec : Prop :=
  ∀ n, P13546942332709492179.a n = A025961 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13546942332709492179.correct : P13546942332709492179.Spec := by
  sequence_tactic Tactics.common_recurrence [A025961] [A025961.P13546942332709492179.f1, A025961.P13546942332709492179.a, A025961.P4097358069495997664.a] [A021084, A021084.P18326648266188707244.a, A021134, A021134.P8585705278944954605.a] {expansion := "canonical", numerator := [1], denominator := [1, -20, 137, -382, 360], common := [1, -36, 534, -4248, 19773, -54972, 88772, -75744, 25920], part := [1, -36, 534, -4248, 19773, -54972, 88772, -75744, 25920], cofactor := [1, -16, 77, -134, 72], base := 8, partial_sum := 0, terms := [[[1], [1, -16, 77, -134, 72], [1, -20, 137, -382, 360], 0, 0, []], [[1], [1, -16, 77, -134, 72], [1, -20, 137, -382, 360], 1, 0, []], [[1], [1, -17, 89, -163, 90], [1, -19, 122, -320, 288], 0, 0, []], [[1], [1, -17, 89, -163, 90], [1, -19, 122, -320, 288], 1, 0, []]]}

end A025961

/-! ## A025961.P9759156159221053320

`(A025972(n)+A025959(n))/2`
-/

namespace A025961.P9759156159221053320
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A025972 n + A025959 n : ℚ) / 2

end

end A025961.P9759156159221053320

namespace A025961

/-- `(A025972(n)+A025959(n))/2` -/
def P9759156159221053320.Spec : Prop :=
  ∀ n, P9759156159221053320.a n = (A025961 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P9759156159221053320.correct : P9759156159221053320.Spec := by
  sequence_tactic Tactics.common_recurrence [A025961] [A025961.P9759156159221053320.a, A025961.P4097358069495997664.a] [A025959, A025959.P5075423728799466021.a, A025972, A025972.P1650319519629071089.a] {expansion := "canonical", numerator := [1], denominator := [1, -20, 137, -382, 360], common := [1, -38, 612, -5454, 29391, -97932, 196652, -217120, 100800], part := [1, -38, 612, -5454, 29391, -97932, 196652, -217120, 100800], cofactor := [1, -18, 115, -306, 280], base := 8, partial_sum := 0, terms := [[[1], [1, -18, 115, -306, 280], [1, -20, 137, -382, 360], 0, 0, []], [[1], [1, -22, 167, -506, 504], [1, -16, 93, -230, 200], 0, 0, []]]}

end A025961

/-! ## A025961.P7364654493699545034

`2*A025967(n)-A025988(n)`
-/

namespace A025961.P7364654493699545034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025967 n - A025988 n

end

end A025961.P7364654493699545034

namespace A025961

/-- `2*A025967(n)-A025988(n)` -/
def P7364654493699545034.Spec : Prop :=
  ∀ n, P7364654493699545034.a n = A025961 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7364654493699545034.correct : P7364654493699545034.Spec := by
  sequence_tactic Tactics.common_recurrence [A025961] [A025961.P7364654493699545034.a, A025961.P4097358069495997664.a] [A025967, A025967.P18256091866271679677.a, A025988, A025988.P17696563055670888345.a] {expansion := "canonical", numerator := [1], denominator := [1, -20, 137, -382, 360], common := [1, -41, 709, -6743, 38518, -135092, 283512, -324864, 155520], part := [1, -41, 709, -6743, 38518, -135092, 283512, -324864, 155520], cofactor := [1, -21, 152, -444, 432], base := 8, partial_sum := 0, terms := [[[1], [1, -21, 152, -444, 432], [1, -20, 137, -382, 360], 0, 0, []], [[1], [1, -22, 169, -528, 540], [1, -19, 122, -320, 288], 0, 0, []]]}

end A025961

/-! ## A025961.P11478173440508200329

`A016298(n+1)-A016291(n+1)`
-/

namespace A025961.P11478173440508200329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016298 (n + 1) - A016291 (n + 1)

end

end A025961.P11478173440508200329

namespace A025961

/-- `A016298(n+1)-A016291(n+1)` -/
def P11478173440508200329.Spec : Prop :=
  ∀ n, P11478173440508200329.a n = A025961 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11478173440508200329.correct : P11478173440508200329.Spec := by
  sequence_tactic Tactics.common_recurrence [A025961] [A025961.P11478173440508200329.a, A025961.P4097358069495997664.a] [A016291, A016291.P9334884809034888499.a, A016298, A016298.P4630635340952147726.a] {expansion := "canonical", numerator := [1], denominator := [1, -20, 137, -382, 360], common := [1, -20, 137, -382, 360], part := [1, -20, 137, -382, 360], cofactor := [1], base := 4, partial_sum := 0, terms := [[[1], [1, -15, 62, -72], [1, -5], 1, 0, []], [[1], [1, -16, 73, -90], [1, -4], 1, 0, []]]}

end A025961

/-!
# A025962: Expansion of 1/((1-2*x)*(1-4*x)*(1-5*x)*(1-10*x)).

The programs for A025962, the canonical program `A025962.P11549914178098841906` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025962 has offset 0).

The definition of A025962 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-21x+148x^2-420x^3+400x^4))` (program `A025962.P11549914178098841906`, by `A025962.P11549914178098841906.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025962.P673891558584350945

`(4^(n+1)-2^(n+1))/2+15*a(n-1)-50*a(n-2)` with `a(0)=1, a(1)=21`
-/

namespace A025962.P673891558584350945
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 21] fun n a =>
  ((4 ^ (n + 1) : ℤ) - (2 ^ (n + 1) : ℤ) : ℚ) / 2 + 15 * a (n - 1) - 50 * a (n - 2)

end

end A025962.P673891558584350945

namespace A025962

/-- `(4^(n+1)-2^(n+1))/2+15*a(n-1)-50*a(n-2)` -/
def P673891558584350945.Spec : Prop :=
  ∀ n, P673891558584350945.a n = (A025962 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P673891558584350945.correct : P673891558584350945.Spec := by
  sequence_tactic Tactics.generating_function [A025962] [A025962.P673891558584350945.a, A025962.P11549914178098841906.a] [] {numerator := [1], denominator := [1, -21, 148, -420, 400], expansion := "canonical", seeds := 2, shifts := [1, 2], features := ["zpow"]}

end A025962

/-! ## A025962.P11549914178098841906

`ogf(1/(1-21x+148x^2-420x^3+400x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025962

/-- `ogf(1/(1-21x+148x^2-420x^3+400x^4))` -/
def P11549914178098841906.Spec : Prop :=
  ∀ n, P11549914178098841906.a n = A025962 n

theorem P11549914178098841906.correct : P11549914178098841906.Spec := by
  intro n
  simp only [A025962]

end A025962

/-! ## A025962.P940935970980669577

`A016292(n)+5*a(n-1)` with `a(0)=1`
-/

namespace A025962.P940935970980669577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016292 n + 5 * a (n - 1)

end

end A025962.P940935970980669577

namespace A025962

/-- `A016292(n)+5*a(n-1)` -/
def P940935970980669577.Spec : Prop :=
  ∀ n, P940935970980669577.a n = A025962 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P940935970980669577.correct : P940935970980669577.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025962] [A025962.P940935970980669577.a, A025962.P11549914178098841906.a] [A016292, A016292.P6120383340727097075.a]

end A025962

/-! ## A025962.P7110996607719225675

`a(n-1)+A018912(n)+a(n-1)` with `a(0)=1`
-/

namespace A025962.P7110996607719225675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A018912 n + a (n - 1))

end

end A025962.P7110996607719225675

namespace A025962

/-- `a(n-1)+A018912(n)+a(n-1)` -/
def P7110996607719225675.Spec : Prop :=
  ∀ n, P7110996607719225675.a n = A025962 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7110996607719225675.correct : P7110996607719225675.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025962] [A025962.P7110996607719225675.a, A025962.P11549914178098841906.a] [A018912, A018912.P15710589351109860964.a]

end A025962

/-! ## A025962.P13431993449247960342

`2*A016292(n)-A016282(n)`
-/

namespace A025962.P13431993449247960342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016292 n - A016282 n

end

end A025962.P13431993449247960342

namespace A025962

/-- `2*A016292(n)-A016282(n)` -/
def P13431993449247960342.Spec : Prop :=
  ∀ n, P13431993449247960342.a n = A025962 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13431993449247960342.correct : P13431993449247960342.Spec := by
  sequence_tactic Tactics.common_recurrence [A025962] [A025962.P13431993449247960342.a, A025962.P11549914178098841906.a] [A016282, A016282.P13695704468692177965.a, A016292, A016292.P6120383340727097075.a] {expansion := "canonical", numerator := [1], denominator := [1, -21, 148, -420, 400], common := [1, -21, 148, -420, 400], part := [1, -21, 148, -420, 400], cofactor := [1], base := 4, partial_sum := 0, terms := [[[1], [1, -11, 38, -40], [1, -10], 0, 0, []], [[1], [1, -16, 68, -80], [1, -5], 0, 0, []]]}

end A025962

/-! ## A025962.P7662355287367230462

`Δ[A021144(n)-A021092(n)]`
-/

namespace A025962.P7662355287367230462
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021144 n - A021092 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025962.P7662355287367230462

namespace A025962

/-- `Δ[A021144(n)-A021092(n)]` -/
def P7662355287367230462.Spec : Prop :=
  ∀ n, P7662355287367230462.a n = A025962 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7662355287367230462.correct : P7662355287367230462.Spec := by
  sequence_tactic Tactics.common_recurrence [A025962] [A025962.P7662355287367230462.f1, A025962.P7662355287367230462.a, A025962.P11549914178098841906.a] [A021092, A021092.P7941050826969412147.a, A021144, A021144.P1040866349038426301.a] {expansion := "canonical", numerator := [1], denominator := [1, -21, 148, -420, 400], common := [1, -38, 589, -4848, 23160, -65664, 107600, -92800, 32000], part := [1, -38, 589, -4848, 23160, -65664, 107600, -92800, 32000], cofactor := [1, -17, 84, -148, 80], base := 8, partial_sum := 0, terms := [[[1], [1, -17, 84, -148, 80], [1, -21, 148, -420, 400], 0, 0, []], [[1], [1, -17, 84, -148, 80], [1, -21, 148, -420, 400], 1, 0, []], [[1], [1, -18, 97, -180, 100], [1, -20, 132, -352, 320], 0, 0, []], [[1], [1, -18, 97, -180, 100], [1, -20, 132, -352, 320], 1, 0, []]]}

end A025962

/-! ## A025962.P15656160594846602646

`A016299(n+1)-Δ[A021092(n)]`
-/

namespace A025962.P15656160594846602646
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021092 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016299 (n + 1) - (f1 (n + 1) - f1 n)

end

end A025962.P15656160594846602646

namespace A025962

/-- `A016299(n+1)-Δ[A021092(n)]` -/
def P15656160594846602646.Spec : Prop :=
  ∀ n, P15656160594846602646.a n = A025962 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15656160594846602646.correct : P15656160594846602646.Spec := by
  sequence_tactic Tactics.common_recurrence [A025962] [A025962.P15656160594846602646.f1, A025962.P15656160594846602646.a, A025962.P11549914178098841906.a] [A016299, A016299.P5753995686852618426.a, A021092, A021092.P7941050826969412147.a] {expansion := "canonical", numerator := [1], denominator := [1, -21, 148, -420, 400], common := [1, -38, 589, -4848, 23160, -65664, 107600, -92800, 32000], part := [1, -38, 589, -4848, 23160, -65664, 107600, -92800, 32000], cofactor := [1, -17, 84, -148, 80], base := 8, partial_sum := 0, terms := [[[1], [1, -17, 80, -100], [1, -21, 152, -484, 672, -320], 1, 0, []], [[1], [1, -17, 84, -148, 80], [1, -21, 148, -420, 400], 0, 0, []], [[1], [1, -17, 84, -148, 80], [1, -21, 148, -420, 400], 1, 0, []]]}

end A025962

/-! ## A025962.P7968086464091796227

`Δ[(A021144(n)-A021074(n))/6]`
-/

namespace A025962.P7968086464091796227
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A021144 n - A021074 n : ℚ) / 6

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025962.P7968086464091796227

namespace A025962

/-- `Δ[(A021144(n)-A021074(n))/6]` -/
def P7968086464091796227.Spec : Prop :=
  ∀ n, P7968086464091796227.a n = (A025962 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P7968086464091796227.correct : P7968086464091796227.Spec := by
  sequence_tactic Tactics.common_recurrence [A025962] [A025962.P7968086464091796227.f1, A025962.P7968086464091796227.a, A025962.P11549914178098841906.a] [A021074, A021074.P7040385720536305455.a, A021144, A021144.P1040866349038426301.a] {expansion := "canonical", numerator := [1], denominator := [1, -21, 148, -420, 400], common := [1, -33, 449, -3303, 14370, -37764, 58280, -48000, 16000], part := [1, -33, 449, -3303, 14370, -37764, 58280, -48000, 16000], cofactor := [1, -12, 49, -78, 40], base := 8, partial_sum := 0, terms := [[[1], [1, -12, 49, -78, 40], [1, -21, 148, -420, 400], 0, 0, []], [[1], [1, -12, 49, -78, 40], [1, -21, 148, -420, 400], 1, 0, []], [[1], [1, -18, 97, -180, 100], [1, -15, 82, -192, 160], 0, 0, []], [[1], [1, -18, 97, -180, 100], [1, -15, 82, -192, 160], 1, 0, []]]}

end A025962

/-! ## A025962.P5518965115979125271

`A016299(n+1)-A016292(n+1)`
-/

namespace A025962.P5518965115979125271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016299 (n + 1) - A016292 (n + 1)

end

end A025962.P5518965115979125271

namespace A025962

/-- `A016299(n+1)-A016292(n+1)` -/
def P5518965115979125271.Spec : Prop :=
  ∀ n, P5518965115979125271.a n = A025962 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5518965115979125271.correct : P5518965115979125271.Spec := by
  sequence_tactic Tactics.common_recurrence [A025962] [A025962.P5518965115979125271.a, A025962.P11549914178098841906.a] [A016292, A016292.P6120383340727097075.a, A016299, A016299.P5753995686852618426.a] {expansion := "canonical", numerator := [1], denominator := [1, -21, 148, -420, 400], common := [1, -21, 148, -420, 400], part := [1, -21, 148, -420, 400], cofactor := [1], base := 4, partial_sum := 0, terms := [[[1], [1, -16, 68, -80], [1, -5], 1, 0, []], [[1], [1, -17, 80, -100], [1, -4], 1, 0, []]]}

end A025962

/-!
# A025963: Expansion of 1/((1-2*x)*(1-4*x)*(1-5*x)*(1-11*x)).

The programs for A025963, the canonical program `A025963.P15210157227148246694` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025963 has offset 0).

The definition of A025963 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-22x+159x^2-458x^3+440x^4))` (program `A025963.P15210157227148246694`, by `A025963.P15210157227148246694.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025963.P14252806072357969360

`(4^(n+1)-2^(n+1))/2+16*a(n-1)-55*a(n-2)` with `a(0)=1, a(1)=22`
-/

namespace A025963.P14252806072357969360
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 22] fun n a =>
  ((4 ^ (n + 1) : ℤ) - (2 ^ (n + 1) : ℤ) : ℚ) / 2 + 16 * a (n - 1) - 55 * a (n - 2)

end

end A025963.P14252806072357969360

namespace A025963

/-- `(4^(n+1)-2^(n+1))/2+16*a(n-1)-55*a(n-2)` -/
def P14252806072357969360.Spec : Prop :=
  ∀ n, P14252806072357969360.a n = (A025963 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P14252806072357969360.correct : P14252806072357969360.Spec := by
  sequence_tactic Tactics.generating_function [A025963] [A025963.P14252806072357969360.a, A025963.P15210157227148246694.a] [] {numerator := [1], denominator := [1, -22, 159, -458, 440], expansion := "canonical", seeds := 2, shifts := [1, 2], features := ["zpow"]}

end A025963

/-! ## A025963.P15210157227148246694

`ogf(1/(1-22x+159x^2-458x^3+440x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025963

/-- `ogf(1/(1-22x+159x^2-458x^3+440x^4))` -/
def P15210157227148246694.Spec : Prop :=
  ∀ n, P15210157227148246694.a n = A025963 n

theorem P15210157227148246694.correct : P15210157227148246694.Spec := by
  intro n
  simp only [A025963]

end A025963

/-! ## A025963.P8922969115167366660

`A019040(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A025963.P8922969115167366660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A019040 n + 2 * a (n - 1)

end

end A025963.P8922969115167366660

namespace A025963

/-- `A019040(n)+2*a(n-1)` -/
def P8922969115167366660.Spec : Prop :=
  ∀ n, P8922969115167366660.a n = A025963 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8922969115167366660.correct : P8922969115167366660.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025963] [A025963.P8922969115167366660.a, A025963.P15210157227148246694.a] [A019040, A019040.P13908118489911581755.a]

end A025963

/-! ## A025963.P8747862537087952112

`A016282(n)+11*a(n-1)` with `a(0)=1`
-/

namespace A025963.P8747862537087952112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016282 n + 11 * a (n - 1)

end

end A025963.P8747862537087952112

namespace A025963

/-- `A016282(n)+11*a(n-1)` -/
def P8747862537087952112.Spec : Prop :=
  ∀ n, P8747862537087952112.a n = A025963 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8747862537087952112.correct : P8747862537087952112.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025963] [A025963.P8747862537087952112.a, A025963.P15210157227148246694.a] [A016282, A016282.P13695704468692177965.a]

end A025963

/-! ## A025963.P5070382721641905173

`2*A025935(n)-A025928(n)`
-/

namespace A025963.P5070382721641905173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025935 n - A025928 n

end

end A025963.P5070382721641905173

namespace A025963

/-- `2*A025935(n)-A025928(n)` -/
def P5070382721641905173.Spec : Prop :=
  ∀ n, P5070382721641905173.a n = A025963 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5070382721641905173.correct : P5070382721641905173.Spec := by
  sequence_tactic Tactics.common_recurrence [A025963] [A025963.P5070382721641905173.a, A025963.P15210157227148246694.a] [A025928, A025928.P12448923680843202092.a, A025935, A025935.P573524739943700715.a] {expansion := "canonical", numerator := [1], denominator := [1, -22, 159, -458, 440], common := [1, -42, 724, -6698, 36559, -121148, 238956, -257312, 116160], part := [1, -42, 724, -6698, 36559, -121148, 238956, -257312, 116160], cofactor := [1, -20, 125, -310, 264], base := 8, partial_sum := 0, terms := [[[1], [1, -20, 125, -310, 264], [1, -22, 159, -458, 440], 0, 0, []], [[1], [1, -21, 141, -371, 330], [1, -21, 142, -384, 352], 0, 0, []]]}

end A025963

/-! ## A025963.P16101847561491370955

`2*A025969(n)-A025990(n)`
-/

namespace A025963.P16101847561491370955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025969 n - A025990 n

end

end A025963.P16101847561491370955

namespace A025963

/-- `2*A025969(n)-A025990(n)` -/
def P16101847561491370955.Spec : Prop :=
  ∀ n, P16101847561491370955.a n = A025963 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16101847561491370955.correct : P16101847561491370955.Spec := by
  sequence_tactic Tactics.common_recurrence [A025963] [A025963.P16101847561491370955.a, A025963.P15210157227148246694.a] [A025969, A025969.P9085330704218293080.a, A025990, A025990.P10115998802854494895.a] {expansion := "canonical", numerator := [1], denominator := [1, -22, 159, -458, 440], common := [1, -45, 841, -8519, 51190, -186932, 405048, -475904, 232320], part := [1, -45, 841, -8519, 51190, -186932, 405048, -475904, 232320], cofactor := [1, -23, 176, -532, 528], base := 8, partial_sum := 0, terms := [[[1], [1, -23, 176, -532, 528], [1, -22, 159, -458, 440], 0, 0, []], [[1], [1, -24, 195, -632, 660], [1, -21, 142, -384, 352], 0, 0, []]]}

end A025963

/-! ## A025963.P7457421389057908218

`(A028030(n)+A025935(n))/2`
-/

namespace A025963.P7457421389057908218
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028030 n + A025935 n : ℚ) / 2

end

end A025963.P7457421389057908218

namespace A025963

/-- `(A028030(n)+A025935(n))/2` -/
def P7457421389057908218.Spec : Prop :=
  ∀ n, P7457421389057908218.a n = (A025963 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P7457421389057908218.correct : P7457421389057908218.Spec := by
  sequence_tactic Tactics.common_recurrence [A025963] [A025963.P7457421389057908218.a, A025963.P15210157227148246694.a] [A025935, A025935.P573524739943700715.a, A028030, A028030.P10058989265557616425.a] {expansion := "canonical", numerator := [1], denominator := [1, -22, 159, -458, 440], common := [1, -43, 762, -7270, 40969, -140067, 284428, -314380, 145200], part := [1, -43, 762, -7270, 40969, -140067, 284428, -314380, 145200], cofactor := [1, -21, 141, -371, 330], base := 8, partial_sum := 0, terms := [[[1], [1, -21, 141, -371, 330], [1, -22, 159, -458, 440], 0, 0, []], [[1], [1, -23, 179, -577, 660], [1, -20, 123, -284, 220], 0, 0, []]]}

end A025963

/-! ## A025963.P13555056499365532487

`4*a(n-1)+(A016318(n)+A016297(n))/2` with `a(0)=1`
-/

namespace A025963.P13555056499365532487
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  4 * a (n - 1) + (A016318 n + A016297 n : ℚ) / 2

end

end A025963.P13555056499365532487

namespace A025963

/-- `4*a(n-1)+(A016318(n)+A016297(n))/2` -/
def P13555056499365532487.Spec : Prop :=
  ∀ n, P13555056499365532487.a n = (A025963 n : ℚ)

end A025963

/-! ## A025963.P12029757345848462110

`A025928(n)+A028030(n)-A025935(n)`
-/

namespace A025963.P12029757345848462110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025928 n + (A028030 n - A025935 n)

end

end A025963.P12029757345848462110

namespace A025963

/-- `A025928(n)+A028030(n)-A025935(n)` -/
def P12029757345848462110.Spec : Prop :=
  ∀ n, P12029757345848462110.a n = A025963 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12029757345848462110.correct : P12029757345848462110.Spec := by
  sequence_tactic Tactics.common_recurrence [A025963] [A025963.P12029757345848462110.a, A025963.P15210157227148246694.a] [A025928, A025928.P12448923680843202092.a, A025935, A025935.P573524739943700715.a, A028030, A028030.P10058989265557616425.a] {expansion := "canonical", numerator := [1], denominator := [1, -22, 159, -458, 440], common := [1, -42, 724, -6698, 36559, -121148, 238956, -257312, 116160], part := [1, -42, 724, -6698, 36559, -121148, 238956, -257312, 116160], cofactor := [1, -20, 125, -310, 264], base := 8, partial_sum := 0, terms := [[[1], [1, -20, 125, -310, 264], [1, -22, 159, -458, 440], 0, 0, []], [[1], [1, -21, 141, -371, 330], [1, -21, 142, -384, 352], 0, 0, []], [[1], [1, -23, 179, -577, 660], [1, -19, 108, -236, 176], 0, 0, []]]}

end A025963

/-! ## A025963.P2505539815344060987

`A016301(n+1)-A016293(n+1)`
-/

namespace A025963.P2505539815344060987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016301 (n + 1) - A016293 (n + 1)

end

end A025963.P2505539815344060987

namespace A025963

/-- `A016301(n+1)-A016293(n+1)` -/
def P2505539815344060987.Spec : Prop :=
  ∀ n, P2505539815344060987.a n = A025963 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2505539815344060987.correct : P2505539815344060987.Spec := by
  sequence_tactic Tactics.common_recurrence [A025963] [A025963.P2505539815344060987.a, A025963.P15210157227148246694.a] [A016293, A016293.P10745021113694873338.a, A016301, A016301.P8959792118844571756.a] {expansion := "canonical", numerator := [1], denominator := [1, -22, 159, -458, 440], common := [1, -22, 159, -458, 440], part := [1, -22, 159, -458, 440], cofactor := [1], base := 4, partial_sum := 0, terms := [[[1], [1, -17, 74, -88], [1, -5], 1, 0, []], [[1], [1, -18, 87, -110], [1, -4], 1, 0, []]]}

end A025963

/-!
# A025964: Expansion of 1/((1-2*x)*(1-4*x)*(1-5*x)*(1-12*x)).

The programs for A025964, the canonical program `A025964.P5490970805256872022` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025964 has offset 0).

The definition of A025964 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-23x+170x^2-496x^3+480x^4))` (program `A025964.P5490970805256872022`, by `A025964.P5490970805256872022.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025964.P1167515720369815326

`(4^(n+1)-2^(n+1))/2+17*a(n-1)-60*a(n-2)` with `a(0)=1, a(1)=23`
-/

namespace A025964.P1167515720369815326
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 23] fun n a =>
  ((4 ^ (n + 1) : ℤ) - (2 ^ (n + 1) : ℤ) : ℚ) / 2 + 17 * a (n - 1) - 60 * a (n - 2)

end

end A025964.P1167515720369815326

namespace A025964

/-- `(4^(n+1)-2^(n+1))/2+17*a(n-1)-60*a(n-2)` -/
def P1167515720369815326.Spec : Prop :=
  ∀ n, P1167515720369815326.a n = (A025964 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P1167515720369815326.correct : P1167515720369815326.Spec := by
  sequence_tactic Tactics.generating_function [A025964] [A025964.P1167515720369815326.a, A025964.P5490970805256872022.a] [] {numerator := [1], denominator := [1, -23, 170, -496, 480], expansion := "canonical", seeds := 2, shifts := [1, 2], features := ["zpow"]}

end A025964

/-! ## A025964.P5490970805256872022

`ogf(1/(1-23x+170x^2-496x^3+480x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025964

/-- `ogf(1/(1-23x+170x^2-496x^3+480x^4))` -/
def P5490970805256872022.Spec : Prop :=
  ∀ n, P5490970805256872022.a n = A025964 n

theorem P5490970805256872022.correct : P5490970805256872022.Spec := by
  intro n
  simp only [A025964]

end A025964

/-! ## A025964.P10636606301740019368

`A019041(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A025964.P10636606301740019368
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A019041 n + 2 * a (n - 1)

end

end A025964.P10636606301740019368

namespace A025964

/-- `A019041(n)+2*a(n-1)` -/
def P10636606301740019368.Spec : Prop :=
  ∀ n, P10636606301740019368.a n = A025964 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10636606301740019368.correct : P10636606301740019368.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025964] [A025964.P10636606301740019368.a, A025964.P5490970805256872022.a] [A019041, A019041.P11546893890793356001.a]

end A025964

/-! ## A025964.P13476671730338939468

`A016294(n)+5*a(n-1)` with `a(0)=1`
-/

namespace A025964.P13476671730338939468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016294 n + 5 * a (n - 1)

end

end A025964.P13476671730338939468

namespace A025964

/-- `A016294(n)+5*a(n-1)` -/
def P13476671730338939468.Spec : Prop :=
  ∀ n, P13476671730338939468.a n = A025964 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13476671730338939468.correct : P13476671730338939468.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025964] [A025964.P13476671730338939468.a, A025964.P5490970805256872022.a] [A016294, A016294.P9847724962132142562.a]

end A025964

/-! ## A025964.P6721936131322581223

`A025936(n)+A025936(n)-A025929(n)`
-/

namespace A025964.P6721936131322581223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025936 n + (A025936 n - A025929 n)

end

end A025964.P6721936131322581223

namespace A025964

/-- `A025936(n)+A025936(n)-A025929(n)` -/
def P6721936131322581223.Spec : Prop :=
  ∀ n, P6721936131322581223.a n = A025964 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6721936131322581223.correct : P6721936131322581223.Spec := by
  sequence_tactic Tactics.common_recurrence [A025964] [A025964.P6721936131322581223.a, A025964.P5490970805256872022.a] [A025929, A025929.P1450500254308624067.a, A025936, A025936.P16454778568757350075.a] {expansion := "canonical", numerator := [1], denominator := [1, -23, 170, -496, 480], common := [1, -44, 787, -7484, 41692, -140288, 279936, -304128, 138240], part := [1, -44, 787, -7484, 41692, -140288, 279936, -304128, 138240], cofactor := [1, -21, 134, -336, 288], base := 8, partial_sum := 0, terms := [[[1], [1, -21, 134, -336, 288], [1, -23, 170, -496, 480], 0, 0, []], [[1], [1, -22, 151, -402, 360], [1, -22, 152, -416, 384], 0, 0, []]]}

end A025964

/-! ## A025964.P14168957198703124253

`A025970(n)+A025970(n)-A025991(n)`
-/

namespace A025964.P14168957198703124253
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025970 n + (A025970 n - A025991 n)

end

end A025964.P14168957198703124253

namespace A025964

/-- `A025970(n)+A025970(n)-A025991(n)` -/
def P14168957198703124253.Spec : Prop :=
  ∀ n, P14168957198703124253.a n = A025964 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14168957198703124253.correct : P14168957198703124253.Spec := by
  sequence_tactic Tactics.common_recurrence [A025964] [A025964.P14168957198703124253.a, A025964.P5490970805256872022.a] [A025970, A025970.P16565674075204638229.a, A025991, A025991.P12565966242569319167.a] {expansion := "canonical", numerator := [1], denominator := [1, -23, 170, -496, 480], common := [1, -47, 910, -9476, 58168, -215936, 473856, -562176, 276480], part := [1, -47, 910, -9476, 58168, -215936, 473856, -562176, 276480], cofactor := [1, -24, 188, -576, 576], base := 8, partial_sum := 0, terms := [[[1], [1, -24, 188, -576, 576], [1, -23, 170, -496, 480], 0, 0, []], [[1], [1, -25, 208, -684, 720], [1, -22, 152, -416, 384], 0, 0, []]]}

end A025964

/-! ## A025964.P14518726436807636662

`Δ[A021164(n)-A021104(n)]`
-/

namespace A025964.P14518726436807636662
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021164 n - A021104 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025964.P14518726436807636662

namespace A025964

/-- `Δ[A021164(n)-A021104(n)]` -/
def P14518726436807636662.Spec : Prop :=
  ∀ n, P14518726436807636662.a n = A025964 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14518726436807636662.correct : P14518726436807636662.Spec := by
  sequence_tactic Tactics.common_recurrence [A025964] [A025964.P14518726436807636662.f1, A025964.P14518726436807636662.a, A025964.P5490970805256872022.a] [A021104, A021104.P2080204169722371946.a, A021164, A021164.P11643823099446317434.a] {expansion := "canonical", numerator := [1], denominator := [1, -23, 170, -496, 480], common := [1, -42, 705, -6156, 30708, -89856, 150656, -132096, 46080], part := [1, -42, 705, -6156, 30708, -89856, 150656, -132096, 46080], cofactor := [1, -19, 98, -176, 96], base := 8, partial_sum := 0, terms := [[[1], [1, -19, 98, -176, 96], [1, -23, 170, -496, 480], 0, 0, []], [[1], [1, -19, 98, -176, 96], [1, -23, 170, -496, 480], 1, 0, []], [[1], [1, -20, 113, -214, 120], [1, -22, 152, -416, 384], 0, 0, []], [[1], [1, -20, 113, -214, 120], [1, -22, 152, -416, 384], 1, 0, []]]}

end A025964

/-! ## A025964.P9625508186670006034

`2*A025936(n)-A025929(n)`
-/

namespace A025964.P9625508186670006034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025936 n - A025929 n

end

end A025964.P9625508186670006034

namespace A025964

/-- `2*A025936(n)-A025929(n)` -/
def P9625508186670006034.Spec : Prop :=
  ∀ n, P9625508186670006034.a n = A025964 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9625508186670006034.correct : P9625508186670006034.Spec := by
  sequence_tactic Tactics.common_recurrence [A025964] [A025964.P9625508186670006034.a, A025964.P5490970805256872022.a] [A025929, A025929.P1450500254308624067.a, A025936, A025936.P16454778568757350075.a] {expansion := "canonical", numerator := [1], denominator := [1, -23, 170, -496, 480], common := [1, -44, 787, -7484, 41692, -140288, 279936, -304128, 138240], part := [1, -44, 787, -7484, 41692, -140288, 279936, -304128, 138240], cofactor := [1, -21, 134, -336, 288], base := 8, partial_sum := 0, terms := [[[1], [1, -21, 134, -336, 288], [1, -23, 170, -496, 480], 0, 0, []], [[1], [1, -22, 151, -402, 360], [1, -22, 152, -416, 384], 0, 0, []]]}

end A025964

/-! ## A025964.P12410941761830850115

`2*A025970(n)-A025991(n)`
-/

namespace A025964.P12410941761830850115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025970 n - A025991 n

end

end A025964.P12410941761830850115

namespace A025964

/-- `2*A025970(n)-A025991(n)` -/
def P12410941761830850115.Spec : Prop :=
  ∀ n, P12410941761830850115.a n = A025964 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12410941761830850115.correct : P12410941761830850115.Spec := by
  sequence_tactic Tactics.common_recurrence [A025964] [A025964.P12410941761830850115.a, A025964.P5490970805256872022.a] [A025970, A025970.P16565674075204638229.a, A025991, A025991.P12565966242569319167.a] {expansion := "canonical", numerator := [1], denominator := [1, -23, 170, -496, 480], common := [1, -47, 910, -9476, 58168, -215936, 473856, -562176, 276480], part := [1, -47, 910, -9476, 58168, -215936, 473856, -562176, 276480], cofactor := [1, -24, 188, -576, 576], base := 8, partial_sum := 0, terms := [[[1], [1, -24, 188, -576, 576], [1, -23, 170, -496, 480], 0, 0, []], [[1], [1, -25, 208, -684, 720], [1, -22, 152, -416, 384], 0, 0, []]]}

end A025964

/-! ## A025964.P12768514486869524020

`(A028031(n)+A025936(n))/2`
-/

namespace A025964.P12768514486869524020
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028031 n + A025936 n : ℚ) / 2

end

end A025964.P12768514486869524020

namespace A025964

/-- `(A028031(n)+A025936(n))/2` -/
def P12768514486869524020.Spec : Prop :=
  ∀ n, P12768514486869524020.a n = (A025964 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P12768514486869524020.correct : P12768514486869524020.Spec := by
  sequence_tactic Tactics.common_recurrence [A025964] [A025964.P12768514486869524020.a, A025964.P5490970805256872022.a] [A025936, A025936.P16454778568757350075.a, A028031, A028031.P12044386049409834800.a] {expansion := "canonical", numerator := [1], denominator := [1, -23, 170, -496, 480], common := [1, -45, 827, -8111, 46668, -162076, 333072, -371520, 172800], part := [1, -45, 827, -8111, 46668, -162076, 333072, -371520, 172800], cofactor := [1, -22, 151, -402, 360], base := 8, partial_sum := 0, terms := [[[1], [1, -22, 151, -402, 360], [1, -23, 170, -496, 480], 0, 0, []], [[1], [1, -24, 191, -624, 720], [1, -21, 132, -308, 240], 0, 0, []]]}

end A025964

/-!
# A025965: Expansion of 1/((1-2*x)*(1-4*x)*(1-6*x)*(1-7*x)).

The programs for A025965, the canonical program `A025965.P5113574865928377612` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025965 has offset 0).

The definition of A025965 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-19x+128x^2-356x^3+336x^4))` (program `A025965.P5113574865928377612`, by `A025965.P5113574865928377612.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025965.P767480334165670183

`(4^(n+1)-2^(n+1))/2+13*a(n-1)-42*a(n-2)` with `a(0)=1, a(1)=19`
-/

namespace A025965.P767480334165670183
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 19] fun n a =>
  ((4 ^ (n + 1) : ℤ) - (2 ^ (n + 1) : ℤ) : ℚ) / 2 + 13 * a (n - 1) - 42 * a (n - 2)

end

end A025965.P767480334165670183

namespace A025965

/-- `(4^(n+1)-2^(n+1))/2+13*a(n-1)-42*a(n-2)` -/
def P767480334165670183.Spec : Prop :=
  ∀ n, P767480334165670183.a n = (A025965 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P767480334165670183.correct : P767480334165670183.Spec := by
  sequence_tactic Tactics.generating_function [A025965] [A025965.P767480334165670183.a, A025965.P5113574865928377612.a] [] {numerator := [1], denominator := [1, -19, 128, -356, 336], expansion := "canonical", seeds := 2, shifts := [1, 2], features := ["zpow"]}

end A025965

/-! ## A025965.P5113574865928377612

`ogf(1/(1-19x+128x^2-356x^3+336x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025965

/-- `ogf(1/(1-19x+128x^2-356x^3+336x^4))` -/
def P5113574865928377612.Spec : Prop :=
  ∀ n, P5113574865928377612.a n = A025965 n

theorem P5113574865928377612.correct : P5113574865928377612.Spec := by
  intro n
  simp only [A025965]

end A025965

/-! ## A025965.P11183877145280558326

`A016304(n)+4*a(n-1)` with `a(0)=1`
-/

namespace A025965.P11183877145280558326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016304 n + 4 * a (n - 1)

end

end A025965.P11183877145280558326

namespace A025965

/-- `A016304(n)+4*a(n-1)` -/
def P11183877145280558326.Spec : Prop :=
  ∀ n, P11183877145280558326.a n = A025965 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11183877145280558326.correct : P11183877145280558326.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025965] [A025965.P11183877145280558326.a, A025965.P5113574865928377612.a] [A016304, A016304.P17050932384313392448.a]

end A025965

/-! ## A025965.P1887924004984524041

`a(n-1)+A019316(n)+a(n-1)` with `a(0)=1`
-/

namespace A025965.P1887924004984524041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A019316 n + a (n - 1))

end

end A025965.P1887924004984524041

namespace A025965

/-- `a(n-1)+A019316(n)+a(n-1)` -/
def P1887924004984524041.Spec : Prop :=
  ∀ n, P1887924004984524041.a n = A025965 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1887924004984524041.correct : P1887924004984524041.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025965] [A025965.P1887924004984524041.a, A025965.P5113574865928377612.a] [A019316, A019316.P16142719524141664612.a]

end A025965

/-! ## A025965.P917350854395451283

`Δ[A021079(n)-A021076(n)]`
-/

namespace A025965.P917350854395451283
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021079 n - A021076 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025965.P917350854395451283

namespace A025965

/-- `Δ[A021079(n)-A021076(n)]` -/
def P917350854395451283.Spec : Prop :=
  ∀ n, P917350854395451283.a n = A025965 n

/-- Found by the tactic `common_recurrence`. -/
theorem P917350854395451283.correct : P917350854395451283.Spec := by
  sequence_tactic Tactics.common_recurrence [A025965] [A025965.P917350854395451283.f1, A025965.P917350854395451283.a, A025965.P5113574865928377612.a] [A021076, A021076.P3940765071836404375.a, A021079, A021079.P17985615466560573406.a] {expansion := "canonical", numerator := [1], denominator := [1, -19, 128, -356, 336], common := [1, -32, 431, -3176, 13928, -36992, 57712, -48000, 16128], part := [1, -32, 431, -3176, 13928, -36992, 57712, -48000, 16128], cofactor := [1, -13, 56, -92, 48], base := 8, partial_sum := 0, terms := [[[1], [1, -13, 56, -92, 48], [1, -19, 128, -356, 336], 0, 0, []], [[1], [1, -13, 56, -92, 48], [1, -19, 128, -356, 336], 1, 0, []], [[1], [1, -14, 63, -106, 56], [1, -18, 116, -312, 288], 0, 0, []], [[1], [1, -14, 63, -106, 56], [1, -18, 116, -312, 288], 1, 0, []]]}

end A025965

/-! ## A025965.P6096699250560580401

`2*A021174(n)-A021076(n)`
-/

namespace A025965.P6096699250560580401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021174 n - A021076 n

end

end A025965.P6096699250560580401

namespace A025965

/-- `2*A021174(n)-A021076(n)` -/
def P6096699250560580401.Spec : Prop :=
  ∀ n, P6096699250560580401.a n = A025965 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6096699250560580401.correct : P6096699250560580401.Spec := by
  sequence_tactic Tactics.common_recurrence [A025965] [A025965.P6096699250560580401.a, A025965.P5113574865928377612.a] [A021076, A021076.P3940765071836404375.a, A021174, A021174.P6931284834891717298.a] {expansion := "canonical", numerator := [1], denominator := [1, -19, 128, -356, 336], common := [1, -32, 431, -3176, 13928, -36992, 57712, -48000, 16128], part := [1, -32, 431, -3176, 13928, -36992, 57712, -48000, 16128], cofactor := [1, -13, 56, -92, 48], base := 8, partial_sum := 0, terms := [[[1], [1, -13, 56, -92, 48], [1, -19, 128, -356, 336], 0, 0, []], [[1], [1, -16, 83, -152, 84], [1, -16, 92, -224, 192], 0, 0, []]]}

end A025965

/-! ## A025965.P905122479151338077

`(A016304(n+1)-A016285(n+1))/2`
-/

namespace A025965.P905122479151338077
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016304 (n + 1) - A016285 (n + 1) : ℚ) / 2

end

end A025965.P905122479151338077

namespace A025965

/-- `(A016304(n+1)-A016285(n+1))/2` -/
def P905122479151338077.Spec : Prop :=
  ∀ n, P905122479151338077.a n = (A025965 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P905122479151338077.correct : P905122479151338077.Spec := by
  sequence_tactic Tactics.common_recurrence [A025965] [A025965.P905122479151338077.a, A025965.P5113574865928377612.a] [A016285, A016285.P10250052277916323569.a, A016304, A016304.P17050932384313392448.a] {expansion := "canonical", numerator := [1], denominator := [1, -19, 128, -356, 336], common := [1, -19, 128, -356, 336], part := [1, -19, 128, -356, 336], cofactor := [1], base := 4, partial_sum := 0, terms := [[[1], [1, -13, 50, -56], [1, -6], 1, 0, []], [[1], [1, -15, 68, -84], [1, -4], 1, 0, []]]}

end A025965

/-! ## A025965.P3113234647578288632

`2*A025966(n)-A025971(n)`
-/

namespace A025965.P3113234647578288632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025966 n - A025971 n

end

end A025965.P3113234647578288632

namespace A025965

/-- `2*A025966(n)-A025971(n)` -/
def P3113234647578288632.Spec : Prop :=
  ∀ n, P3113234647578288632.a n = A025965 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3113234647578288632.correct : P3113234647578288632.Spec := by
  sequence_tactic Tactics.common_recurrence [A025965] [A025965.P3113234647578288632.a, A025965.P5113574865928377612.a] [A025966, A025966.P8109251221758973105.a, A025971, A025971.P7842669097513433991.a] {expansion := "canonical", numerator := [1], denominator := [1, -19, 128, -356, 336], common := [1, -39, 648, -5976, 33360, -115056, 238592, -271104, 129024], part := [1, -39, 648, -5976, 33360, -115056, 238592, -271104, 129024], cofactor := [1, -20, 140, -400, 384], base := 8, partial_sum := 0, terms := [[[1], [1, -20, 140, -400, 384], [1, -19, 128, -356, 336], 0, 0, []], [[1], [1, -21, 154, -456, 448], [1, -18, 116, -312, 288], 0, 0, []]]}

end A025965

/-! ## A025965.P9012728070214934359

`A025960(n)+A025987(n)-A025971(n)`
-/

namespace A025965.P9012728070214934359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025960 n + (A025987 n - A025971 n)

end

end A025965.P9012728070214934359

namespace A025965

/-- `A025960(n)+A025987(n)-A025971(n)` -/
def P9012728070214934359.Spec : Prop :=
  ∀ n, P9012728070214934359.a n = A025965 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9012728070214934359.correct : P9012728070214934359.Spec := by
  sequence_tactic Tactics.common_recurrence [A025965] [A025965.P9012728070214934359.a, A025965.P5113574865928377612.a] [A025960, A025960.P3532011996270707064.a, A025971, A025971.P7842669097513433991.a, A025987, A025987.P5637967950194534393.a] {expansion := "canonical", numerator := [1], denominator := [1, -19, 128, -356, 336], common := [1, -38, 615, -5526, 30084, -101352, 205760, -229504, 107520], part := [1, -38, 615, -5526, 30084, -101352, 205760, -229504, 107520], cofactor := [1, -19, 126, -344, 320], base := 8, partial_sum := 0, terms := [[[1], [1, -19, 126, -344, 320], [1, -19, 128, -356, 336], 0, 0, []], [[1], [1, -21, 154, -456, 448], [1, -17, 104, -268, 240], 0, 0, []], [[1], [1, -21, 156, -476, 480], [1, -17, 102, -256, 224], 0, 0, []]]}

end A025965

/-! ## A025965.P11764249046739850583

`A021804(n)+A021829(n)-A021234(n)`
-/

namespace A025965.P11764249046739850583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021804 n + (A021829 n - A021234 n)

end

end A025965.P11764249046739850583

namespace A025965

/-- `A021804(n)+A021829(n)-A021234(n)` -/
def P11764249046739850583.Spec : Prop :=
  ∀ n, P11764249046739850583.a n = A025965 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11764249046739850583.correct : P11764249046739850583.Spec := by
  sequence_tactic Tactics.common_recurrence [A025965] [A025965.P11764249046739850583.a, A025965.P5113574865928377612.a] [A021234, A021234.P15410938248954583349.a, A021804, A021804.P15920761303070559128.a, A021829, A021829.P16155495565926117822.a] {expansion := "canonical", numerator := [1], denominator := [1, -19, 128, -356, 336], common := [1, -39, 631, -5497, 27976, -84400, 146112, -131824, 47040], part := [1, -39, 631, -5497, 27976, -84400, 146112, -131824, 47040], cofactor := [1, -20, 123, -244, 140], base := 8, partial_sum := 0, terms := [[[1], [1, -20, 123, -244, 140], [1, -19, 128, -356, 336], 0, 0, []], [[1], [1, -18, 111, -262, 168], [1, -21, 142, -348, 280], 0, 0, []], [[1], [1, -21, 144, -364, 240], [1, -18, 109, -252, 196], 0, 0, []]]}

end A025965

/-!
# A025966: Expansion of 1/((1-2*x)*(1-4*x)*(1-6*x)*(1-8*x)).

The programs for A025966, the canonical program `A025966.P8109251221758973105` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025966 has offset 0).

The definition of A025966 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-20x+140x^2-400x^3+384x^4))` (program `A025966.P8109251221758973105`, by `A025966.P8109251221758973105.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025966.P11950232371108803263

`(4^(n+1)-2^(n+1))/2+14*a(n-1)-48*a(n-2)` with `a(0)=1, a(1)=20`
-/

namespace A025966.P11950232371108803263
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 20] fun n a =>
  ((4 ^ (n + 1) : ℤ) - (2 ^ (n + 1) : ℤ) : ℚ) / 2 + 14 * a (n - 1) - 48 * a (n - 2)

end

end A025966.P11950232371108803263

namespace A025966

/-- `(4^(n+1)-2^(n+1))/2+14*a(n-1)-48*a(n-2)` -/
def P11950232371108803263.Spec : Prop :=
  ∀ n, P11950232371108803263.a n = (A025966 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P11950232371108803263.correct : P11950232371108803263.Spec := by
  sequence_tactic Tactics.generating_function [A025966] [A025966.P11950232371108803263.a, A025966.P8109251221758973105.a] [] {numerator := [1], denominator := [1, -20, 140, -400, 384], expansion := "canonical", seeds := 2, shifts := [1, 2], features := ["zpow"]}

end A025966

/-! ## A025966.P8109251221758973105

`ogf(1/(1-20x+140x^2-400x^3+384x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025966

/-- `ogf(1/(1-20x+140x^2-400x^3+384x^4))` -/
def P8109251221758973105.Spec : Prop :=
  ∀ n, P8109251221758973105.a n = A025966 n

theorem P8109251221758973105.correct : P8109251221758973105.Spec := by
  intro n
  simp only [A025966]

end A025966

/-! ## A025966.P16598522949239209801

`2^n*∑[A016269(n)]`
-/

namespace A025966.P16598522949239209801
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016269 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A025966.P16598522949239209801

namespace A025966

/-- `2^n*∑[A016269(n)]` -/
def P16598522949239209801.Spec : Prop :=
  ∀ n, P16598522949239209801.a n = A025966 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16598522949239209801.correct : P16598522949239209801.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025966] [A025966.P16598522949239209801.f1, A025966.P16598522949239209801.a, A025966.P8109251221758973105.a] [A016269, A016269.P629723056826128420.a]

end A025966

/-! ## A025966.P16788696339807768837

`2^n*A000453(n+4)`
-/

namespace A025966.P16788696339807768837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A000453 (n + 4)

end

end A025966.P16788696339807768837

namespace A025966

/-- `2^n*A000453(n+4)` -/
def P16788696339807768837.Spec : Prop :=
  ∀ n, P16788696339807768837.a n = A025966 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16788696339807768837.correct : P16788696339807768837.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025966] [A025966.P16788696339807768837.a, A025966.P8109251221758973105.a] [A000453, A000453.P2227300644151805457.a]

end A025966

/-! ## A025966.P17504808740884870141

`2^n*∑[∑[A027650(n)]]`
-/

namespace A025966.P17504808740884870141
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027650 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A025966.P17504808740884870141

namespace A025966

/-- `2^n*∑[∑[A027650(n)]]` -/
def P17504808740884870141.Spec : Prop :=
  ∀ n, P17504808740884870141.a n = A025966 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P17504808740884870141.correct : P17504808740884870141.Spec := by
  sequence_tactic Tactics.window7_closers_references [A025966] [A025966.P17504808740884870141.f2, A025966.P17504808740884870141.f1, A025966.P17504808740884870141.a, A025966.P8109251221758973105.a] [A027650, A027650.P18314882017031302540.a]

end A025966

/-! ## A025966.P6017757457444780888

`A016305(n)+4*a(n-1)` with `a(0)=1`
-/

namespace A025966.P6017757457444780888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016305 n + 4 * a (n - 1)

end

end A025966.P6017757457444780888

namespace A025966

/-- `A016305(n)+4*a(n-1)` -/
def P6017757457444780888.Spec : Prop :=
  ∀ n, P6017757457444780888.a n = A025966 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6017757457444780888.correct : P6017757457444780888.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025966] [A025966.P6017757457444780888.a, A025966.P8109251221758973105.a] [A016305, A016305.P3694826121651103929.a]

end A025966

/-! ## A025966.P18283953767164714539

`A016290(n)+6*a(n-1)` with `a(0)=1`
-/

namespace A025966.P18283953767164714539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016290 n + 6 * a (n - 1)

end

end A025966.P18283953767164714539

namespace A025966

/-- `A016290(n)+6*a(n-1)` -/
def P18283953767164714539.Spec : Prop :=
  ∀ n, P18283953767164714539.a n = A025966 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18283953767164714539.correct : P18283953767164714539.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025966] [A025966.P18283953767164714539.a, A025966.P8109251221758973105.a] [A016290, A016290.P7348309858514203977.a]

end A025966

/-! ## A025966.P17972194311486332825

`a(n-1)+A019333(n)+a(n-1)` with `a(0)=1`
-/

namespace A025966.P17972194311486332825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A019333 n + a (n - 1))

end

end A025966.P17972194311486332825

namespace A025966

/-- `a(n-1)+A019333(n)+a(n-1)` -/
def P17972194311486332825.Spec : Prop :=
  ∀ n, P17972194311486332825.a n = A025966 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17972194311486332825.correct : P17972194311486332825.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025966] [A025966.P17972194311486332825.a, A025966.P8109251221758973105.a] [A019333, A019333.P15463991720174380794.a]

end A025966

/-! ## A025966.P1992966306109231938

`∑[A016269(n)]*A000079(n)`
-/

namespace A025966.P1992966306109231938
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016269 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A000079 n

end

end A025966.P1992966306109231938

namespace A025966

/-- `∑[A016269(n)]*A000079(n)` -/
def P1992966306109231938.Spec : Prop :=
  ∀ n, P1992966306109231938.a n = A025966 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1992966306109231938.correct : P1992966306109231938.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025966] [A025966.P1992966306109231938.f1, A025966.P1992966306109231938.a, A025966.P8109251221758973105.a] [A000079, A000079.P10855139691139572931.a, A016269, A016269.P629723056826128420.a]

end A025966

/-! ## A025966.P14697169075843983108

`(A025971(n)+A025965(n))/2`
-/

namespace A025966.P14697169075843983108
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A025971 n + A025965 n : ℚ) / 2

end

end A025966.P14697169075843983108

namespace A025966

/-- `(A025971(n)+A025965(n))/2` -/
def P14697169075843983108.Spec : Prop :=
  ∀ n, P14697169075843983108.a n = (A025966 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P14697169075843983108.correct : P14697169075843983108.Spec := by
  sequence_tactic Tactics.common_recurrence [A025966] [A025966.P14697169075843983108.a, A025966.P8109251221758973105.a] [A025965, A025965.P5113574865928377612.a, A025971, A025971.P7842669097513433991.a] {expansion := "canonical", numerator := [1], denominator := [1, -20, 140, -400, 384], common := [1, -39, 648, -5976, 33360, -115056, 238592, -271104, 129024], part := [1, -39, 648, -5976, 33360, -115056, 238592, -271104, 129024], cofactor := [1, -19, 128, -356, 336], base := 8, partial_sum := 0, terms := [[[1], [1, -19, 128, -356, 336], [1, -20, 140, -400, 384], 0, 0, []], [[1], [1, -21, 154, -456, 448], [1, -18, 116, -312, 288], 0, 0, []]]}

end A025966

/-! ## A025966.P10105905637791226904

`(A025987(n)+A025960(n))/2`
-/

namespace A025966.P10105905637791226904
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A025987 n + A025960 n : ℚ) / 2

end

end A025966.P10105905637791226904

namespace A025966

/-- `(A025987(n)+A025960(n))/2` -/
def P10105905637791226904.Spec : Prop :=
  ∀ n, P10105905637791226904.a n = (A025966 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P10105905637791226904.correct : P10105905637791226904.Spec := by
  sequence_tactic Tactics.common_recurrence [A025966] [A025966.P10105905637791226904.a, A025966.P8109251221758973105.a] [A025960, A025960.P3532011996270707064.a, A025987, A025987.P5637967950194534393.a] {expansion := "canonical", numerator := [1], denominator := [1, -20, 140, -400, 384], common := [1, -39, 646, -5924, 32824, -112256, 230784, -260096, 122880], part := [1, -39, 646, -5924, 32824, -112256, 230784, -260096, 122880], cofactor := [1, -19, 126, -344, 320], base := 8, partial_sum := 0, terms := [[[1], [1, -19, 126, -344, 320], [1, -20, 140, -400, 384], 0, 0, []], [[1], [1, -21, 156, -476, 480], [1, -18, 112, -288, 256], 0, 0, []]]}

end A025966

/-! ## A025966.P15063117856565216208

`lcm(A000453(n+4), A056450(n))`
-/

namespace A025966.P15063117856565216208
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A000453 (n + 4)) (A056450 n)

end

end A025966.P15063117856565216208

namespace A025966

/-- `lcm(A000453(n+4), A056450(n))` -/
def P15063117856565216208.Spec : Prop :=
  ∀ n, (P15063117856565216208.a n : ℤ) = A025966 n

end A025966

/-! ## A025966.P17747876507326438294

`∑[∑[A027650(n)]]*A000079(n)`
-/

namespace A025966.P17747876507326438294
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027650 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A000079 n

end

end A025966.P17747876507326438294

namespace A025966

/-- `∑[∑[A027650(n)]]*A000079(n)` -/
def P17747876507326438294.Spec : Prop :=
  ∀ n, P17747876507326438294.a n = A025966 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P17747876507326438294.correct : P17747876507326438294.Spec := by
  sequence_tactic Tactics.window7_closers_references [A025966] [A025966.P17747876507326438294.f2, A025966.P17747876507326438294.f1, A025966.P17747876507326438294.a, A025966.P8109251221758973105.a] [A000079, A000079.P10855139691139572931.a, A027650, A027650.P18314882017031302540.a]

end A025966

/-! ## A025966.P3678268022782365138

`∑[A016269(n)]*A077957(2*n)`
-/

namespace A025966.P3678268022782365138
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016269 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A077957 (2 * n)

end

end A025966.P3678268022782365138

namespace A025966

/-- `∑[A016269(n)]*A077957(2*n)` -/
def P3678268022782365138.Spec : Prop :=
  ∀ n, P3678268022782365138.a n = A025966 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3678268022782365138.correct : P3678268022782365138.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025966] [A025966.P3678268022782365138.f1, A025966.P3678268022782365138.a, A025966.P8109251221758973105.a] [A016269, A016269.P629723056826128420.a, A077957, A077957.P5207507075211113912.a]

end A025966

/-! ## A025966.P8380467144310121184

`A000453(n+4)*A131577(n+1)`
-/

namespace A025966.P8380467144310121184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000453 (n + 4) * A131577 (n + 1)

end

end A025966.P8380467144310121184

namespace A025966

/-- `A000453(n+4)*A131577(n+1)` -/
def P8380467144310121184.Spec : Prop :=
  ∀ n, P8380467144310121184.a n = A025966 n

end A025966

/-! ## A025966.P5351362328300015274

`∑[A038721(n+1)/2]*A000079(n)`
-/

namespace A025966.P5351362328300015274
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A038721 (n + 1) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * (A000079 n : ℚ)

end

end A025966.P5351362328300015274

namespace A025966

/-- `∑[A038721(n+1)/2]*A000079(n)` -/
def P5351362328300015274.Spec : Prop :=
  ∀ n, P5351362328300015274.a n = (A025966 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5351362328300015274.correct : P5351362328300015274.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025966] [A025966.P5351362328300015274.f1, A025966.P5351362328300015274.a, A025966.P8109251221758973105.a] [A000079, A000079.P10855139691139572931.a, A038721, A038721.P7529972670454928615.a, A016269, A016269.P629723056826128420.a]

end A025966

/-! ## A025966.P9860953380541482135

`A000453(n+4)*A013620(A000096(n)-n)`
-/

namespace A025966.P9860953380541482135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000453 (n + 4) * A013620 (A000096 n - (n : ℤ)).toNat

end

end A025966.P9860953380541482135

namespace A025966

/-- `A000453(n+4)*A013620(A000096(n)-n)` -/
def P9860953380541482135.Spec : Prop :=
  ∀ n, P9860953380541482135.a n = A025966 n

end A025966

/-! ## A025966.P7922446943869926520

`∑[A126718(n+1)-A126643(n+1)]*A000079(n)`
-/

namespace A025966.P7922446943869926520
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126718 (n + 1) - A126643 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A000079 n

end

end A025966.P7922446943869926520

namespace A025966

/-- `∑[A126718(n+1)-A126643(n+1)]*A000079(n)` -/
def P7922446943869926520.Spec : Prop :=
  ∀ n, P7922446943869926520.a n = A025966 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7922446943869926520.correct : P7922446943869926520.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025966] [A025966.P7922446943869926520.f1, A025966.P7922446943869926520.a, A025966.P8109251221758973105.a] [A000079, A000079.P10855139691139572931.a, A126643, A126643.P6459132626921416239.a, A126718, A126718.P13969018438012484406.a]

end A025966

/-! ## A025966.P15475216837211752925

`A228700(n+3)/8`
-/

namespace A025966.P15475216837211752925
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A228700 (n + 3) : ℚ) / 8

end

end A025966.P15475216837211752925

namespace A025966

/-- `A228700(n+3)/8` -/
def P15475216837211752925.Spec : Prop :=
  ∀ n, P15475216837211752925.a n = (A025966 n : ℚ)

end A025966

/-!
# A025967: Expansion of 1/((1-2*x)*(1-4*x)*(1-6*x)*(1-9*x)).

The programs for A025967, the canonical program `A025967.P18256091866271679677` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025967 has offset 0).

The definition of A025967 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-21x+152x^2-444x^3+432x^4))` (program `A025967.P18256091866271679677`, by `A025967.P18256091866271679677.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025967.P18256091866271679677

`ogf(1/(1-21x+152x^2-444x^3+432x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025967

/-- `ogf(1/(1-21x+152x^2-444x^3+432x^4))` -/
def P18256091866271679677.Spec : Prop :=
  ∀ n, P18256091866271679677.a n = A025967 n

theorem P18256091866271679677.correct : P18256091866271679677.Spec := by
  intro n
  simp only [A025967]

end A025967

/-! ## A025967.P824098161076972388

`(4^(n+1)-2^(n+1))/2+15*a(n-1)-54*a(n-2)` with `a(0)=1, a(1)=21`
-/

namespace A025967.P824098161076972388
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 21] fun n a =>
  ((4 ^ (n + 1) : ℤ) - (2 ^ (n + 1) : ℤ) : ℚ) / 2 + 15 * a (n - 1) - 54 * a (n - 2)

end

end A025967.P824098161076972388

namespace A025967

/-- `(4^(n+1)-2^(n+1))/2+15*a(n-1)-54*a(n-2)` -/
def P824098161076972388.Spec : Prop :=
  ∀ n, P824098161076972388.a n = (A025967 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P824098161076972388.correct : P824098161076972388.Spec := by
  sequence_tactic Tactics.generating_function [A025967] [A025967.P824098161076972388.a, A025967.P18256091866271679677.a] [] {numerator := [1], denominator := [1, -21, 152, -444, 432], expansion := "canonical", seeds := 2, shifts := [1, 2], features := ["zpow"]}

end A025967

/-! ## A025967.P17045072395470908425

`A019443(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A025967.P17045072395470908425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A019443 n + 2 * a (n - 1)

end

end A025967.P17045072395470908425

namespace A025967

/-- `A019443(n)+2*a(n-1)` -/
def P17045072395470908425.Spec : Prop :=
  ∀ n, P17045072395470908425.a n = A025967 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17045072395470908425.correct : P17045072395470908425.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025967] [A025967.P17045072395470908425.a, A025967.P18256091866271679677.a] [A019443, A019443.P1733080711529265469.a]

end A025967

/-! ## A025967.P16282871812634382556

`2*A019443(n)-A016306(n)`
-/

namespace A025967.P16282871812634382556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A019443 n - A016306 n

end

end A025967.P16282871812634382556

namespace A025967

/-- `2*A019443(n)-A016306(n)` -/
def P16282871812634382556.Spec : Prop :=
  ∀ n, P16282871812634382556.a n = A025967 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16282871812634382556.correct : P16282871812634382556.Spec := by
  sequence_tactic Tactics.common_recurrence [A025967] [A025967.P16282871812634382556.a, A025967.P18256091866271679677.a] [A016306, A016306.P14595320327137861710.a, A019443, A019443.P1733080711529265469.a] {expansion := "canonical", numerator := [1], denominator := [1, -21, 152, -444, 432], common := [1, -21, 152, -444, 432], part := [1, -21, 152, -444, 432], cofactor := [1], base := 4, partial_sum := 0, terms := [[[1], [1, -17, 84, -108], [1, -4], 0, 0, []], [[1], [1, -19, 114, -216], [1, -2], 0, 0, []]]}

end A025967

/-! ## A025967.P12102840119150542757

`(A016306(n+1)-A016291(n+1))/2`
-/

namespace A025967.P12102840119150542757
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016306 (n + 1) - A016291 (n + 1) : ℚ) / 2

end

end A025967.P12102840119150542757

namespace A025967

/-- `(A016306(n+1)-A016291(n+1))/2` -/
def P12102840119150542757.Spec : Prop :=
  ∀ n, P12102840119150542757.a n = (A025967 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P12102840119150542757.correct : P12102840119150542757.Spec := by
  sequence_tactic Tactics.common_recurrence [A025967] [A025967.P12102840119150542757.a, A025967.P18256091866271679677.a] [A016291, A016291.P9334884809034888499.a, A016306, A016306.P14595320327137861710.a] {expansion := "canonical", numerator := [1], denominator := [1, -21, 152, -444, 432], common := [1, -21, 152, -444, 432], part := [1, -21, 152, -444, 432], cofactor := [1], base := 4, partial_sum := 0, terms := [[[1], [1, -15, 62, -72], [1, -6], 1, 0, []], [[1], [1, -17, 84, -108], [1, -4], 1, 0, []]]}

end A025967

/-! ## A025967.P15744541830646879079

`(A019443(n+1)-A016306(n+1))/2`
-/

namespace A025967.P15744541830646879079
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A019443 (n + 1) - A016306 (n + 1) : ℚ) / 2

end

end A025967.P15744541830646879079

namespace A025967

/-- `(A019443(n+1)-A016306(n+1))/2` -/
def P15744541830646879079.Spec : Prop :=
  ∀ n, P15744541830646879079.a n = (A025967 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P15744541830646879079.correct : P15744541830646879079.Spec := by
  sequence_tactic Tactics.common_recurrence [A025967] [A025967.P15744541830646879079.a, A025967.P18256091866271679677.a] [A016306, A016306.P14595320327137861710.a, A019443, A019443.P1733080711529265469.a] {expansion := "canonical", numerator := [1], denominator := [1, -21, 152, -444, 432], common := [1, -21, 152, -444, 432], part := [1, -21, 152, -444, 432], cofactor := [1], base := 4, partial_sum := 0, terms := [[[1], [1, -17, 84, -108], [1, -4], 1, 0, []], [[1], [1, -19, 114, -216], [1, -2], 1, 0, []]]}

end A025967

/-! ## A025967.P16376889763891730675

`A016306(n)+A019443(n)-A016291(n)`
-/

namespace A025967.P16376889763891730675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016306 n + (A019443 n - A016291 n)

end

end A025967.P16376889763891730675

namespace A025967

/-- `A016306(n)+A019443(n)-A016291(n)` -/
def P16376889763891730675.Spec : Prop :=
  ∀ n, P16376889763891730675.a n = A025967 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16376889763891730675.correct : P16376889763891730675.Spec := by
  sequence_tactic Tactics.common_recurrence [A025967] [A025967.P16376889763891730675.a, A025967.P18256091866271679677.a] [A016291, A016291.P9334884809034888499.a, A016306, A016306.P14595320327137861710.a, A019443, A019443.P1733080711529265469.a] {expansion := "canonical", numerator := [1], denominator := [1, -21, 152, -444, 432], common := [1, -21, 152, -444, 432], part := [1, -21, 152, -444, 432], cofactor := [1], base := 4, partial_sum := 0, terms := [[[1], [1, -15, 62, -72], [1, -6], 0, 0, []], [[1], [1, -17, 84, -108], [1, -4], 0, 0, []], [[1], [1, -19, 114, -216], [1, -2], 0, 0, []]]}

end A025967

/-! ## A025967.P6793773292639124819

`A021084(n)+A021194(n)-A021076(n)`
-/

namespace A025967.P6793773292639124819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021084 n + (A021194 n - A021076 n)

end

end A025967.P6793773292639124819

namespace A025967

/-- `A021084(n)+A021194(n)-A021076(n)` -/
def P6793773292639124819.Spec : Prop :=
  ∀ n, P6793773292639124819.a n = A025967 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6793773292639124819.correct : P6793773292639124819.Spec := by
  sequence_tactic Tactics.common_recurrence [A025967] [A025967.P6793773292639124819.a, A025967.P18256091866271679677.a] [A021076, A021076.P3940765071836404375.a, A021084, A021084.P18326648266188707244.a, A021194, A021194.P16034336651775927824.a] {expansion := "canonical", numerator := [1], denominator := [1, -21, 152, -444, 432], common := [1, -34, 481, -3688, 16696, -45472, 72336, -61056, 20736], part := [1, -34, 481, -3688, 16696, -45472, 72336, -61056, 20736], cofactor := [1, -13, 56, -92, 48], base := 8, partial_sum := 0, terms := [[[1], [1, -13, 56, -92, 48], [1, -21, 152, -444, 432], 0, 0, []], [[1], [1, -16, 77, -134, 72], [1, -18, 116, -312, 288], 0, 0, []], [[1], [1, -18, 101, -192, 108], [1, -16, 92, -224, 192], 0, 0, []]]}

end A025967

/-! ## A025967.P9061506223867663349

`2*A001047(n+1)/5*A001047(n+2)-A016306(n)`
-/

namespace A025967.P9061506223867663349
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 * ((A001047 (n + 1) : ℚ) / 5 * (A001047 (n + 2) : ℚ)) - (A016306 n : ℚ)

end

end A025967.P9061506223867663349

namespace A025967

/-- `2*A001047(n+1)/5*A001047(n+2)-A016306(n)` -/
def P9061506223867663349.Spec : Prop :=
  ∀ n, P9061506223867663349.a n = (A025967 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9061506223867663349.correct : P9061506223867663349.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025967] [A025967.P9061506223867663349.a, A025967.P18256091866271679677.a] [A001047, A001047.P13659031121335709313.a, A016306, A016306.P14595320327137861710.a]

end A025967

/-!
# A025968: Expansion of 1/((1-2*x)*(1-4*x)*(1-6*x)*(1-10*x)).

The programs for A025968, the canonical program `A025968.P1607622712449835661` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025968 has offset 0).

The definition of A025968 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-22x+164x^2-488x^3+480x^4))` (program `A025968.P1607622712449835661`, by `A025968.P1607622712449835661.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025968.P11223149668699470435

`(4^(n+1)-2^(n+1))/2+16*a(n-1)-60*a(n-2)` with `a(0)=1, a(1)=22`
-/

namespace A025968.P11223149668699470435
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 22] fun n a =>
  ((4 ^ (n + 1) : ℤ) - (2 ^ (n + 1) : ℤ) : ℚ) / 2 + 16 * a (n - 1) - 60 * a (n - 2)

end

end A025968.P11223149668699470435

namespace A025968

/-- `(4^(n+1)-2^(n+1))/2+16*a(n-1)-60*a(n-2)` -/
def P11223149668699470435.Spec : Prop :=
  ∀ n, P11223149668699470435.a n = (A025968 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P11223149668699470435.correct : P11223149668699470435.Spec := by
  sequence_tactic Tactics.generating_function [A025968] [A025968.P11223149668699470435.a, A025968.P1607622712449835661.a] [] {numerator := [1], denominator := [1, -22, 164, -488, 480], expansion := "canonical", seeds := 2, shifts := [1, 2], features := ["zpow"]}

end A025968

/-! ## A025968.P1607622712449835661

`ogf(1/(1-22x+164x^2-488x^3+480x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025968

/-- `ogf(1/(1-22x+164x^2-488x^3+480x^4))` -/
def P1607622712449835661.Spec : Prop :=
  ∀ n, P1607622712449835661.a n = A025968 n

theorem P1607622712449835661.correct : P1607622712449835661.Spec := by
  intro n
  simp only [A025968]

end A025968

/-! ## A025968.P3621309779411702582

`2^n*A021024(n)`
-/

namespace A025968.P3621309779411702582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A021024 n

end

end A025968.P3621309779411702582

namespace A025968

/-- `2^n*A021024(n)` -/
def P3621309779411702582.Spec : Prop :=
  ∀ n, P3621309779411702582.a n = A025968 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3621309779411702582.correct : P3621309779411702582.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025968] [A025968.P3621309779411702582.a, A025968.P1607622712449835661.a] [A021024, A021024.P4854971225598141455.a]

end A025968

/-! ## A025968.P16415186811698364705

`2^n*∑[A016273(n)]`
-/

namespace A025968.P16415186811698364705
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016273 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A025968.P16415186811698364705

namespace A025968

/-- `2^n*∑[A016273(n)]` -/
def P16415186811698364705.Spec : Prop :=
  ∀ n, P16415186811698364705.a n = A025968 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16415186811698364705.correct : P16415186811698364705.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025968] [A025968.P16415186811698364705.f1, A025968.P16415186811698364705.a, A025968.P1607622712449835661.a] [A016273, A016273.P7529474171696526174.a]

end A025968

/-! ## A025968.P1252305223229125649

`a(n-1)+A019483(n)+a(n-1)` with `a(0)=1`
-/

namespace A025968.P1252305223229125649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A019483 n + a (n - 1))

end

end A025968.P1252305223229125649

namespace A025968

/-- `a(n-1)+A019483(n)+a(n-1)` -/
def P1252305223229125649.Spec : Prop :=
  ∀ n, P1252305223229125649.a n = A025968 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1252305223229125649.correct : P1252305223229125649.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025968] [A025968.P1252305223229125649.a, A025968.P1607622712449835661.a] [A019483, A019483.P14845587659777777394.a]

end A025968

/-! ## A025968.P8234251243254582060

`∑[(2^(n+3)+5^(n+2)-3^(n+3))/6]*A000079(n)`
-/

namespace A025968.P8234251243254582060
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 ^ (n + 3) + 5 ^ (n + 2) : ℤ) - (3 ^ (n + 3) : ℤ) : ℚ) / 6

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * (A000079 n : ℚ)

end

end A025968.P8234251243254582060

namespace A025968

/-- `∑[(2^(n+3)+5^(n+2)-3^(n+3))/6]*A000079(n)` -/
def P8234251243254582060.Spec : Prop :=
  ∀ n, P8234251243254582060.a n = (A025968 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8234251243254582060.correct : P8234251243254582060.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025968] [A025968.P8234251243254582060.f1, A025968.P8234251243254582060.a, A025968.P1607622712449835661.a] [A000079, A000079.P10855139691139572931.a]

end A025968

/-! ## A025968.P16343275555034654322

`(A056272(n+4)-A124302(n+4))*2^n`
-/

namespace A025968.P16343275555034654322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A056272 (n + 4) - A124302 (n + 4)) * (2 ^ n : ℤ)

end

end A025968.P16343275555034654322

namespace A025968

/-- `(A056272(n+4)-A124302(n+4))*2^n` -/
def P16343275555034654322.Spec : Prop :=
  ∀ n, P16343275555034654322.a n = A025968 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16343275555034654322.correct : P16343275555034654322.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025968] [A025968.P16343275555034654322.a, A025968.P1607622712449835661.a] [A056272, A056272.P14148074758174960228.a, A124302, A124302.P7197067930557024172.a]

end A025968

/-! ## A025968.P8685498367107785154

`(A025977(n)+A025966(n))/2`
-/

namespace A025968.P8685498367107785154
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A025977 n + A025966 n : ℚ) / 2

end

end A025968.P8685498367107785154

namespace A025968

/-- `(A025977(n)+A025966(n))/2` -/
def P8685498367107785154.Spec : Prop :=
  ∀ n, P8685498367107785154.a n = (A025968 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P8685498367107785154.correct : P8685498367107785154.Spec := by
  sequence_tactic Tactics.common_recurrence [A025968] [A025968.P8685498367107785154.a, A025968.P1607622712449835661.a] [A025966, A025966.P8109251221758973105.a, A025977, A025977.P4481698759197157128.a] {expansion := "canonical", numerator := [1], denominator := [1, -22, 164, -488, 480], common := [1, -42, 744, -7248, 42384, -151968, 325376, -379392, 184320], part := [1, -42, 744, -7248, 42384, -151968, 325376, -379392, 184320], cofactor := [1, -20, 140, -400, 384], base := 8, partial_sum := 0, terms := [[[1], [1, -20, 140, -400, 384], [1, -22, 164, -488, 480], 0, 0, []], [[1], [1, -24, 196, -624, 640], [1, -18, 116, -312, 288], 0, 0, []]]}

end A025968

/-!
# A025969: Expansion of 1/((1-2*x)*(1-4*x)*(1-6*x)*(1-11*x)).

The programs for A025969, the canonical program `A025969.P9085330704218293080` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025969 has offset 0).

The definition of A025969 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-23x+176x^2-532x^3+528x^4))` (program `A025969.P9085330704218293080`, by `A025969.P9085330704218293080.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025969.P12380021020363509694

`(4^(n+1)-2^(n+1))/2+17*a(n-1)-66*a(n-2)` with `a(0)=1, a(1)=23`
-/

namespace A025969.P12380021020363509694
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 23] fun n a =>
  ((4 ^ (n + 1) : ℤ) - (2 ^ (n + 1) : ℤ) : ℚ) / 2 + 17 * a (n - 1) - 66 * a (n - 2)

end

end A025969.P12380021020363509694

namespace A025969

/-- `(4^(n+1)-2^(n+1))/2+17*a(n-1)-66*a(n-2)` -/
def P12380021020363509694.Spec : Prop :=
  ∀ n, P12380021020363509694.a n = (A025969 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P12380021020363509694.correct : P12380021020363509694.Spec := by
  sequence_tactic Tactics.generating_function [A025969] [A025969.P12380021020363509694.a, A025969.P9085330704218293080.a] [] {numerator := [1], denominator := [1, -23, 176, -532, 528], expansion := "canonical", seeds := 2, shifts := [1, 2], features := ["zpow"]}

end A025969

/-! ## A025969.P9085330704218293080

`ogf(1/(1-23x+176x^2-532x^3+528x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025969

/-- `ogf(1/(1-23x+176x^2-532x^3+528x^4))` -/
def P9085330704218293080.Spec : Prop :=
  ∀ n, P9085330704218293080.a n = A025969 n

theorem P9085330704218293080.correct : P9085330704218293080.Spec := by
  intro n
  simp only [A025969]

end A025969

/-! ## A025969.P16360179068779436588

`A019488(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A025969.P16360179068779436588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A019488 n + 2 * a (n - 1)

end

end A025969.P16360179068779436588

namespace A025969

/-- `A019488(n)+2*a(n-1)` -/
def P16360179068779436588.Spec : Prop :=
  ∀ n, P16360179068779436588.a n = A025969 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16360179068779436588.correct : P16360179068779436588.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025969] [A025969.P16360179068779436588.a, A025969.P9085330704218293080.a] [A019488, A019488.P7037963578544825440.a]

end A025969

/-! ## A025969.P4220634687125303856

`2*A021094(n)-A021076(n)`
-/

namespace A025969.P4220634687125303856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021094 n - A021076 n

end

end A025969.P4220634687125303856

namespace A025969

/-- `2*A021094(n)-A021076(n)` -/
def P4220634687125303856.Spec : Prop :=
  ∀ n, P4220634687125303856.a n = A025969 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4220634687125303856.correct : P4220634687125303856.Spec := by
  sequence_tactic Tactics.common_recurrence [A025969] [A025969.P4220634687125303856.a, A025969.P9085330704218293080.a] [A021076, A021076.P3940765071836404375.a, A021094, A021094.P4765106529237059451.a] {expansion := "canonical", numerator := [1], denominator := [1, -23, 176, -532, 528], common := [1, -36, 531, -4200, 19464, -53952, 86960, -74112, 25344], part := [1, -36, 531, -4200, 19464, -53952, 86960, -74112, 25344], cofactor := [1, -13, 56, -92, 48], base := 8, partial_sum := 0, terms := [[[1], [1, -13, 56, -92, 48], [1, -23, 176, -532, 528], 0, 0, []], [[1], [1, -18, 91, -162, 88], [1, -18, 116, -312, 288], 0, 0, []]]}

end A025969

/-! ## A025969.P9301982848137755618

`(A025990(n)+A025963(n))/2`
-/

namespace A025969.P9301982848137755618
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A025990 n + A025963 n : ℚ) / 2

end

end A025969.P9301982848137755618

namespace A025969

/-- `(A025990(n)+A025963(n))/2` -/
def P9301982848137755618.Spec : Prop :=
  ∀ n, P9301982848137755618.a n = (A025969 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P9301982848137755618.correct : P9301982848137755618.Spec := by
  sequence_tactic Tactics.common_recurrence [A025969] [A025969.P9301982848137755618.a, A025969.P9085330704218293080.a] [A025963, A025963.P15210157227148246694.a, A025990, A025990.P10115998802854494895.a] {expansion := "canonical", numerator := [1], denominator := [1, -23, 176, -532, 528], common := [1, -45, 841, -8519, 51190, -186932, 405048, -475904, 232320], part := [1, -45, 841, -8519, 51190, -186932, 405048, -475904, 232320], cofactor := [1, -22, 159, -458, 440], base := 8, partial_sum := 0, terms := [[[1], [1, -22, 159, -458, 440], [1, -23, 176, -532, 528], 0, 0, []], [[1], [1, -24, 195, -632, 660], [1, -21, 142, -384, 352], 0, 0, []]]}

end A025969

/-! ## A025969.P15683274112962329550

`(A028036(n)+A025941(n))/2`
-/

namespace A025969.P15683274112962329550
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028036 n + A025941 n : ℚ) / 2

end

end A025969.P15683274112962329550

namespace A025969

/-- `(A028036(n)+A025941(n))/2` -/
def P15683274112962329550.Spec : Prop :=
  ∀ n, P15683274112962329550.a n = (A025969 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P15683274112962329550.correct : P15683274112962329550.Spec := by
  sequence_tactic Tactics.common_recurrence [A025969] [A025969.P15683274112962329550.a, A025969.P9085330704218293080.a] [A025941, A025941.P7086496740029948699.a, A028036, A028036.P949425641134687206.a] {expansion := "canonical", numerator := [1], denominator := [1, -23, 176, -532, 528], common := [1, -45, 839, -8447, 50196, -180280, 382416, -438768, 209088], part := [1, -45, 839, -8447, 50196, -180280, 382416, -438768, 209088], cofactor := [1, -22, 157, -432, 396], base := 8, partial_sum := 0, terms := [[[1], [1, -22, 157, -432, 396], [1, -23, 176, -532, 528], 0, 0, []], [[1], [1, -24, 197, -666, 792], [1, -21, 138, -332, 264], 0, 0, []]]}

end A025969

/-! ## A025969.P3481272285083855774

`A025965(n)+A028133(n)-A025974(n)`
-/

namespace A025969.P3481272285083855774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025965 n + (A028133 n - A025974 n)

end

end A025969.P3481272285083855774

namespace A025969

/-- `A025965(n)+A028133(n)-A025974(n)` -/
def P3481272285083855774.Spec : Prop :=
  ∀ n, P3481272285083855774.a n = A025969 n

end A025969

/-! ## A025969.P2205534074379998676

`(A016308(n+1)-A016293(n+1))/2`
-/

namespace A025969.P2205534074379998676
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016308 (n + 1) - A016293 (n + 1) : ℚ) / 2

end

end A025969.P2205534074379998676

namespace A025969

/-- `(A016308(n+1)-A016293(n+1))/2` -/
def P2205534074379998676.Spec : Prop :=
  ∀ n, P2205534074379998676.a n = (A025969 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P2205534074379998676.correct : P2205534074379998676.Spec := by
  sequence_tactic Tactics.common_recurrence [A025969] [A025969.P2205534074379998676.a, A025969.P9085330704218293080.a] [A016293, A016293.P10745021113694873338.a, A016308, A016308.P3432297855425964955.a] {expansion := "canonical", numerator := [1], denominator := [1, -23, 176, -532, 528], common := [1, -23, 176, -532, 528], part := [1, -23, 176, -532, 528], cofactor := [1], base := 4, partial_sum := 0, terms := [[[1], [1, -17, 74, -88], [1, -6], 1, 0, []], [[1], [1, -19, 100, -132], [1, -4], 1, 0, []]]}

end A025969

/-!
# A025970: Expansion of 1/((1-2*x)*(1-4*x)*(1-6*x)*(1-12*x)).

The programs for A025970, the canonical program `A025970.P16565674075204638229` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025970 has offset 0).

The definition of A025970 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-24x+188x^2-576x^3+576x^4))` (program `A025970.P16565674075204638229`, by `A025970.P16565674075204638229.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025970.P16565674075204638229

`ogf(1/(1-24x+188x^2-576x^3+576x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025970

/-- `ogf(1/(1-24x+188x^2-576x^3+576x^4))` -/
def P16565674075204638229.Spec : Prop :=
  ∀ n, P16565674075204638229.a n = A025970 n

theorem P16565674075204638229.correct : P16565674075204638229.Spec := by
  intro n
  simp only [A025970]

end A025970

/-! ## A025970.P15784883130347197121

`(4^(n+1)-2^(n+1))/2+18*a(n-1)-72*a(n-2)` with `a(0)=1, a(1)=24`
-/

namespace A025970.P15784883130347197121
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 24] fun n a =>
  ((4 ^ (n + 1) : ℤ) - (2 ^ (n + 1) : ℤ) : ℚ) / 2 + 18 * a (n - 1) - 72 * a (n - 2)

end

end A025970.P15784883130347197121

namespace A025970

/-- `(4^(n+1)-2^(n+1))/2+18*a(n-1)-72*a(n-2)` -/
def P15784883130347197121.Spec : Prop :=
  ∀ n, P15784883130347197121.a n = (A025970 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P15784883130347197121.correct : P15784883130347197121.Spec := by
  sequence_tactic Tactics.generating_function [A025970] [A025970.P15784883130347197121.a, A025970.P16565674075204638229.a] [] {numerator := [1], denominator := [1, -24, 188, -576, 576], expansion := "canonical", seeds := 2, shifts := [1, 2], features := ["zpow"]}

end A025970

/-! ## A025970.P3566392278877726979

`2^n*A021029(n)`
-/

namespace A025970.P3566392278877726979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A021029 n

end

end A025970.P3566392278877726979

namespace A025970

/-- `2^n*A021029(n)` -/
def P3566392278877726979.Spec : Prop :=
  ∀ n, P3566392278877726979.a n = A025970 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3566392278877726979.correct : P3566392278877726979.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025970] [A025970.P3566392278877726979.a, A025970.P16565674075204638229.a] [A021029, A021029.P17291718932762861534.a]

end A025970

/-! ## A025970.P15450512824020477789

`2^n*∑[A001240(n+1)]`
-/

namespace A025970.P15450512824020477789
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001240 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A025970.P15450512824020477789

namespace A025970

/-- `2^n*∑[A001240(n+1)]` -/
def P15450512824020477789.Spec : Prop :=
  ∀ n, P15450512824020477789.a n = A025970 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15450512824020477789.correct : P15450512824020477789.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025970] [A025970.P15450512824020477789.f1, A025970.P15450512824020477789.a, A025970.P16565674075204638229.a] [A001240, A001240.P11469628122582966680.a]

end A025970

/-! ## A025970.P18179022360147706955

`A016294(n)+6*a(n-1)` with `a(0)=1`
-/

namespace A025970.P18179022360147706955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016294 n + 6 * a (n - 1)

end

end A025970.P18179022360147706955

namespace A025970

/-- `A016294(n)+6*a(n-1)` -/
def P18179022360147706955.Spec : Prop :=
  ∀ n, P18179022360147706955.a n = A025970 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18179022360147706955.correct : P18179022360147706955.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025970] [A025970.P18179022360147706955.a, A025970.P16565674075204638229.a] [A016294, A016294.P9847724962132142562.a]

end A025970

/-! ## A025970.P5663417587247685053

`a(n-1)+A019490(n)+a(n-1)` with `a(0)=1`
-/

namespace A025970.P5663417587247685053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A019490 n + a (n - 1))

end

end A025970.P5663417587247685053

namespace A025970

/-- `a(n-1)+A019490(n)+a(n-1)` -/
def P5663417587247685053.Spec : Prop :=
  ∀ n, P5663417587247685053.a n = A025970 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5663417587247685053.correct : P5663417587247685053.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025970] [A025970.P5663417587247685053.a, A025970.P16565674075204638229.a] [A019490, A019490.P14476267251176215498.a]

end A025970

/-! ## A025970.P11867385217490689760

`∑[2^n+3^(n+1)*(2^n-1)]*A000079(n)`
-/

namespace A025970.P11867385217490689760
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) + (3 ^ (n + 1) : ℤ) * ((2 ^ n : ℤ) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A000079 n

end

end A025970.P11867385217490689760

namespace A025970

/-- `∑[2^n+3^(n+1)*(2^n-1)]*A000079(n)` -/
def P11867385217490689760.Spec : Prop :=
  ∀ n, P11867385217490689760.a n = A025970 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11867385217490689760.correct : P11867385217490689760.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025970] [A025970.P11867385217490689760.f1, A025970.P11867385217490689760.a, A025970.P16565674075204638229.a] [A000079, A000079.P10855139691139572931.a]

end A025970

/-! ## A025970.P8061925925068171470

`A021029(n)*A164073(2*n+1)`
-/

namespace A025970.P8061925925068171470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021029 n * A164073 (2 * n + 1)

end

end A025970.P8061925925068171470

namespace A025970

/-- `A021029(n)*A164073(2*n+1)` -/
def P8061925925068171470.Spec : Prop :=
  ∀ n, P8061925925068171470.a n = A025970 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8061925925068171470.correct : P8061925925068171470.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025970] [A025970.P8061925925068171470.a, A025970.P16565674075204638229.a] [A021029, A021029.P17291718932762861534.a, A164073, A164073.P6166109323877883918.a]

end A025970

/-! ## A025970.P4783753680854216940

`∑[A001240(n+1)]*Δ[A000225(n)]`
-/

namespace A025970.P4783753680854216940
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001240 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * (f2 (n + 1) - f2 n)

end

end A025970.P4783753680854216940

namespace A025970

/-- `∑[A001240(n+1)]*Δ[A000225(n)]` -/
def P4783753680854216940.Spec : Prop :=
  ∀ n, P4783753680854216940.a n = A025970 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4783753680854216940.correct : P4783753680854216940.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025970] [A025970.P4783753680854216940.f1, A025970.P4783753680854216940.f2, A025970.P4783753680854216940.a, A025970.P16565674075204638229.a] [A000225, A000225.P6535533121115206393.a, A001240, A001240.P11469628122582966680.a]

end A025970

/-! ## A025970.P113344602549066282

`A021029(n)+A000225(n)*A021029(n)`
-/

namespace A025970.P113344602549066282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021029 n + A000225 n * A021029 n

end

end A025970.P113344602549066282

namespace A025970

/-- `A021029(n)+A000225(n)*A021029(n)` -/
def P113344602549066282.Spec : Prop :=
  ∀ n, P113344602549066282.a n = A025970 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P113344602549066282.correct : P113344602549066282.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025970] [A025970.P113344602549066282.a, A025970.P16565674075204638229.a] [A000225, A000225.P6535533121115206393.a, A021029, A021029.P17291718932762861534.a]

end A025970

/-!
# A025971: Expansion of 1/((1-2*x)*(1-4*x)*(1-7*x)*(1-8*x)).

The programs for A025971, the canonical program `A025971.P7842669097513433991` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025971 has offset 0).

The definition of A025971 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-21x+154x^2-456x^3+448x^4))` (program `A025971.P7842669097513433991`, by `A025971.P7842669097513433991.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025971.P7842669097513433991

`ogf(1/(1-21x+154x^2-456x^3+448x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025971

/-- `ogf(1/(1-21x+154x^2-456x^3+448x^4))` -/
def P7842669097513433991.Spec : Prop :=
  ∀ n, P7842669097513433991.a n = A025971 n

theorem P7842669097513433991.correct : P7842669097513433991.Spec := by
  intro n
  simp only [A025971]

end A025971

/-! ## A025971.P4364182827464322040

`(4^(n+1)-2^(n+1))/2+15*a(n-1)-56*a(n-2)` with `a(0)=1, a(1)=21`
-/

namespace A025971.P4364182827464322040
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 21] fun n a =>
  ((4 ^ (n + 1) : ℤ) - (2 ^ (n + 1) : ℤ) : ℚ) / 2 + 15 * a (n - 1) - 56 * a (n - 2)

end

end A025971.P4364182827464322040

namespace A025971

/-- `(4^(n+1)-2^(n+1))/2+15*a(n-1)-56*a(n-2)` -/
def P4364182827464322040.Spec : Prop :=
  ∀ n, P4364182827464322040.a n = (A025971 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P4364182827464322040.correct : P4364182827464322040.Spec := by
  sequence_tactic Tactics.generating_function [A025971] [A025971.P4364182827464322040.a, A025971.P7842669097513433991.a] [] {numerator := [1], denominator := [1, -21, 154, -456, 448], expansion := "canonical", seeds := 2, shifts := [1, 2], features := ["zpow"]}

end A025971

/-! ## A025971.P5912049062039141621

`(5*8^(n+2)-7^(n+3)+10*4^(n+1)-2^(n+1))/15`
-/

namespace A025971.P5912049062039141621
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((5 * 8 ^ (n + 2) : ℤ) - (7 ^ (n + 3) : ℤ) + (10 * 4 ^ (n + 1) : ℤ) - (2 ^ (n + 1) : ℤ) : ℚ) / 15

end

end A025971.P5912049062039141621

namespace A025971

/-- `(5*8^(n+2)-7^(n+3)+10*4^(n+1)-2^(n+1))/15` -/
def P5912049062039141621.Spec : Prop :=
  ∀ n, P5912049062039141621.a n = (A025971 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P5912049062039141621.correct : P5912049062039141621.Spec := by
  sequence_tactic Tactics.generating_function [A025971] [A025971.P5912049062039141621.a, A025971.P7842669097513433991.a] [] {numerator := [1], denominator := [1, -21, 154, -456, 448], expansion := "canonical", features := ["zpow"]}

end A025971

/-! ## A025971.P3374142656965574172

`a(n-1)+A019512(n)+a(n-1)` with `a(0)=1`
-/

namespace A025971.P3374142656965574172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A019512 n + a (n - 1))

end

end A025971.P3374142656965574172

namespace A025971

/-- `a(n-1)+A019512(n)+a(n-1)` -/
def P3374142656965574172.Spec : Prop :=
  ∀ n, P3374142656965574172.a n = A025971 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3374142656965574172.correct : P3374142656965574172.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025971] [A025971.P3374142656965574172.a, A025971.P7842669097513433991.a] [A019512, A019512.P1587780609796284522.a]

end A025971

/-! ## A025971.P5208331853719307113

`2*A016311(n)-A016285(n)`
-/

namespace A025971.P5208331853719307113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016311 n - A016285 n

end

end A025971.P5208331853719307113

namespace A025971

/-- `2*A016311(n)-A016285(n)` -/
def P5208331853719307113.Spec : Prop :=
  ∀ n, P5208331853719307113.a n = A025971 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5208331853719307113.correct : P5208331853719307113.Spec := by
  sequence_tactic Tactics.common_recurrence [A025971] [A025971.P5208331853719307113.a, A025971.P7842669097513433991.a] [A016285, A016285.P10250052277916323569.a, A016311, A016311.P7022180125595213816.a] {expansion := "canonical", numerator := [1], denominator := [1, -21, 154, -456, 448], common := [1, -21, 154, -456, 448], part := [1, -21, 154, -456, 448], cofactor := [1], base := 4, partial_sum := 0, terms := [[[1], [1, -13, 50, -56], [1, -8], 0, 0, []], [[1], [1, -17, 86, -112], [1, -4], 0, 0, []]]}

end A025971

/-! ## A025971.P360825080626527995

`2*A025966(n)-A025965(n)`
-/

namespace A025971.P360825080626527995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025966 n - A025965 n

end

end A025971.P360825080626527995

namespace A025971

/-- `2*A025966(n)-A025965(n)` -/
def P360825080626527995.Spec : Prop :=
  ∀ n, P360825080626527995.a n = A025971 n

/-- Found by the tactic `common_recurrence`. -/
theorem P360825080626527995.correct : P360825080626527995.Spec := by
  sequence_tactic Tactics.common_recurrence [A025971] [A025971.P360825080626527995.a, A025971.P7842669097513433991.a] [A025965, A025965.P5113574865928377612.a, A025966, A025966.P8109251221758973105.a] {expansion := "canonical", numerator := [1], denominator := [1, -21, 154, -456, 448], common := [1, -40, 681, -6426, 36636, -128760, 271424, -312704, 150528], part := [1, -40, 681, -6426, 36636, -128760, 271424, -312704, 150528], cofactor := [1, -19, 128, -356, 336], base := 8, partial_sum := 0, terms := [[[1], [1, -19, 128, -356, 336], [1, -21, 154, -456, 448], 0, 0, []], [[1], [1, -20, 140, -400, 384], [1, -20, 141, -406, 392], 0, 0, []]]}

end A025971

/-! ## A025971.P15890415188768211530

`A016290(n+1)-A016285(n+1)`
-/

namespace A025971.P15890415188768211530
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016290 (n + 1) - A016285 (n + 1)

end

end A025971.P15890415188768211530

namespace A025971

/-- `A016290(n+1)-A016285(n+1)` -/
def P15890415188768211530.Spec : Prop :=
  ∀ n, P15890415188768211530.a n = A025971 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15890415188768211530.correct : P15890415188768211530.Spec := by
  sequence_tactic Tactics.common_recurrence [A025971] [A025971.P15890415188768211530.a, A025971.P7842669097513433991.a] [A016285, A016285.P10250052277916323569.a, A016290, A016290.P7348309858514203977.a] {expansion := "canonical", numerator := [1], denominator := [1, -21, 154, -456, 448], common := [1, -21, 154, -456, 448], part := [1, -21, 154, -456, 448], cofactor := [1], base := 4, partial_sum := 0, terms := [[[1], [1, -13, 50, -56], [1, -8], 1, 0, []], [[1], [1, -14, 56, -64], [1, -7], 1, 0, []]]}

end A025971

/-! ## A025971.P14895292247803381419

`A025960(n)+A025987(n)-A025965(n)`
-/

namespace A025971.P14895292247803381419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025960 n + (A025987 n - A025965 n)

end

end A025971.P14895292247803381419

namespace A025971

/-- `A025960(n)+A025987(n)-A025965(n)` -/
def P14895292247803381419.Spec : Prop :=
  ∀ n, P14895292247803381419.a n = A025971 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14895292247803381419.correct : P14895292247803381419.Spec := by
  sequence_tactic Tactics.common_recurrence [A025971] [A025971.P14895292247803381419.a, A025971.P7842669097513433991.a] [A025960, A025960.P3532011996270707064.a, A025965, A025965.P5113574865928377612.a, A025987, A025987.P5637967950194534393.a] {expansion := "canonical", numerator := [1], denominator := [1, -21, 154, -456, 448], common := [1, -59, 1567, -24749, 258616, -1881584, 9762464, -36352624, 96308288, -176833792, 213392384, -151846912, 48168960], part := [1, -59, 1567, -24749, 258616, -1881584, 9762464, -36352624, 96308288, -176833792, 213392384, -151846912, 48168960], cofactor := [1, -38, 615, -5526, 30084, -101352, 205760, -229504, 107520], base := 12, partial_sum := 0, terms := [[[1], [1, -19, 126, -344, 320], [1, -40, 681, -6426, 36636, -128760, 271424, -312704, 150528], 0, 0, []], [[1], [1, -19, 128, -356, 336], [1, -40, 679, -6372, 36060, -125664, 262592, -300032, 143360], 0, 0, []], [[1], [1, -21, 156, -476, 480], [1, -38, 613, -5472, 29508, -98256, 196928, -216832, 100352], 0, 0, []]]}

end A025971

/-! ## A025971.P12873878687111388603

`2*A025977(n)-A028006(n)`
-/

namespace A025971.P12873878687111388603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025977 n - A028006 n

end

end A025971.P12873878687111388603

namespace A025971

/-- `2*A025977(n)-A028006(n)` -/
def P12873878687111388603.Spec : Prop :=
  ∀ n, P12873878687111388603.a n = A025971 n

end A025971

/-!
# A025972: Expansion of 1/((1-2*x)*(1-4*x)*(1-7*x)*(1-9*x)).

The programs for A025972, the canonical program `A025972.P1650319519629071089` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025972 has offset 0).

The definition of A025972 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-22x+167x^2-506x^3+504x^4))` (program `A025972.P1650319519629071089`, by `A025972.P1650319519629071089.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025972.P2133141715032311993

`(4^(n+1)-2^(n+1))/2+16*a(n-1)-63*a(n-2)` with `a(0)=1, a(1)=22`
-/

namespace A025972.P2133141715032311993
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 22] fun n a =>
  ((4 ^ (n + 1) : ℤ) - (2 ^ (n + 1) : ℤ) : ℚ) / 2 + 16 * a (n - 1) - 63 * a (n - 2)

end

end A025972.P2133141715032311993

namespace A025972

/-- `(4^(n+1)-2^(n+1))/2+16*a(n-1)-63*a(n-2)` -/
def P2133141715032311993.Spec : Prop :=
  ∀ n, P2133141715032311993.a n = (A025972 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P2133141715032311993.correct : P2133141715032311993.Spec := by
  sequence_tactic Tactics.generating_function [A025972] [A025972.P2133141715032311993.a, A025972.P1650319519629071089.a] [] {numerator := [1], denominator := [1, -22, 167, -506, 504], expansion := "canonical", seeds := 2, shifts := [1, 2], features := ["zpow"]}

end A025972

/-! ## A025972.P1650319519629071089

`ogf(1/(1-22x+167x^2-506x^3+504x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025972

/-- `ogf(1/(1-22x+167x^2-506x^3+504x^4))` -/
def P1650319519629071089.Spec : Prop :=
  ∀ n, P1650319519629071089.a n = A025972 n

theorem P1650319519629071089.correct : P1650319519629071089.Spec := by
  intro n
  simp only [A025972]

end A025972

/-! ## A025972.P8970034348670392148

`A019613(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A025972.P8970034348670392148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A019613 n + 2 * a (n - 1)

end

end A025972.P8970034348670392148

namespace A025972

/-- `A019613(n)+2*a(n-1)` -/
def P8970034348670392148.Spec : Prop :=
  ∀ n, P8970034348670392148.a n = A025972 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8970034348670392148.correct : P8970034348670392148.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025972] [A025972.P8970034348670392148.a, A025972.P1650319519629071089.a] [A019613, A019613.P7805268830255396809.a]

end A025972

/-! ## A025972.P9976833616660641632

`2*A021229(n)-A021084(n)`
-/

namespace A025972.P9976833616660641632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021229 n - A021084 n

end

end A025972.P9976833616660641632

namespace A025972

/-- `2*A021229(n)-A021084(n)` -/
def P9976833616660641632.Spec : Prop :=
  ∀ n, P9976833616660641632.a n = A025972 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9976833616660641632.correct : P9976833616660641632.Spec := by
  sequence_tactic Tactics.common_recurrence [A025972] [A025972.P9976833616660641632.a, A025972.P1650319519629071089.a] [A021084, A021084.P18326648266188707244.a, A021229, A021229.P11328576648863332156.a] {expansion := "canonical", numerator := [1], denominator := [1, -22, 167, -506, 504], common := [1, -38, 596, -5006, 24479, -70988, 118636, -103968, 36288], part := [1, -38, 596, -5006, 24479, -70988, 118636, -103968, 36288], cofactor := [1, -16, 77, -134, 72], base := 8, partial_sum := 0, terms := [[[1], [1, -16, 77, -134, 72], [1, -22, 167, -506, 504], 0, 0, []], [[1], [1, -19, 113, -221, 126], [1, -19, 122, -320, 288], 0, 0, []]]}

end A025972

/-! ## A025972.P11386068433284739090

`2*A025961(n)-A025959(n)`
-/

namespace A025972.P11386068433284739090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025961 n - A025959 n

end

end A025972.P11386068433284739090

namespace A025972

/-- `2*A025961(n)-A025959(n)` -/
def P11386068433284739090.Spec : Prop :=
  ∀ n, P11386068433284739090.a n = A025972 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11386068433284739090.correct : P11386068433284739090.Spec := by
  sequence_tactic Tactics.common_recurrence [A025972] [A025972.P11386068433284739090.a, A025972.P1650319519629071089.a] [A025959, A025959.P5075423728799466021.a, A025961, A025961.P4097358069495997664.a] {expansion := "canonical", numerator := [1], denominator := [1, -22, 167, -506, 504], common := [1, -40, 678, -6348, 35829, -124524, 259556, -295904, 141120], part := [1, -40, 678, -6348, 35829, -124524, 259556, -295904, 141120], cofactor := [1, -18, 115, -306, 280], base := 8, partial_sum := 0, terms := [[[1], [1, -18, 115, -306, 280], [1, -22, 167, -506, 504], 0, 0, []], [[1], [1, -20, 137, -382, 360], [1, -20, 141, -406, 392], 0, 0, []]]}

end A025972

/-! ## A025972.P15089131202569713667

`(A025976(n)+A025971(n))/2`
-/

namespace A025972.P15089131202569713667
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A025976 n + A025971 n : ℚ) / 2

end

end A025972.P15089131202569713667

namespace A025972

/-- `(A025976(n)+A025971(n))/2` -/
def P15089131202569713667.Spec : Prop :=
  ∀ n, P15089131202569713667.a n = (A025972 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P15089131202569713667.correct : P15089131202569713667.Spec := by
  sequence_tactic Tactics.common_recurrence [A025972] [A025972.P15089131202569713667.a, A025972.P1650319519629071089.a] [A025971, A025971.P7842669097513433991.a, A025976, A025976.P16845304846366393094.a] {expansion := "canonical", numerator := [1], denominator := [1, -22, 167, -506, 504], common := [1, -43, 783, -7857, 47328, -174516, 383168, -456512, 225792], part := [1, -43, 783, -7857, 47328, -174516, 383168, -456512, 225792], cofactor := [1, -21, 154, -456, 448], base := 8, partial_sum := 0, terms := [[[1], [1, -21, 154, -456, 448], [1, -22, 167, -506, 504], 0, 0, []], [[1], [1, -23, 182, -568, 576], [1, -20, 141, -406, 392], 0, 0, []]]}

end A025972

/-! ## A025972.P11750463659562144285

`(A016291(n+1)-A016285(n+1))/2`
-/

namespace A025972.P11750463659562144285
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016291 (n + 1) - A016285 (n + 1) : ℚ) / 2

end

end A025972.P11750463659562144285

namespace A025972

/-- `(A016291(n+1)-A016285(n+1))/2` -/
def P11750463659562144285.Spec : Prop :=
  ∀ n, P11750463659562144285.a n = (A025972 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P11750463659562144285.correct : P11750463659562144285.Spec := by
  sequence_tactic Tactics.common_recurrence [A025972] [A025972.P11750463659562144285.a, A025972.P1650319519629071089.a] [A016285, A016285.P10250052277916323569.a, A016291, A016291.P9334884809034888499.a] {expansion := "canonical", numerator := [1], denominator := [1, -22, 167, -506, 504], common := [1, -22, 167, -506, 504], part := [1, -22, 167, -506, 504], cofactor := [1], base := 4, partial_sum := 0, terms := [[[1], [1, -13, 50, -56], [1, -9], 1, 0, []], [[1], [1, -15, 62, -72], [1, -7], 1, 0, []]]}

end A025972

/-! ## A025972.P9844317838001051397

`2*A025974(n)-A025981(n)`
-/

namespace A025972.P9844317838001051397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025974 n - A025981 n

end

end A025972.P9844317838001051397

namespace A025972

/-- `2*A025974(n)-A025981(n)` -/
def P9844317838001051397.Spec : Prop :=
  ∀ n, P9844317838001051397.a n = A025972 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9844317838001051397.correct : P9844317838001051397.Spec := by
  sequence_tactic Tactics.common_recurrence [A025972] [A025972.P9844317838001051397.a, A025972.P1650319519629071089.a] [A025974, A025974.P15065351837245738236.a, A025981, A025981.P12029615965630219693.a] {expansion := "canonical", numerator := [1], denominator := [1, -22, 167, -506, 504], common := [1, -46, 888, -9366, 58827, -224508, 506780, -617120, 310464], part := [1, -46, 888, -9366, 58827, -224508, 506780, -617120, 310464], cofactor := [1, -24, 193, -606, 616], base := 8, partial_sum := 0, terms := [[[1], [1, -24, 193, -606, 616], [1, -22, 167, -506, 504], 0, 0, []], [[1], [1, -26, 227, -754, 792], [1, -20, 141, -406, 392], 0, 0, []]]}

end A025972

/-!
# A025973: Expansion of 1/((1-2*x)*(1-4*x)*(1-7*x)*(1-10*x)).

The programs for A025973, the canonical program `A025973.P12335810758366524698` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025973 has offset 0).

The definition of A025973 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-23x+180x^2-556x^3+560x^4))` (program `A025973.P12335810758366524698`, by `A025973.P12335810758366524698.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025973.P12335810758366524698

`ogf(1/(1-23x+180x^2-556x^3+560x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025973

/-- `ogf(1/(1-23x+180x^2-556x^3+560x^4))` -/
def P12335810758366524698.Spec : Prop :=
  ∀ n, P12335810758366524698.a n = A025973 n

theorem P12335810758366524698.correct : P12335810758366524698.Spec := by
  intro n
  simp only [A025973]

end A025973

/-! ## A025973.P16327038614990069528

`(4^(n+1)-2^(n+1))/2+17*a(n-1)-70*a(n-2)` with `a(0)=1, a(1)=23`
-/

namespace A025973.P16327038614990069528
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 23] fun n a =>
  ((4 ^ (n + 1) : ℤ) - (2 ^ (n + 1) : ℤ) : ℚ) / 2 + 17 * a (n - 1) - 70 * a (n - 2)

end

end A025973.P16327038614990069528

namespace A025973

/-- `(4^(n+1)-2^(n+1))/2+17*a(n-1)-70*a(n-2)` -/
def P16327038614990069528.Spec : Prop :=
  ∀ n, P16327038614990069528.a n = (A025973 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P16327038614990069528.correct : P16327038614990069528.Spec := by
  sequence_tactic Tactics.generating_function [A025973] [A025973.P16327038614990069528.a, A025973.P12335810758366524698.a] [] {numerator := [1], denominator := [1, -23, 180, -556, 560], expansion := "canonical", seeds := 2, shifts := [1, 2], features := ["zpow"]}

end A025973

/-! ## A025973.P11749621094350866506

`A019618(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A025973.P11749621094350866506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A019618 n + 2 * a (n - 1)

end

end A025973.P11749621094350866506

namespace A025973

/-- `A019618(n)+2*a(n-1)` -/
def P11749621094350866506.Spec : Prop :=
  ∀ n, P11749621094350866506.a n = A025973 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11749621094350866506.correct : P11749621094350866506.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025973] [A025973.P11749621094350866506.a, A025973.P12335810758366524698.a] [A019618, A019618.P17771959360364056164.a]

end A025973

/-! ## A025973.P7230637189288097508

`A016285(n)+11*a(n-1)-a(n-1)` with `a(0)=1`
-/

namespace A025973.P7230637189288097508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016285 n + 11 * a (n - 1) - a (n - 1)

end

end A025973.P7230637189288097508

namespace A025973

/-- `A016285(n)+11*a(n-1)-a(n-1)` -/
def P7230637189288097508.Spec : Prop :=
  ∀ n, P7230637189288097508.a n = A025973 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7230637189288097508.correct : P7230637189288097508.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025973] [A025973.P7230637189288097508.a, A025973.P12335810758366524698.a] [A016285, A016285.P10250052277916323569.a]

end A025973

/-! ## A025973.P15069431621342355075

`2*A021234(n)-A021092(n)`
-/

namespace A025973.P15069431621342355075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021234 n - A021092 n

end

end A025973.P15069431621342355075

namespace A025973

/-- `2*A021234(n)-A021092(n)` -/
def P15069431621342355075.Spec : Prop :=
  ∀ n, P15069431621342355075.a n = A025973 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15069431621342355075.correct : P15069431621342355075.Spec := by
  sequence_tactic Tactics.common_recurrence [A025973] [A025973.P15069431621342355075.a, A025973.P12335810758366524698.a] [A021092, A021092.P7941050826969412147.a, A021234, A021234.P15410938248954583349.a] {expansion := "canonical", numerator := [1], denominator := [1, -23, 180, -556, 560], common := [1, -40, 655, -5696, 28616, -84704, 143728, -127360, 44800], part := [1, -40, 655, -5696, 28616, -84704, 143728, -127360, 44800], cofactor := [1, -17, 84, -148, 80], base := 8, partial_sum := 0, terms := [[[1], [1, -17, 84, -148, 80], [1, -23, 180, -556, 560], 0, 0, []], [[1], [1, -20, 123, -244, 140], [1, -20, 132, -352, 320], 0, 0, []]]}

end A025973

/-! ## A025973.P6371261134618735966

`A021092(n)+A021234(n)-A021079(n)`
-/

namespace A025973.P6371261134618735966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021092 n + (A021234 n - A021079 n)

end

end A025973.P6371261134618735966

namespace A025973

/-- `A021092(n)+A021234(n)-A021079(n)` -/
def P6371261134618735966.Spec : Prop :=
  ∀ n, P6371261134618735966.a n = A025973 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6371261134618735966.correct : P6371261134618735966.Spec := by
  sequence_tactic Tactics.common_recurrence [A025973] [A025973.P6371261134618735966.a, A025973.P12335810758366524698.a] [A021079, A021079.P17985615466560573406.a, A021092, A021092.P7941050826969412147.a, A021234, A021234.P15410938248954583349.a] {expansion := "canonical", numerator := [1], denominator := [1, -23, 180, -556, 560], common := [1, -37, 565, -4631, 22178, -63236, 104296, -90496, 31360], part := [1, -37, 565, -4631, 22178, -63236, 104296, -90496, 31360], cofactor := [1, -14, 63, -106, 56], base := 8, partial_sum := 0, terms := [[[1], [1, -14, 63, -106, 56], [1, -23, 180, -556, 560], 0, 0, []], [[1], [1, -17, 84, -148, 80], [1, -20, 141, -406, 392], 0, 0, []], [[1], [1, -20, 123, -244, 140], [1, -17, 102, -256, 224], 0, 0, []]]}

end A025973

/-! ## A025973.P17574742350683515867

`A021268(n)+A021854(n)-A021224(n)`
-/

namespace A025973.P17574742350683515867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021268 n + (A021854 n - A021224 n)

end

end A025973.P17574742350683515867

namespace A025973

/-- `A021268(n)+A021854(n)-A021224(n)` -/
def P17574742350683515867.Spec : Prop :=
  ∀ n, P17574742350683515867.a n = A025973 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17574742350683515867.correct : P17574742350683515867.Spec := by
  sequence_tactic Tactics.common_recurrence [A025973] [A025973.P17574742350683515867.a, A025973.P12335810758366524698.a] [A021224, A021224.P759418163543006549.a, A021268, A021268.P2729354166550572141.a, A021854, A021854.P7124006697052963040.a] {expansion := "canonical", numerator := [1], denominator := [1, -23, 180, -556, 560], common := [1, -41, 697, -6363, 33774, -105564, 187928, -173152, 62720], part := [1, -41, 697, -6363, 33774, -105564, 187928, -173152, 62720], cofactor := [1, -18, 103, -198, 112], base := 8, partial_sum := 0, terms := [[[1], [1, -18, 103, -198, 112], [1, -23, 180, -556, 560], 0, 0, []], [[1], [1, -21, 136, -276, 160], [1, -20, 141, -406, 392], 0, 0, []], [[1], [1, -20, 135, -340, 224], [1, -21, 142, -348, 280], 0, 0, []]]}

end A025973

/-! ## A025973.P18053429236610517486

`(A028040(n)+A025945(n))/2`
-/

namespace A025973.P18053429236610517486
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028040 n + A025945 n : ℚ) / 2

end

end A025973.P18053429236610517486

namespace A025973

/-- `(A028040(n)+A025945(n))/2` -/
def P18053429236610517486.Spec : Prop :=
  ∀ n, P18053429236610517486.a n = (A025973 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P18053429236610517486.correct : P18053429236610517486.Spec := by
  sequence_tactic Tactics.common_recurrence [A025973] [A025973.P18053429236610517486.a, A025973.P12335810758366524698.a] [A025945, A025945.P11866499576573147729.a, A028040, A028040.P15922013713485264157.a] {expansion := "canonical", numerator := [1], denominator := [1, -23, 180, -556, 560], common := [1, -45, 847, -8671, 52588, -192856, 417072, -486640, 235200], part := [1, -45, 847, -8671, 52588, -192856, 417072, -486640, 235200], cofactor := [1, -22, 161, -452, 420], base := 8, partial_sum := 0, terms := [[[1], [1, -22, 161, -452, 420], [1, -23, 180, -556, 560], 0, 0, []], [[1], [1, -24, 201, -694, 840], [1, -21, 142, -348, 280], 0, 0, []]]}

end A025973

/-! ## A025973.P5565608416590331249

`2*A021894(n)-A021324(n)`
-/

namespace A025973.P5565608416590331249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021894 n - A021324 n

end

end A025973.P5565608416590331249

namespace A025973

/-- `2*A021894(n)-A021324(n)` -/
def P5565608416590331249.Spec : Prop :=
  ∀ n, P5565608416590331249.a n = A025973 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5565608416590331249.correct : P5565608416590331249.Spec := by
  sequence_tactic Tactics.common_recurrence [A025973] [A025973.P5565608416590331249.a, A025973.P12335810758366524698.a] [A021324, A021324.P10372275001688117466.a, A021894, A021894.P13642981273066872909.a] {expansion := "canonical", numerator := [1], denominator := [1, -23, 180, -556, 560], common := [1, -48, 943, -9784, 57832, -196768, 373104, -359680, 134400], part := [1, -48, 943, -9784, 57832, -196768, 373104, -359680, 134400], cofactor := [1, -25, 188, -404, 240], base := 8, partial_sum := 0, terms := [[[1], [1, -25, 188, -404, 240], [1, -23, 180, -556, 560], 0, 0, []], [[1], [1, -24, 183, -496, 336], [1, -24, 184, -480, 400], 0, 0, []]]}

end A025973

/-! ## A025973.P5449699927134367326

`A021854(n)+A024440(n)-A021324(n)`
-/

namespace A025973.P5449699927134367326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021854 n + (A024440 n - A021324 n)

end

end A025973.P5449699927134367326

namespace A025973

/-- `A021854(n)+A024440(n)-A021324(n)` -/
def P5449699927134367326.Spec : Prop :=
  ∀ n, P5449699927134367326.a n = A025973 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5449699927134367326.correct : P5449699927134367326.Spec := by
  sequence_tactic Tactics.common_recurrence [A025973] [A025973.P5449699927134367326.a, A025973.P12335810758366524698.a] [A021324, A021324.P10372275001688117466.a, A021854, A021854.P7124006697052963040.a, A024440, A024440.P8289000871777256658.a] {expansion := "canonical", numerator := [1], denominator := [1, -23, 180, -556, 560], common := [1, -68, 2038, -35464, 397361, -3005620, 15653576, -56239936, 137552528, -222176192, 224010496, -126264320, 30105600], part := [1, -68, 2038, -35464, 397361, -3005620, 15653576, -56239936, 137552528, -222176192, 224010496, -126264320, 30105600], cofactor := [1, -45, 823, -7879, 42424, -128860, 211872, -172096, 53760], base := 12, partial_sum := 0, terms := [[[1], [1, -25, 188, -404, 240], [1, -43, 775, -7601, 44024, -152612, 304960, -314944, 125440], 0, 0, []], [[1], [1, -20, 135, -340, 224], [1, -48, 943, -9784, 57832, -196768, 373104, -359680, 134400], 0, 0, []], [[1], [1, -28, 263, -908, 672], [1, -40, 655, -5696, 28616, -84704, 143728, -127360, 44800], 0, 0, []]]}

end A025973

/-!
# A025974: Expansion of 1/((1-2*x)*(1-4*x)*(1-7*x)*(1-11*x)).

The programs for A025974, the canonical program `A025974.P15065351837245738236` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025974 has offset 0).

The definition of A025974 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-24x+193x^2-606x^3+616x^4))` (program `A025974.P15065351837245738236`, by `A025974.P15065351837245738236.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025974.P8953226084861857999

`(4^(n+1)-2^(n+1))/2+18*a(n-1)-77*a(n-2)` with `a(0)=1, a(1)=24`
-/

namespace A025974.P8953226084861857999
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 24] fun n a =>
  ((4 ^ (n + 1) : ℤ) - (2 ^ (n + 1) : ℤ) : ℚ) / 2 + 18 * a (n - 1) - 77 * a (n - 2)

end

end A025974.P8953226084861857999

namespace A025974

/-- `(4^(n+1)-2^(n+1))/2+18*a(n-1)-77*a(n-2)` -/
def P8953226084861857999.Spec : Prop :=
  ∀ n, P8953226084861857999.a n = (A025974 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P8953226084861857999.correct : P8953226084861857999.Spec := by
  sequence_tactic Tactics.generating_function [A025974] [A025974.P8953226084861857999.a, A025974.P15065351837245738236.a] [] {numerator := [1], denominator := [1, -24, 193, -606, 616], expansion := "canonical", seeds := 2, shifts := [1, 2], features := ["zpow"]}

end A025974

/-! ## A025974.P15065351837245738236

`ogf(1/(1-24x+193x^2-606x^3+616x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025974

/-- `ogf(1/(1-24x+193x^2-606x^3+616x^4))` -/
def P15065351837245738236.Spec : Prop :=
  ∀ n, P15065351837245738236.a n = A025974 n

theorem P15065351837245738236.correct : P15065351837245738236.Spec := by
  intro n
  simp only [A025974]

end A025974

/-! ## A025974.P18167515997229356240

`A016285(n)+11*a(n-1)` with `a(0)=1`
-/

namespace A025974.P18167515997229356240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016285 n + 11 * a (n - 1)

end

end A025974.P18167515997229356240

namespace A025974

/-- `A016285(n)+11*a(n-1)` -/
def P18167515997229356240.Spec : Prop :=
  ∀ n, P18167515997229356240.a n = A025974 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18167515997229356240.correct : P18167515997229356240.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025974] [A025974.P18167515997229356240.a, A025974.P15065351837245738236.a] [A016285, A016285.P10250052277916323569.a]

end A025974

/-! ## A025974.P6998449231174034527

`a(n-1)+A019623(n)+a(n-1)` with `a(0)=1`
-/

namespace A025974.P6998449231174034527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A019623 n + a (n - 1))

end

end A025974.P6998449231174034527

namespace A025974

/-- `a(n-1)+A019623(n)+a(n-1)` -/
def P6998449231174034527.Spec : Prop :=
  ∀ n, P6998449231174034527.a n = A025974 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6998449231174034527.correct : P6998449231174034527.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025974] [A025974.P6998449231174034527.a, A025974.P15065351837245738236.a] [A019623, A019623.P5270057527989260971.a]

end A025974

/-! ## A025974.P8066133906083847106

`2*A021244(n)-A021094(n)`
-/

namespace A025974.P8066133906083847106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021244 n - A021094 n

end

end A025974.P8066133906083847106

namespace A025974

/-- `2*A021244(n)-A021094(n)` -/
def P8066133906083847106.Spec : Prop :=
  ∀ n, P8066133906083847106.a n = A025974 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8066133906083847106.correct : P8066133906083847106.Spec := by
  sequence_tactic Tactics.common_recurrence [A025974] [A025974.P8066133906083847106.a, A025974.P15065351837245738236.a] [A021094, A021094.P4765106529237059451.a, A021244, A021244.P14968163150115551335.a] {expansion := "canonical", numerator := [1], denominator := [1, -24, 193, -606, 616], common := [1, -42, 716, -6426, 33063, -99612, 171212, -153120, 54208], part := [1, -42, 716, -6426, 33063, -99612, 171212, -153120, 54208], cofactor := [1, -18, 91, -162, 88], base := 8, partial_sum := 0, terms := [[[1], [1, -18, 91, -162, 88], [1, -24, 193, -606, 616], 0, 0, []], [[1], [1, -21, 133, -267, 154], [1, -21, 142, -384, 352], 0, 0, []]]}

end A025974

/-! ## A025974.P1330916565689540799

`(A025981(n)+A025972(n))/2`
-/

namespace A025974.P1330916565689540799
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A025981 n + A025972 n : ℚ) / 2

end

end A025974.P1330916565689540799

namespace A025974

/-- `(A025981(n)+A025972(n))/2` -/
def P1330916565689540799.Spec : Prop :=
  ∀ n, P1330916565689540799.a n = (A025974 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P1330916565689540799.correct : P1330916565689540799.Spec := by
  sequence_tactic Tactics.common_recurrence [A025974] [A025974.P1330916565689540799.a, A025974.P15065351837245738236.a] [A025972, A025972.P1650319519629071089.a, A025981, A025981.P12029615965630219693.a] {expansion := "canonical", numerator := [1], denominator := [1, -24, 193, -606, 616], common := [1, -46, 888, -9366, 58827, -224508, 506780, -617120, 310464], part := [1, -46, 888, -9366, 58827, -224508, 506780, -617120, 310464], cofactor := [1, -22, 167, -506, 504], base := 8, partial_sum := 0, terms := [[[1], [1, -22, 167, -506, 504], [1, -24, 193, -606, 616], 0, 0, []], [[1], [1, -26, 227, -754, 792], [1, -20, 141, -406, 392], 0, 0, []]]}

end A025974

/-! ## A025974.P1576873276476788207

`(A028041(n)+A025946(n))/2`
-/

namespace A025974.P1576873276476788207
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028041 n + A025946 n : ℚ) / 2

end

end A025974.P1576873276476788207

namespace A025974

/-- `(A028041(n)+A025946(n))/2` -/
def P1576873276476788207.Spec : Prop :=
  ∀ n, P1576873276476788207.a n = (A025974 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P1576873276476788207.correct : P1576873276476788207.Spec := by
  sequence_tactic Tactics.common_recurrence [A025974] [A025974.P1576873276476788207.a, A025974.P15065351837245738236.a] [A025946, A025946.P9825712097474966841.a, A028041, A028041.P9924817263273570542.a] {expansion := "canonical", numerator := [1], denominator := [1, -24, 193, -606, 616], common := [1, -47, 918, -9690, 60237, -225243, 494492, -583660, 284592], part := [1, -47, 918, -9690, 60237, -225243, 494492, -583660, 284592], cofactor := [1, -23, 173, -493, 462], base := 8, partial_sum := 0, terms := [[[1], [1, -23, 173, -493, 462], [1, -24, 193, -606, 616], 0, 0, []], [[1], [1, -25, 215, -755, 924], [1, -22, 153, -380, 308], 0, 0, []]]}

end A025974

/-! ## A025974.P7496910769856469954

`A025965(n)+A028133(n)-A025969(n)`
-/

namespace A025974.P7496910769856469954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025965 n + (A028133 n - A025969 n)

end

end A025974.P7496910769856469954

namespace A025974

/-- `A025965(n)+A028133(n)-A025969(n)` -/
def P7496910769856469954.Spec : Prop :=
  ∀ n, P7496910769856469954.a n = A025974 n

end A025974

/-!
# A025975: Expansion of 1/((1-2*x)*(1-4*x)*(1-7*x)*(1-12*x)).

The programs for A025975, the canonical program `A025975.P14759101147600351000` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025975 has offset 0).

The definition of A025975 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-25x+206x^2-656x^3+672x^4))` (program `A025975.P14759101147600351000`, by `A025975.P14759101147600351000.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025975.P14759101147600351000

`ogf(1/(1-25x+206x^2-656x^3+672x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025975

/-- `ogf(1/(1-25x+206x^2-656x^3+672x^4))` -/
def P14759101147600351000.Spec : Prop :=
  ∀ n, P14759101147600351000.a n = A025975 n

theorem P14759101147600351000.correct : P14759101147600351000.Spec := by
  intro n
  simp only [A025975]

end A025975

/-! ## A025975.P6731233389770924861

`(4^(n+1)-2^(n+1))/2+19*a(n-1)-84*a(n-2)` with `a(0)=1, a(1)=25`
-/

namespace A025975.P6731233389770924861
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 25] fun n a =>
  ((4 ^ (n + 1) : ℤ) - (2 ^ (n + 1) : ℤ) : ℚ) / 2 + 19 * a (n - 1) - 84 * a (n - 2)

end

end A025975.P6731233389770924861

namespace A025975

/-- `(4^(n+1)-2^(n+1))/2+19*a(n-1)-84*a(n-2)` -/
def P6731233389770924861.Spec : Prop :=
  ∀ n, P6731233389770924861.a n = (A025975 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P6731233389770924861.correct : P6731233389770924861.Spec := by
  sequence_tactic Tactics.generating_function [A025975] [A025975.P6731233389770924861.a, A025975.P14759101147600351000.a] [] {numerator := [1], denominator := [1, -25, 206, -656, 672], expansion := "canonical", seeds := 2, shifts := [1, 2], features := ["zpow"]}

end A025975

/-! ## A025975.P12205893047964161687

`A019628(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A025975.P12205893047964161687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A019628 n + 2 * a (n - 1)

end

end A025975.P12205893047964161687

namespace A025975

/-- `A019628(n)+2*a(n-1)` -/
def P12205893047964161687.Spec : Prop :=
  ∀ n, P12205893047964161687.a n = A025975 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12205893047964161687.correct : P12205893047964161687.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025975] [A025975.P12205893047964161687.a, A025975.P14759101147600351000.a] [A019628, A019628.P3569422243199071373.a]

end A025975

/-! ## A025975.P17074400817564056589

`A016315(n)+4*a(n-1)` with `a(0)=1`
-/

namespace A025975.P17074400817564056589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016315 n + 4 * a (n - 1)

end

end A025975.P17074400817564056589

namespace A025975

/-- `A016315(n)+4*a(n-1)` -/
def P17074400817564056589.Spec : Prop :=
  ∀ n, P17074400817564056589.a n = A025975 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17074400817564056589.correct : P17074400817564056589.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025975] [A025975.P17074400817564056589.a, A025975.P14759101147600351000.a] [A016315, A016315.P5175093448313470322.a]

end A025975

/-! ## A025975.P5883571212505178720

`a(n-1)+A016285(n)+11*a(n-1)` with `a(0)=1`
-/

namespace A025975.P5883571212505178720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A016285 n + 11 * a (n - 1))

end

end A025975.P5883571212505178720

namespace A025975

/-- `a(n-1)+A016285(n)+11*a(n-1)` -/
def P5883571212505178720.Spec : Prop :=
  ∀ n, P5883571212505178720.a n = A025975 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5883571212505178720.correct : P5883571212505178720.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025975] [A025975.P5883571212505178720.a, A025975.P14759101147600351000.a] [A016285, A016285.P10250052277916323569.a]

end A025975

/-! ## A025975.P2706275672324980258

`7*a(n-1)+∑[A016129(n)]*A000079(n)` with `a(0)=1`
-/

namespace A025975.P2706275672324980258
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016129 n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  7 * a (n - 1) + (∑ j ∈ Finset.range (n + 1), f1 j) * A000079 n

end

end A025975.P2706275672324980258

namespace A025975

/-- `7*a(n-1)+∑[A016129(n)]*A000079(n)` -/
def P2706275672324980258.Spec : Prop :=
  ∀ n, P2706275672324980258.a n = A025975 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2706275672324980258.correct : P2706275672324980258.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025975] [A025975.P2706275672324980258.f1, A025975.P2706275672324980258.a, A025975.P14759101147600351000.a] [A000079, A000079.P10855139691139572931.a, A016129, A016129.P10937960504158751688.a]

end A025975

/-! ## A025975.P16813467941771993146

`A021254(n)+A021254(n)-A021104(n)`
-/

namespace A025975.P16813467941771993146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021254 n + (A021254 n - A021104 n)

end

end A025975.P16813467941771993146

namespace A025975

/-- `A021254(n)+A021254(n)-A021104(n)` -/
def P16813467941771993146.Spec : Prop :=
  ∀ n, P16813467941771993146.a n = A025975 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16813467941771993146.correct : P16813467941771993146.Spec := by
  sequence_tactic Tactics.common_recurrence [A025975] [A025975.P16813467941771993146.a, A025975.P14759101147600351000.a] [A021104, A021104.P2080204169722371946.a, A021254, A021254.P10160061760933465685.a] {expansion := "canonical", numerator := [1], denominator := [1, -25, 206, -656, 672], common := [1, -44, 779, -7196, 37820, -115712, 201088, -181248, 64512], part := [1, -44, 779, -7196, 37820, -115712, 201088, -181248, 64512], cofactor := [1, -19, 98, -176, 96], base := 8, partial_sum := 0, terms := [[[1], [1, -19, 98, -176, 96], [1, -25, 206, -656, 672], 0, 0, []], [[1], [1, -22, 143, -290, 168], [1, -22, 152, -416, 384], 0, 0, []]]}

end A025975

/-! ## A025975.P7032564187078373765

`2*A021254(n)-A021104(n)`
-/

namespace A025975.P7032564187078373765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021254 n - A021104 n

end

end A025975.P7032564187078373765

namespace A025975

/-- `2*A021254(n)-A021104(n)` -/
def P7032564187078373765.Spec : Prop :=
  ∀ n, P7032564187078373765.a n = A025975 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7032564187078373765.correct : P7032564187078373765.Spec := by
  sequence_tactic Tactics.common_recurrence [A025975] [A025975.P7032564187078373765.a, A025975.P14759101147600351000.a] [A021104, A021104.P2080204169722371946.a, A021254, A021254.P10160061760933465685.a] {expansion := "canonical", numerator := [1], denominator := [1, -25, 206, -656, 672], common := [1, -44, 779, -7196, 37820, -115712, 201088, -181248, 64512], part := [1, -44, 779, -7196, 37820, -115712, 201088, -181248, 64512], cofactor := [1, -19, 98, -176, 96], base := 8, partial_sum := 0, terms := [[[1], [1, -19, 98, -176, 96], [1, -25, 206, -656, 672], 0, 0, []], [[1], [1, -22, 143, -290, 168], [1, -22, 152, -416, 384], 0, 0, []]]}

end A025975

/-!
# A025976: Expansion of 1/((1-2*x)*(1-4*x)*(1-8*x)*(1-9*x)).

The programs for A025976, the canonical program `A025976.P16845304846366393094` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025976 has offset 0).

The definition of A025976 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-23x+182x^2-568x^3+576x^4))` (program `A025976.P16845304846366393094`, by `A025976.P16845304846366393094.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025976.P13751861816127513646

`(4^(n+1)-2^(n+1))/2+17*a(n-1)-72*a(n-2)` with `a(0)=1, a(1)=23`
-/

namespace A025976.P13751861816127513646
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 23] fun n a =>
  ((4 ^ (n + 1) : ℤ) - (2 ^ (n + 1) : ℤ) : ℚ) / 2 + 17 * a (n - 1) - 72 * a (n - 2)

end

end A025976.P13751861816127513646

namespace A025976

/-- `(4^(n+1)-2^(n+1))/2+17*a(n-1)-72*a(n-2)` -/
def P13751861816127513646.Spec : Prop :=
  ∀ n, P13751861816127513646.a n = (A025976 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P13751861816127513646.correct : P13751861816127513646.Spec := by
  sequence_tactic Tactics.generating_function [A025976] [A025976.P13751861816127513646.a, A025976.P16845304846366393094.a] [] {numerator := [1], denominator := [1, -23, 182, -568, 576], expansion := "canonical", seeds := 2, shifts := [1, 2], features := ["zpow"]}

end A025976

/-! ## A025976.P16845304846366393094

`ogf(1/(1-23x+182x^2-568x^3+576x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025976

/-- `ogf(1/(1-23x+182x^2-568x^3+576x^4))` -/
def P16845304846366393094.Spec : Prop :=
  ∀ n, P16845304846366393094.a n = A025976 n

theorem P16845304846366393094.correct : P16845304846366393094.Spec := by
  intro n
  simp only [A025976]

end A025976

/-! ## A025976.P6340620133028228148

`A019664(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A025976.P6340620133028228148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A019664 n + 2 * a (n - 1)

end

end A025976.P6340620133028228148

namespace A025976

/-- `A019664(n)+2*a(n-1)` -/
def P6340620133028228148.Spec : Prop :=
  ∀ n, P6340620133028228148.a n = A025976 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6340620133028228148.correct : P6340620133028228148.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025976] [A025976.P6340620133028228148.a, A025976.P16845304846366393094.a] [A019664, A019664.P7145517900530001286.a]

end A025976

/-! ## A025976.P10585802200571748431

`2*A016316(n)-A016291(n)`
-/

namespace A025976.P10585802200571748431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016316 n - A016291 n

end

end A025976.P10585802200571748431

namespace A025976

/-- `2*A016316(n)-A016291(n)` -/
def P10585802200571748431.Spec : Prop :=
  ∀ n, P10585802200571748431.a n = A025976 n

/-- Found by the tactic `common_recurrence`. -/
theorem P10585802200571748431.correct : P10585802200571748431.Spec := by
  sequence_tactic Tactics.common_recurrence [A025976] [A025976.P10585802200571748431.a, A025976.P16845304846366393094.a] [A016291, A016291.P9334884809034888499.a, A016316, A016316.P11305439540744214303.a] {expansion := "canonical", numerator := [1], denominator := [1, -23, 182, -568, 576], common := [1, -23, 182, -568, 576], part := [1, -23, 182, -568, 576], cofactor := [1], base := 4, partial_sum := 0, terms := [[[1], [1, -15, 62, -72], [1, -8], 0, 0, []], [[1], [1, -19, 106, -144], [1, -4], 0, 0, []]]}

end A025976

/-! ## A025976.P17197874464571531651

`2*A025972(n)-A025971(n)`
-/

namespace A025976.P17197874464571531651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025972 n - A025971 n

end

end A025976.P17197874464571531651

namespace A025976

/-- `2*A025972(n)-A025971(n)` -/
def P17197874464571531651.Spec : Prop :=
  ∀ n, P17197874464571531651.a n = A025976 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17197874464571531651.correct : P17197874464571531651.Spec := by
  sequence_tactic Tactics.common_recurrence [A025976] [A025976.P17197874464571531651.a, A025976.P16845304846366393094.a] [A025971, A025971.P7842669097513433991.a, A025972, A025972.P1650319519629071089.a] {expansion := "canonical", numerator := [1], denominator := [1, -23, 182, -568, 576], common := [1, -44, 819, -8388, 51468, -192864, 429248, -517120, 258048], part := [1, -44, 819, -8388, 51468, -192864, 429248, -517120, 258048], cofactor := [1, -21, 154, -456, 448], base := 8, partial_sum := 0, terms := [[[1], [1, -21, 154, -456, 448], [1, -23, 182, -568, 576], 0, 0, []], [[1], [1, -22, 167, -506, 504], [1, -22, 168, -512, 512], 0, 0, []]]}

end A025976

/-! ## A025976.P5655029237066444868

`A016291(n+1)-A016290(n+1)`
-/

namespace A025976.P5655029237066444868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016291 (n + 1) - A016290 (n + 1)

end

end A025976.P5655029237066444868

namespace A025976

/-- `A016291(n+1)-A016290(n+1)` -/
def P5655029237066444868.Spec : Prop :=
  ∀ n, P5655029237066444868.a n = A025976 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5655029237066444868.correct : P5655029237066444868.Spec := by
  sequence_tactic Tactics.common_recurrence [A025976] [A025976.P5655029237066444868.a, A025976.P16845304846366393094.a] [A016290, A016290.P7348309858514203977.a, A016291, A016291.P9334884809034888499.a] {expansion := "canonical", numerator := [1], denominator := [1, -23, 182, -568, 576], common := [1, -23, 182, -568, 576], part := [1, -23, 182, -568, 576], cofactor := [1], base := 4, partial_sum := 0, terms := [[[1], [1, -14, 56, -64], [1, -9], 1, 0, []], [[1], [1, -15, 62, -72], [1, -8], 1, 0, []]]}

end A025976

/-! ## A025976.P2846958174121820005

`2*A025977(n)-A025980(n)`
-/

namespace A025976.P2846958174121820005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025977 n - A025980 n

end

end A025976.P2846958174121820005

namespace A025976

/-- `2*A025977(n)-A025980(n)` -/
def P2846958174121820005.Spec : Prop :=
  ∀ n, P2846958174121820005.a n = A025976 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2846958174121820005.correct : P2846958174121820005.Spec := by
  sequence_tactic Tactics.common_recurrence [A025976] [A025976.P2846958174121820005.a, A025976.P16845304846366393094.a] [A025977, A025977.P4481698759197157128.a, A025980, A025980.P3993655190478875652.a] {expansion := "canonical", numerator := [1], denominator := [1, -23, 182, -568, 576], common := [1, -47, 930, -10068, 64872, -253440, 583808, -722944, 368640], part := [1, -47, 930, -10068, 64872, -253440, 583808, -722944, 368640], cofactor := [1, -24, 196, -624, 640], base := 8, partial_sum := 0, terms := [[[1], [1, -24, 196, -624, 640], [1, -23, 182, -568, 576], 0, 0, []], [[1], [1, -25, 212, -692, 720], [1, -22, 168, -512, 512], 0, 0, []]]}

end A025976

/-!
# A025977: Expansion of 1/((1-2x)(1-4x)(1-8x)(1-10x)).

The programs for A025977, the canonical program `A025977.P4481698759197157128` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025977 has offset 0).

The definition of A025977 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-24x+196x^2-624x^3+640x^4))` (program `A025977.P4481698759197157128`, by `A025977.P4481698759197157128.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025977.P4481698759197157128

`ogf(1/(1-24x+196x^2-624x^3+640x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025977

/-- `ogf(1/(1-24x+196x^2-624x^3+640x^4))` -/
def P4481698759197157128.Spec : Prop :=
  ∀ n, P4481698759197157128.a n = A025977 n

theorem P4481698759197157128.correct : P4481698759197157128.Spec := by
  intro n
  simp only [A025977]

end A025977

/-! ## A025977.P5474107670172781368

`(125*10^n-128*8^n+16*4^n-2^n)/12`
-/

namespace A025977.P5474107670172781368
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((125 * 10 ^ n : ℤ) - (128 * 8 ^ n : ℤ) + (16 * 4 ^ n : ℤ) - (2 ^ n : ℤ) : ℚ) / 12

end

end A025977.P5474107670172781368

namespace A025977

/-- `(125*10^n-128*8^n+16*4^n-2^n)/12` -/
def P5474107670172781368.Spec : Prop :=
  ∀ n, P5474107670172781368.a n = (A025977 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P5474107670172781368.correct : P5474107670172781368.Spec := by
  sequence_tactic Tactics.generating_function [A025977] [A025977.P5474107670172781368.a, A025977.P4481698759197157128.a] [] {numerator := [1], denominator := [1, -24, 196, -624, 640], expansion := "canonical", features := []}

end A025977

/-! ## A025977.P1396972182871791537

`2^n*∑[C(2^(n+1), 2)+5*a(n-1)]` with `a(0)=1`
-/

namespace A025977.P1396972182871791537
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  Nat.choose (2 ^ (n + 1)) 2 + 5 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A025977.P1396972182871791537

namespace A025977

/-- `2^n*∑[C(2^(n+1), 2)+5*a(n-1)]` -/
def P1396972182871791537.Spec : Prop :=
  ∀ n, (P1396972182871791537.a n : ℤ) = A025977 n

end A025977

/-! ## A025977.P14483867823610248858

`2^n*A021074(n)`
-/

namespace A025977.P14483867823610248858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A021074 n

end

end A025977.P14483867823610248858

namespace A025977

/-- `2^n*A021074(n)` -/
def P14483867823610248858.Spec : Prop :=
  ∀ n, P14483867823610248858.a n = A025977 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14483867823610248858.correct : P14483867823610248858.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025977] [A025977.P14483867823610248858.a, A025977.P4481698759197157128.a] [A021074, A021074.P7040385720536305455.a]

end A025977

/-! ## A025977.P15831085324016848047

`2^n*∑[A016282(n)]`
-/

namespace A025977.P15831085324016848047
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016282 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A025977.P15831085324016848047

namespace A025977

/-- `2^n*∑[A016282(n)]` -/
def P15831085324016848047.Spec : Prop :=
  ∀ n, P15831085324016848047.a n = A025977 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15831085324016848047.correct : P15831085324016848047.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025977] [A025977.P15831085324016848047.f1, A025977.P15831085324016848047.a, A025977.P4481698759197157128.a] [A016282, A016282.P13695704468692177965.a]

end A025977

/-! ## A025977.P5503453694693924242

`2^n*A304975(2*n+5)`
-/

namespace A025977.P5503453694693924242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A304975 (2 * n + 5)

end

end A025977.P5503453694693924242

namespace A025977

/-- `2^n*A304975(2*n+5)` -/
def P5503453694693924242.Spec : Prop :=
  ∀ n, P5503453694693924242.a n = A025977 n

end A025977

/-! ## A025977.P4546397036625661766

`2^n*∑[A019671(n)/2^n]`
-/

namespace A025977.P4546397036625661766
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A019671 n : ℚ) / (2 ^ n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℚ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A025977.P4546397036625661766

namespace A025977

/-- `2^n*∑[A019671(n)/2^n]` -/
def P4546397036625661766.Spec : Prop :=
  ∀ n, P4546397036625661766.a n = (A025977 n : ℚ)

end A025977

/-! ## A025977.P670674921886745711

`∑[A016282(n)]*A000079(n)`
-/

namespace A025977.P670674921886745711
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016282 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A000079 n

end

end A025977.P670674921886745711

namespace A025977

/-- `∑[A016282(n)]*A000079(n)` -/
def P670674921886745711.Spec : Prop :=
  ∀ n, P670674921886745711.a n = A025977 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P670674921886745711.correct : P670674921886745711.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025977] [A025977.P670674921886745711.f1, A025977.P670674921886745711.a, A025977.P4481698759197157128.a] [A000079, A000079.P10855139691139572931.a, A016282, A016282.P13695704468692177965.a]

end A025977

/-! ## A025977.P16245625842870901502

`2^n*record[A304975(A026741(n))^(n%2)]`
-/

namespace A025977.P16245625842870901502
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304975 (A026741 n).toNat ^ (n % 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A025977.P16245625842870901502

namespace A025977

/-- `2^n*record[A304975(A026741(n))^(n%2)]` -/
def P16245625842870901502.Spec : Prop :=
  ∀ n, P16245625842870901502.a n = A025977 n

end A025977

/-!
# A025978: Expansion of 1/((1-2x)(1-4x)(1-8x)(1-11x)).

The programs for A025978, the canonical program `A025978.P6641671398525055823` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025978 has offset 0).

The definition of A025978 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-25x+210x^2-680x^3+704x^4))` (program `A025978.P6641671398525055823`, by `A025978.P6641671398525055823.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025978.P6641671398525055823

`ogf(1/(1-25x+210x^2-680x^3+704x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025978

/-- `ogf(1/(1-25x+210x^2-680x^3+704x^4))` -/
def P6641671398525055823.Spec : Prop :=
  ∀ n, P6641671398525055823.a n = A025978 n

theorem P6641671398525055823.correct : P6641671398525055823.Spec := by
  intro n
  simp only [A025978]

end A025978

/-! ## A025978.P13408881196141603094

`A016318(n)+4*a(n-1)` with `a(0)=1`
-/

namespace A025978.P13408881196141603094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016318 n + 4 * a (n - 1)

end

end A025978.P13408881196141603094

namespace A025978

/-- `A016318(n)+4*a(n-1)` -/
def P13408881196141603094.Spec : Prop :=
  ∀ n, P13408881196141603094.a n = A025978 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13408881196141603094.correct : P13408881196141603094.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025978] [A025978.P13408881196141603094.a, A025978.P6641671398525055823.a] [A016318, A016318.P5603485510193658821.a]

end A025978

/-! ## A025978.P17192535413546713041

`a(n-1)+A019672(n)+a(n-1)` with `a(0)=1`
-/

namespace A025978.P17192535413546713041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A019672 n + a (n - 1))

end

end A025978.P17192535413546713041

namespace A025978

/-- `a(n-1)+A019672(n)+a(n-1)` -/
def P17192535413546713041.Spec : Prop :=
  ∀ n, P17192535413546713041.a n = A025978 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17192535413546713041.correct : P17192535413546713041.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025978] [A025978.P17192535413546713041.a, A025978.P6641671398525055823.a] [A019672, A019672.P2625054399577786731.a]

end A025978

/-! ## A025978.P8022371856516126085

`2*A025963(n)-A025960(n)`
-/

namespace A025978.P8022371856516126085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025963 n - A025960 n

end

end A025978.P8022371856516126085

namespace A025978

/-- `2*A025963(n)-A025960(n)` -/
def P8022371856516126085.Spec : Prop :=
  ∀ n, P8022371856516126085.a n = A025978 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8022371856516126085.correct : P8022371856516126085.Spec := by
  sequence_tactic Tactics.common_recurrence [A025978] [A025978.P8022371856516126085.a, A025978.P6641671398525055823.a] [A025960, A025960.P3532011996270707064.a, A025963, A025963.P15210157227148246694.a] {expansion := "canonical", numerator := [1], denominator := [1, -25, 210, -680, 704], common := [1, -44, 811, -8164, 49004, -179296, 389824, -459776, 225280], part := [1, -44, 811, -8164, 49004, -179296, 389824, -459776, 225280], cofactor := [1, -19, 126, -344, 320], base := 8, partial_sum := 0, terms := [[[1], [1, -19, 126, -344, 320], [1, -25, 210, -680, 704], 0, 0, []], [[1], [1, -22, 159, -458, 440], [1, -22, 168, -512, 512], 0, 0, []]]}

end A025978

/-! ## A025978.P13286265613021494164

`(A028122(n)+A025963(n))/2`
-/

namespace A025978.P13286265613021494164
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028122 n + A025963 n : ℚ) / 2

end

end A025978.P13286265613021494164

namespace A025978

/-- `(A028122(n)+A025963(n))/2` -/
def P13286265613021494164.Spec : Prop :=
  ∀ n, P13286265613021494164.a n = (A025978 n : ℚ)

end A025978

/-! ## A025978.P17800120658898778313

`A025971(n)+A028007(n)-A025974(n)`
-/

namespace A025978.P17800120658898778313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025971 n + (A028007 n - A025974 n)

end

end A025978.P17800120658898778313

namespace A025978

/-- `A025971(n)+A028007(n)-A025974(n)` -/
def P17800120658898778313.Spec : Prop :=
  ∀ n, P17800120658898778313.a n = A025978 n

end A025978

/-!
# A025979: Expansion of 1/((1-2*x)*(1-4*x)*(1-8*x)*(1-12*x)).

The programs for A025979, the canonical program `A025979.P5816623158737071738` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025979 has offset 0).

The definition of A025979 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-26x+224x^2-736x^3+768x^4))` (program `A025979.P5816623158737071738`, by `A025979.P5816623158737071738.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025979.P5816623158737071738

`ogf(1/(1-26x+224x^2-736x^3+768x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025979

/-- `ogf(1/(1-26x+224x^2-736x^3+768x^4))` -/
def P5816623158737071738.Spec : Prop :=
  ∀ n, P5816623158737071738.a n = A025979 n

theorem P5816623158737071738.correct : P5816623158737071738.Spec := by
  intro n
  simp only [A025979]

end A025979

/-! ## A025979.P11671755057854515840

`(4^(n+1)-2^(n+1))/2+20*a(n-1)-96*a(n-2)` with `a(0)=1, a(1)=26`
-/

namespace A025979.P11671755057854515840
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 26] fun n a =>
  ((4 ^ (n + 1) : ℤ) - (2 ^ (n + 1) : ℤ) : ℚ) / 2 + 20 * a (n - 1) - 96 * a (n - 2)

end

end A025979.P11671755057854515840

namespace A025979

/-- `(4^(n+1)-2^(n+1))/2+20*a(n-1)-96*a(n-2)` -/
def P11671755057854515840.Spec : Prop :=
  ∀ n, P11671755057854515840.a n = (A025979 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P11671755057854515840.correct : P11671755057854515840.Spec := by
  sequence_tactic Tactics.generating_function [A025979] [A025979.P11671755057854515840.a, A025979.P5816623158737071738.a] [] {numerator := [1], denominator := [1, -26, 224, -736, 768], expansion := "canonical", seeds := 2, shifts := [1, 2], features := ["zpow"]}

end A025979

/-! ## A025979.P13078216585912191530

`2^n*A021076(n)`
-/

namespace A025979.P13078216585912191530
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A021076 n

end

end A025979.P13078216585912191530

namespace A025979

/-- `2^n*A021076(n)` -/
def P13078216585912191530.Spec : Prop :=
  ∀ n, P13078216585912191530.a n = A025979 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13078216585912191530.correct : P13078216585912191530.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025979] [A025979.P13078216585912191530.a, A025979.P5816623158737071738.a] [A021076, A021076.P3940765071836404375.a]

end A025979

/-! ## A025979.P5153711684758288760

`a(n-1)+A019677(n)+a(n-1)` with `a(0)=1`
-/

namespace A025979.P5153711684758288760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A019677 n + a (n - 1))

end

end A025979.P5153711684758288760

namespace A025979

/-- `a(n-1)+A019677(n)+a(n-1)` -/
def P5153711684758288760.Spec : Prop :=
  ∀ n, P5153711684758288760.a n = A025979 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5153711684758288760.correct : P5153711684758288760.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025979] [A025979.P5153711684758288760.a, A025979.P5816623158737071738.a] [A019677, A019677.P6238627361877639010.a]

end A025979

/-! ## A025979.P13279983954518101526

`lcm(A000079(n), A021076(n))`
-/

namespace A025979.P13279983954518101526
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A000079 n) (A021076 n)

end

end A025979.P13279983954518101526

namespace A025979

/-- `lcm(A000079(n), A021076(n))` -/
def P13279983954518101526.Spec : Prop :=
  ∀ n, (P13279983954518101526.a n : ℤ) = A025979 n

end A025979

/-! ## A025979.P1066045521467202127

`record[A077957(n)*A274869(n+5)]`
-/

namespace A025979.P1066045521467202127
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077957 n * A274869 (n + 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A025979.P1066045521467202127

namespace A025979

/-- `record[A077957(n)*A274869(n+5)]` -/
def P1066045521467202127.Spec : Prop :=
  ∀ n, P1066045521467202127.a n = A025979 n

end A025979

/-! ## A025979.P5972958659844175598

`record[lcm(A077966(n), A274869(n+5))]`
-/

namespace A025979.P5972958659844175598
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A077966 n) (A274869 (n + 5))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A025979.P5972958659844175598

namespace A025979

/-- `record[lcm(A077966(n), A274869(n+5))]` -/
def P5972958659844175598.Spec : Prop :=
  ∀ n, (P5972958659844175598.a n : ℤ) = A025979 n

end A025979

/-! ## A025979.P18314488763785256238

`A000079(n)*A274869(2*n+5)`
-/

namespace A025979.P18314488763785256238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n * A274869 (2 * n + 5)

end

end A025979.P18314488763785256238

namespace A025979

/-- `A000079(n)*A274869(2*n+5)` -/
def P18314488763785256238.Spec : Prop :=
  ∀ n, P18314488763785256238.a n = A025979 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18314488763785256238.correct : P18314488763785256238.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025979] [A025979.P18314488763785256238.a, A025979.P5816623158737071738.a] [A000079, A000079.P10855139691139572931.a, A274869, A274869.P10302475608467181642.a]

end A025979

/-! ## A025979.P15124212789350260997

`A077957(2*n)*A274869(2*n+5)`
-/

namespace A025979.P15124212789350260997
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077957 (2 * n) * A274869 (2 * n + 5)

end

end A025979.P15124212789350260997

namespace A025979

/-- `A077957(2*n)*A274869(2*n+5)` -/
def P15124212789350260997.Spec : Prop :=
  ∀ n, P15124212789350260997.a n = A025979 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15124212789350260997.correct : P15124212789350260997.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025979] [A025979.P15124212789350260997.a, A025979.P5816623158737071738.a] [A077957, A077957.P5207507075211113912.a, A274869, A274869.P10302475608467181642.a]

end A025979

/-! ## A025979.P7288918177614142580

`lcm(A077966(2*n), A274869(2*n+5))`
-/

namespace A025979.P7288918177614142580
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A077966 (2 * n)) (A274869 (2 * n + 5))

end

end A025979.P7288918177614142580

namespace A025979

/-- `lcm(A077966(2*n), A274869(2*n+5))` -/
def P7288918177614142580.Spec : Prop :=
  ∀ n, (P7288918177614142580.a n : ℤ) = A025979 n

end A025979

/-!
# A025980: Expansion of 1/((1-2*x)*(1-4*x)*(1-9*x)*(1-10*x)).

The programs for A025980, the canonical program `A025980.P3993655190478875652` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025980 has offset 0).

The definition of A025980 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-25x+212x^2-692x^3+720x^4))` (program `A025980.P3993655190478875652`, by `A025980.P3993655190478875652.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025980.P2830819005283627864

`(4^(n+1)-2^(n+1))/2+19*a(n-1)-90*a(n-2)` with `a(0)=1, a(1)=25`
-/

namespace A025980.P2830819005283627864
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 25] fun n a =>
  ((4 ^ (n + 1) : ℤ) - (2 ^ (n + 1) : ℤ) : ℚ) / 2 + 19 * a (n - 1) - 90 * a (n - 2)

end

end A025980.P2830819005283627864

namespace A025980

/-- `(4^(n+1)-2^(n+1))/2+19*a(n-1)-90*a(n-2)` -/
def P2830819005283627864.Spec : Prop :=
  ∀ n, P2830819005283627864.a n = (A025980 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P2830819005283627864.correct : P2830819005283627864.Spec := by
  sequence_tactic Tactics.generating_function [A025980] [A025980.P2830819005283627864.a, A025980.P3993655190478875652.a] [] {numerator := [1], denominator := [1, -25, 212, -692, 720], expansion := "canonical", seeds := 2, shifts := [1, 2], features := ["zpow"]}

end A025980

/-! ## A025980.P3993655190478875652

`ogf(1/(1-25x+212x^2-692x^3+720x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025980

/-- `ogf(1/(1-25x+212x^2-692x^3+720x^4))` -/
def P3993655190478875652.Spec : Prop :=
  ∀ n, P3993655190478875652.a n = A025980 n

theorem P3993655190478875652.correct : P3993655190478875652.Spec := by
  intro n
  simp only [A025980]

end A025980

/-! ## A025980.P7942874378914427152

`A019682(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A025980.P7942874378914427152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A019682 n + 2 * a (n - 1)

end

end A025980.P7942874378914427152

namespace A025980

/-- `A019682(n)+2*a(n-1)` -/
def P7942874378914427152.Spec : Prop :=
  ∀ n, P7942874378914427152.a n = A025980 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7942874378914427152.correct : P7942874378914427152.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025980] [A025980.P7942874378914427152.a, A025980.P3993655190478875652.a] [A019682, A019682.P8509360231958205220.a]

end A025980

/-! ## A025980.P16627247747885441075

`A016321(n)+4*a(n-1)` with `a(0)=1`
-/

namespace A025980.P16627247747885441075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016321 n + 4 * a (n - 1)

end

end A025980.P16627247747885441075

namespace A025980

/-- `A016321(n)+4*a(n-1)` -/
def P16627247747885441075.Spec : Prop :=
  ∀ n, P16627247747885441075.a n = A025980 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16627247747885441075.correct : P16627247747885441075.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025980] [A025980.P16627247747885441075.a, A025980.P3993655190478875652.a] [A016321, A016321.P9144890870131321632.a]

end A025980

/-! ## A025980.P4485639342840148957

`Δ[A021092(n)-A021084(n)]`
-/

namespace A025980.P4485639342840148957
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021092 n - A021084 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025980.P4485639342840148957

namespace A025980

/-- `Δ[A021092(n)-A021084(n)]` -/
def P4485639342840148957.Spec : Prop :=
  ∀ n, P4485639342840148957.a n = A025980 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4485639342840148957.correct : P4485639342840148957.Spec := by
  sequence_tactic Tactics.common_recurrence [A025980] [A025980.P4485639342840148957.f1, A025980.P4485639342840148957.a, A025980.P3993655190478875652.a] [A021084, A021084.P18326648266188707244.a, A021092, A021092.P7941050826969412147.a] {expansion := "canonical", numerator := [1], denominator := [1, -25, 212, -692, 720], common := [1, -41, 689, -6143, 31538, -95012, 163432, -146304, 51840], part := [1, -41, 689, -6143, 31538, -95012, 163432, -146304, 51840], cofactor := [1, -16, 77, -134, 72], base := 8, partial_sum := 0, terms := [[[1], [1, -16, 77, -134, 72], [1, -25, 212, -692, 720], 0, 0, []], [[1], [1, -16, 77, -134, 72], [1, -25, 212, -692, 720], 1, 0, []], [[1], [1, -17, 84, -148, 80], [1, -24, 197, -630, 648], 0, 0, []], [[1], [1, -17, 84, -148, 80], [1, -24, 197, -630, 648], 1, 0, []]]}

end A025980

/-! ## A025980.P14325351104067244943

`2*A025977(n)-A025976(n)`
-/

namespace A025980.P14325351104067244943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025977 n - A025976 n

end

end A025980.P14325351104067244943

namespace A025980

/-- `2*A025977(n)-A025976(n)` -/
def P14325351104067244943.Spec : Prop :=
  ∀ n, P14325351104067244943.a n = A025980 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14325351104067244943.correct : P14325351104067244943.Spec := by
  sequence_tactic Tactics.common_recurrence [A025980] [A025980.P14325351104067244943.a, A025980.P3993655190478875652.a] [A025976, A025976.P16845304846366393094.a, A025977, A025977.P4481698759197157128.a] {expansion := "canonical", numerator := [1], denominator := [1, -25, 212, -692, 720], common := [1, -48, 969, -10686, 69996, -277320, 646208, -807552, 414720], part := [1, -48, 969, -10686, 69996, -277320, 646208, -807552, 414720], cofactor := [1, -23, 182, -568, 576], base := 8, partial_sum := 0, terms := [[[1], [1, -23, 182, -568, 576], [1, -25, 212, -692, 720], 0, 0, []], [[1], [1, -24, 196, -624, 640], [1, -24, 197, -630, 648], 0, 0, []]]}

end A025980

/-! ## A025980.P17358141939795378232

`A016292(n+1)-A016291(n+1)`
-/

namespace A025980.P17358141939795378232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016292 (n + 1) - A016291 (n + 1)

end

end A025980.P17358141939795378232

namespace A025980

/-- `A016292(n+1)-A016291(n+1)` -/
def P17358141939795378232.Spec : Prop :=
  ∀ n, P17358141939795378232.a n = A025980 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17358141939795378232.correct : P17358141939795378232.Spec := by
  sequence_tactic Tactics.common_recurrence [A025980] [A025980.P17358141939795378232.a, A025980.P3993655190478875652.a] [A016291, A016291.P9334884809034888499.a, A016292, A016292.P6120383340727097075.a] {expansion := "canonical", numerator := [1], denominator := [1, -25, 212, -692, 720], common := [1, -25, 212, -692, 720], part := [1, -25, 212, -692, 720], cofactor := [1], base := 4, partial_sum := 0, terms := [[[1], [1, -15, 62, -72], [1, -10], 1, 0, []], [[1], [1, -16, 68, -80], [1, -9], 1, 0, []]]}

end A025980

/-! ## A025980.P13960034827248378113

`2*A025981(n)-A025983(n)`
-/

namespace A025980.P13960034827248378113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025981 n - A025983 n

end

end A025980.P13960034827248378113

namespace A025980

/-- `2*A025981(n)-A025983(n)` -/
def P13960034827248378113.Spec : Prop :=
  ∀ n, P13960034827248378113.a n = A025980 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13960034827248378113.correct : P13960034827248378113.Spec := by
  sequence_tactic Tactics.common_recurrence [A025980] [A025980.P13960034827248378113.a, A025980.P3993655190478875652.a] [A025981, A025981.P12029615965630219693.a, A025983, A025983.P4711115169884614110.a] {expansion := "canonical", numerator := [1], denominator := [1, -25, 212, -692, 720], common := [1, -51, 1089, -12633, 86478, -355452, 853112, -1090944, 570240], part := [1, -51, 1089, -12633, 86478, -355452, 853112, -1090944, 570240], cofactor := [1, -26, 227, -754, 792], base := 8, partial_sum := 0, terms := [[[1], [1, -26, 227, -754, 792], [1, -25, 212, -692, 720], 0, 0, []], [[1], [1, -27, 244, -828, 880], [1, -24, 197, -630, 648], 0, 0, []]]}

end A025980

/-!
# A025981: Expansion of 1/((1-2*x)*(1-4*x)*(1-9*x)*(1-11*x)).

The programs for A025981, the canonical program `A025981.P12029615965630219693` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025981 has offset 0).

The definition of A025981 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-26x+227x^2-754x^3+792x^4))` (program `A025981.P12029615965630219693`, by `A025981.P12029615965630219693.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025981.P12029615965630219693

`ogf(1/(1-26x+227x^2-754x^3+792x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025981

/-- `ogf(1/(1-26x+227x^2-754x^3+792x^4))` -/
def P12029615965630219693.Spec : Prop :=
  ∀ n, P12029615965630219693.a n = A025981 n

theorem P12029615965630219693.correct : P12029615965630219693.Spec := by
  intro n
  simp only [A025981]

end A025981

/-! ## A025981.P14074309263148290612

`(4^(n+1)-2^(n+1))/2+20*a(n-1)-99*a(n-2)` with `a(0)=1, a(1)=26`
-/

namespace A025981.P14074309263148290612
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 26] fun n a =>
  ((4 ^ (n + 1) : ℤ) - (2 ^ (n + 1) : ℤ) : ℚ) / 2 + 20 * a (n - 1) - 99 * a (n - 2)

end

end A025981.P14074309263148290612

namespace A025981

/-- `(4^(n+1)-2^(n+1))/2+20*a(n-1)-99*a(n-2)` -/
def P14074309263148290612.Spec : Prop :=
  ∀ n, P14074309263148290612.a n = (A025981 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P14074309263148290612.correct : P14074309263148290612.Spec := by
  sequence_tactic Tactics.generating_function [A025981] [A025981.P14074309263148290612.a, A025981.P12029615965630219693.a] [] {numerator := [1], denominator := [1, -26, 227, -754, 792], expansion := "canonical", seeds := 2, shifts := [1, 2], features := ["zpow"]}

end A025981

/-! ## A025981.P5729237084914164731

`A019687(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A025981.P5729237084914164731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A019687 n + 2 * a (n - 1)

end

end A025981.P5729237084914164731

namespace A025981

/-- `A019687(n)+2*a(n-1)` -/
def P5729237084914164731.Spec : Prop :=
  ∀ n, P5729237084914164731.a n = A025981 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5729237084914164731.correct : P5729237084914164731.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025981] [A025981.P5729237084914164731.a, A025981.P12029615965630219693.a] [A019687, A019687.P2143745270350237987.a]

end A025981

/-! ## A025981.P12254187692033581393

`2*A025974(n)-A025972(n)`
-/

namespace A025981.P12254187692033581393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025974 n - A025972 n

end

end A025981.P12254187692033581393

namespace A025981

/-- `2*A025974(n)-A025972(n)` -/
def P12254187692033581393.Spec : Prop :=
  ∀ n, P12254187692033581393.a n = A025981 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12254187692033581393.correct : P12254187692033581393.Spec := by
  sequence_tactic Tactics.common_recurrence [A025981] [A025981.P12254187692033581393.a, A025981.P12029615965630219693.a] [A025972, A025972.P1650319519629071089.a, A025974, A025974.P15065351837245738236.a] {expansion := "canonical", numerator := [1], denominator := [1, -26, 227, -754, 792], common := [1, -48, 966, -10596, 68949, -271308, 628196, -780768, 399168], part := [1, -48, 966, -10596, 68949, -271308, 628196, -780768, 399168], cofactor := [1, -22, 167, -506, 504], base := 8, partial_sum := 0, terms := [[[1], [1, -22, 167, -506, 504], [1, -26, 227, -754, 792], 0, 0, []], [[1], [1, -24, 193, -606, 616], [1, -24, 197, -630, 648], 0, 0, []]]}

end A025981

/-! ## A025981.P2690739479647309834

`A025946(n)+A028041(n)-A025972(n)`
-/

namespace A025981.P2690739479647309834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025946 n + (A028041 n - A025972 n)

end

end A025981.P2690739479647309834

namespace A025981

/-- `A025946(n)+A028041(n)-A025972(n)` -/
def P2690739479647309834.Spec : Prop :=
  ∀ n, P2690739479647309834.a n = A025981 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2690739479647309834.correct : P2690739479647309834.Spec := by
  sequence_tactic Tactics.common_recurrence [A025981] [A025981.P2690739479647309834.a, A025981.P12029615965630219693.a] [A025946, A025946.P9825712097474966841.a, A025972, A025972.P1650319519629071089.a, A028041, A028041.P9924817263273570542.a] {expansion := "canonical", numerator := [1], denominator := [1, -26, 227, -754, 792], common := [1, -49, 998, -10966, 70685, -272581, 613612, -738804, 365904], part := [1, -49, 998, -10966, 70685, -272581, 613612, -738804, 365904], cofactor := [1, -23, 173, -493, 462], base := 8, partial_sum := 0, terms := [[[1], [1, -23, 173, -493, 462], [1, -26, 227, -754, 792], 0, 0, []], [[1], [1, -22, 167, -506, 504], [1, -27, 237, -737, 726], 0, 0, []], [[1], [1, -25, 215, -755, 924], [1, -24, 183, -476, 396], 0, 0, []]]}

end A025981

/-! ## A025981.P17795325448828221172

`2*A025974(n)-(2*A021229(n)-A021084(n))`
-/

namespace A025981.P17795325448828221172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025974 n - (2 * A021229 n - A021084 n)

end

end A025981.P17795325448828221172

namespace A025981

/-- `2*A025974(n)-(2*A021229(n)-A021084(n))` -/
def P17795325448828221172.Spec : Prop :=
  ∀ n, P17795325448828221172.a n = A025981 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17795325448828221172.correct : P17795325448828221172.Spec := by
  sequence_tactic Tactics.common_recurrence [A025981] [A025981.P17795325448828221172.a, A025981.P12029615965630219693.a] [A021084, A021084.P18326648266188707244.a, A021229, A021229.P11328576648863332156.a, A025974, A025974.P15065351837245738236.a] {expansion := "canonical", numerator := [1], denominator := [1, -26, 227, -754, 792], common := [1, -61, 1631, -25169, 248577, -1648347, 7497509, -23502275, 50297746, -71609428, 64369512, -32814720, 7185024], part := [1, -61, 1631, -25169, 248577, -1648347, 7497509, -23502275, 50297746, -71609428, 64369512, -32814720, 7185024], cofactor := [1, -35, 494, -3626, 14981, -35543, 47452, -32796, 9072], base := 12, partial_sum := 0, terms := [[[1], [1, -16, 77, -134, 72], [1, -45, 834, -8226, 46641, -153693, 284732, -270036, 99792], 0, 0, []], [[1], [1, -19, 113, -221, 126], [1, -42, 720, -6522, 33891, -103020, 178364, -160416, 57024], 0, 0, []], [[1], [1, -24, 193, -606, 616], [1, -37, 550, -4222, 18061, -43945, 59724, -41796, 11664], 0, 0, []]]}

end A025981

/-! ## A025981.P9216311167619904822

`(A025983(n)+A025980(n))/2`
-/

namespace A025981.P9216311167619904822
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A025983 n + A025980 n : ℚ) / 2

end

end A025981.P9216311167619904822

namespace A025981

/-- `(A025983(n)+A025980(n))/2` -/
def P9216311167619904822.Spec : Prop :=
  ∀ n, P9216311167619904822.a n = (A025981 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P9216311167619904822.correct : P9216311167619904822.Spec := by
  sequence_tactic Tactics.common_recurrence [A025981] [A025981.P9216311167619904822.a, A025981.P12029615965630219693.a] [A025980, A025980.P3993655190478875652.a, A025983, A025983.P4711115169884614110.a] {expansion := "canonical", numerator := [1], denominator := [1, -26, 227, -754, 792], common := [1, -51, 1089, -12633, 86478, -355452, 853112, -1090944, 570240], part := [1, -51, 1089, -12633, 86478, -355452, 853112, -1090944, 570240], cofactor := [1, -25, 212, -692, 720], base := 8, partial_sum := 0, terms := [[[1], [1, -25, 212, -692, 720], [1, -26, 227, -754, 792], 0, 0, []], [[1], [1, -27, 244, -828, 880], [1, -24, 197, -630, 648], 0, 0, []]]}

end A025981

/-!
# A025982: Expansion of 1/((1-2*x)*(1-4*x)*(1-9*x)*(1-12*x)).

The programs for A025982, the canonical program `A025982.P9194268832703228513` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025982 has offset 0).

The definition of A025982 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-27x+242x^2-816x^3+864x^4))` (program `A025982.P9194268832703228513`, by `A025982.P9194268832703228513.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025982.P9194268832703228513

`ogf(1/(1-27x+242x^2-816x^3+864x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025982

/-- `ogf(1/(1-27x+242x^2-816x^3+864x^4))` -/
def P9194268832703228513.Spec : Prop :=
  ∀ n, P9194268832703228513.a n = A025982 n

theorem P9194268832703228513.correct : P9194268832703228513.Spec := by
  intro n
  simp only [A025982]

end A025982

/-! ## A025982.P11444580989345645010

`(4^(n+1)-2^(n+1))/2+21*a(n-1)-108*a(n-2)` with `a(0)=1, a(1)=27`
-/

namespace A025982.P11444580989345645010
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 27] fun n a =>
  ((4 ^ (n + 1) : ℤ) - (2 ^ (n + 1) : ℤ) : ℚ) / 2 + 21 * a (n - 1) - 108 * a (n - 2)

end

end A025982.P11444580989345645010

namespace A025982

/-- `(4^(n+1)-2^(n+1))/2+21*a(n-1)-108*a(n-2)` -/
def P11444580989345645010.Spec : Prop :=
  ∀ n, P11444580989345645010.a n = (A025982 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P11444580989345645010.correct : P11444580989345645010.Spec := by
  sequence_tactic Tactics.generating_function [A025982] [A025982.P11444580989345645010.a, A025982.P9194268832703228513.a] [] {numerator := [1], denominator := [1, -27, 242, -816, 864], expansion := "canonical", seeds := 2, shifts := [1, 2], features := ["zpow"]}

end A025982

/-! ## A025982.P10586482904283012489

`A019722(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A025982.P10586482904283012489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A019722 n + 2 * a (n - 1)

end

end A025982.P10586482904283012489

namespace A025982

/-- `A019722(n)+2*a(n-1)` -/
def P10586482904283012489.Spec : Prop :=
  ∀ n, P10586482904283012489.a n = A025982 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10586482904283012489.correct : P10586482904283012489.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025982] [A025982.P10586482904283012489.a, A025982.P9194268832703228513.a] [A019722, A019722.P15273333111438988521.a]

end A025982

/-! ## A025982.P5349097632207984227

`4*a(n-1)+A016324(n)` with `a(0)=1`
-/

namespace A025982.P5349097632207984227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  4 * a (n - 1) + A016324 n

end

end A025982.P5349097632207984227

namespace A025982

/-- `4*a(n-1)+A016324(n)` -/
def P5349097632207984227.Spec : Prop :=
  ∀ n, P5349097632207984227.a n = A025982 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5349097632207984227.correct : P5349097632207984227.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025982] [A025982.P5349097632207984227.a, A025982.P9194268832703228513.a] [A016324, A016324.P13160395799458971181.a]

end A025982

/-! ## A025982.P6239893584882454189

`2*A025970(n)-A025967(n)`
-/

namespace A025982.P6239893584882454189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025970 n - A025967 n

end

end A025982.P6239893584882454189

namespace A025982

/-- `2*A025970(n)-A025967(n)` -/
def P6239893584882454189.Spec : Prop :=
  ∀ n, P6239893584882454189.a n = A025982 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6239893584882454189.correct : P6239893584882454189.Spec := by
  sequence_tactic Tactics.common_recurrence [A025982] [A025982.P6239893584882454189.a, A025982.P9194268832703228513.a] [A025967, A025967.P18256091866271679677.a, A025970, A025970.P16565674075204638229.a] {expansion := "canonical", numerator := [1], denominator := [1, -27, 242, -816, 864], common := [1, -48, 961, -10446, 67204, -261288, 598176, -736128, 373248], part := [1, -48, 961, -10446, 67204, -261288, 598176, -736128, 373248], cofactor := [1, -21, 152, -444, 432], base := 8, partial_sum := 0, terms := [[[1], [1, -21, 152, -444, 432], [1, -27, 242, -816, 864], 0, 0, []], [[1], [1, -24, 188, -576, 576], [1, -24, 197, -630, 648], 0, 0, []]]}

end A025982

/-! ## A025982.P12764284556110680605

`A021104(n)+A021304(n)-A021084(n)`
-/

namespace A025982.P12764284556110680605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021104 n + (A021304 n - A021084 n)

end

end A025982.P12764284556110680605

namespace A025982

/-- `A021104(n)+A021304(n)-A021084(n)` -/
def P12764284556110680605.Spec : Prop :=
  ∀ n, P12764284556110680605.a n = A025982 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12764284556110680605.correct : P12764284556110680605.Spec := by
  sequence_tactic Tactics.common_recurrence [A025982] [A025982.P12764284556110680605.a, A025982.P9194268832703228513.a] [A021084, A021084.P18326648266188707244.a, A021104, A021104.P2080204169722371946.a, A021304, A021304.P4544040288360977447.a] {expansion := "canonical", numerator := [1], denominator := [1, -27, 242, -816, 864], common := [1, -43, 751, -6901, 36244, -111028, 193296, -174528, 62208], part := [1, -43, 751, -6901, 36244, -111028, 193296, -174528, 62208], cofactor := [1, -16, 77, -134, 72], base := 8, partial_sum := 0, terms := [[[1], [1, -16, 77, -134, 72], [1, -27, 242, -816, 864], 0, 0, []], [[1], [1, -19, 98, -176, 96], [1, -24, 197, -630, 648], 0, 0, []], [[1], [1, -24, 173, -366, 216], [1, -19, 122, -320, 288], 0, 0, []]]}

end A025982

/-!
# A025983: Expansion of 1/((1-2*x)*(1-4*x)*(1-10*x)*(1-11*x)).

The programs for A025983, the canonical program `A025983.P4711115169884614110` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025983 has offset 0).

The definition of A025983 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-27x+244x^2-828x^3+880x^4))` (program `A025983.P4711115169884614110`, by `A025983.P4711115169884614110.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025983.P6642206428376713893

`(4^(n+1)-2^(n+1))/2+21*a(n-1)-110*a(n-2)` with `a(0)=1, a(1)=27`
-/

namespace A025983.P6642206428376713893
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 27] fun n a =>
  ((4 ^ (n + 1) : ℤ) - (2 ^ (n + 1) : ℤ) : ℚ) / 2 + 21 * a (n - 1) - 110 * a (n - 2)

end

end A025983.P6642206428376713893

namespace A025983

/-- `(4^(n+1)-2^(n+1))/2+21*a(n-1)-110*a(n-2)` -/
def P6642206428376713893.Spec : Prop :=
  ∀ n, P6642206428376713893.a n = (A025983 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P6642206428376713893.correct : P6642206428376713893.Spec := by
  sequence_tactic Tactics.generating_function [A025983] [A025983.P6642206428376713893.a, A025983.P4711115169884614110.a] [] {numerator := [1], denominator := [1, -27, 244, -828, 880], expansion := "canonical", seeds := 2, shifts := [1, 2], features := ["zpow"]}

end A025983

/-! ## A025983.P4711115169884614110

`ogf(1/(1-27x+244x^2-828x^3+880x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025983

/-- `ogf(1/(1-27x+244x^2-828x^3+880x^4))` -/
def P4711115169884614110.Spec : Prop :=
  ∀ n, P4711115169884614110.a n = A025983 n

theorem P4711115169884614110.correct : P4711115169884614110.Spec := by
  intro n
  simp only [A025983]

end A025983

/-! ## A025983.P16525386172861264062

`2^n*∑[2^n*∑[(5/2)^n]]+11*a(n-1)` with `a(0)=1`
-/

namespace A025983.P16525386172861264062
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((5 : ℚ) / 2) ^ n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℚ) * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (2 ^ n : ℚ) * (∑ j ∈ Finset.range (n + 1), f1 j) + 11 * a (n - 1)

end

end A025983.P16525386172861264062

namespace A025983

/-- `2^n*∑[2^n*∑[(5/2)^n]]+11*a(n-1)` -/
def P16525386172861264062.Spec : Prop :=
  ∀ n, P16525386172861264062.a n = (A025983 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P16525386172861264062.correct : P16525386172861264062.Spec := by
  sequence_tactic Tactics.generating_function [A025983] [A025983.P16525386172861264062.f2, A025983.P16525386172861264062.f1, A025983.P16525386172861264062.a, A025983.P4711115169884614110.a] [] {numerator := [1], denominator := [1, -27, 244, -828, 880], expansion := "canonical", seeds := 1, shifts := [1], features := ["sum"]}

end A025983

/-! ## A025983.P2517160289856612231

`Δ[A021094(n)-A021092(n)]`
-/

namespace A025983.P2517160289856612231
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021094 n - A021092 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025983.P2517160289856612231

namespace A025983

/-- `Δ[A021094(n)-A021092(n)]` -/
def P2517160289856612231.Spec : Prop :=
  ∀ n, P2517160289856612231.a n = A025983 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2517160289856612231.correct : P2517160289856612231.Spec := by
  sequence_tactic Tactics.common_recurrence [A025983] [A025983.P2517160289856612231.f1, A025983.P2517160289856612231.a, A025983.P4711115169884614110.a] [A021092, A021092.P7941050826969412147.a, A021094, A021094.P4765106529237059451.a] {expansion := "canonical", numerator := [1], denominator := [1, -27, 244, -828, 880], common := [1, -44, 787, -7392, 39528, -122784, 215984, -196480, 70400], part := [1, -44, 787, -7392, 39528, -122784, 215984, -196480, 70400], cofactor := [1, -17, 84, -148, 80], base := 8, partial_sum := 0, terms := [[[1], [1, -17, 84, -148, 80], [1, -27, 244, -828, 880], 0, 0, []], [[1], [1, -17, 84, -148, 80], [1, -27, 244, -828, 880], 1, 0, []], [[1], [1, -18, 91, -162, 88], [1, -26, 228, -760, 800], 0, 0, []], [[1], [1, -18, 91, -162, 88], [1, -26, 228, -760, 800], 1, 0, []]]}

end A025983

/-! ## A025983.P3699381536123193741

`2*A025981(n)-A025980(n)`
-/

namespace A025983.P3699381536123193741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025981 n - A025980 n

end

end A025983.P3699381536123193741

namespace A025983

/-- `2*A025981(n)-A025980(n)` -/
def P3699381536123193741.Spec : Prop :=
  ∀ n, P3699381536123193741.a n = A025983 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3699381536123193741.correct : P3699381536123193741.Spec := by
  sequence_tactic Tactics.common_recurrence [A025983] [A025983.P3699381536123193741.a, A025983.P4711115169884614110.a] [A025980, A025980.P3993655190478875652.a, A025981, A025981.P12029615965630219693.a] {expansion := "canonical", numerator := [1], denominator := [1, -27, 244, -828, 880], common := [1, -52, 1131, -13344, 92712, -385824, 935216, -1205120, 633600], part := [1, -52, 1131, -13344, 92712, -385824, 935216, -1205120, 633600], cofactor := [1, -25, 212, -692, 720], base := 8, partial_sum := 0, terms := [[[1], [1, -25, 212, -692, 720], [1, -27, 244, -828, 880], 0, 0, []], [[1], [1, -26, 227, -754, 792], [1, -26, 228, -760, 800], 0, 0, []]]}

end A025983

/-! ## A025983.P14160342382233564489

`Δ[∑[A016293(n)]-A021092(n)]`
-/

namespace A025983.P14160342382233564489
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016293 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - A021092 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025983.P14160342382233564489

namespace A025983

/-- `Δ[∑[A016293(n)]-A021092(n)]` -/
def P14160342382233564489.Spec : Prop :=
  ∀ n, P14160342382233564489.a n = A025983 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14160342382233564489.correct : P14160342382233564489.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025983] [A025983.P14160342382233564489.f2, A025983.P14160342382233564489.f1, A025983.P14160342382233564489.a, A025983.P4711115169884614110.a] [A016293, A016293.P10745021113694873338.a, A021092, A021092.P7941050826969412147.a]

end A025983

/-! ## A025983.P17874610504819178289

`A016293(n+1)-Δ[A021092(n)]`
-/

namespace A025983.P17874610504819178289
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021092 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016293 (n + 1) - (f1 (n + 1) - f1 n)

end

end A025983.P17874610504819178289

namespace A025983

/-- `A016293(n+1)-Δ[A021092(n)]` -/
def P17874610504819178289.Spec : Prop :=
  ∀ n, P17874610504819178289.a n = A025983 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17874610504819178289.correct : P17874610504819178289.Spec := by
  sequence_tactic Tactics.common_recurrence [A025983] [A025983.P17874610504819178289.f1, A025983.P17874610504819178289.a, A025983.P4711115169884614110.a] [A016293, A016293.P10745021113694873338.a, A021092, A021092.P7941050826969412147.a] {expansion := "canonical", numerator := [1], denominator := [1, -27, 244, -828, 880], common := [1, -44, 787, -7392, 39528, -122784, 215984, -196480, 70400], part := [1, -44, 787, -7392, 39528, -122784, 215984, -196480, 70400], cofactor := [1, -17, 84, -148, 80], base := 8, partial_sum := 0, terms := [[[1], [1, -17, 74, -88], [1, -27, 254, -988, 1560, -800], 1, 0, []], [[1], [1, -17, 84, -148, 80], [1, -27, 244, -828, 880], 0, 0, []], [[1], [1, -17, 84, -148, 80], [1, -27, 244, -828, 880], 1, 0, []]]}

end A025983

/-! ## A025983.P7096030312074815565

`A016293(n+1)-A016292(n+1)`
-/

namespace A025983.P7096030312074815565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016293 (n + 1) - A016292 (n + 1)

end

end A025983.P7096030312074815565

namespace A025983

/-- `A016293(n+1)-A016292(n+1)` -/
def P7096030312074815565.Spec : Prop :=
  ∀ n, P7096030312074815565.a n = A025983 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7096030312074815565.correct : P7096030312074815565.Spec := by
  sequence_tactic Tactics.common_recurrence [A025983] [A025983.P7096030312074815565.a, A025983.P4711115169884614110.a] [A016292, A016292.P6120383340727097075.a, A016293, A016293.P10745021113694873338.a] {expansion := "canonical", numerator := [1], denominator := [1, -27, 244, -828, 880], common := [1, -27, 244, -828, 880], part := [1, -27, 244, -828, 880], cofactor := [1], base := 4, partial_sum := 0, terms := [[[1], [1, -16, 68, -80], [1, -11], 1, 0, []], [[1], [1, -17, 74, -88], [1, -10], 1, 0, []]]}

end A025983

/-!
# A025984: Expansion of 1/((1-2*x)*(1-4*x)*(1-10*x)*(1-12*x)).

The programs for A025984, the canonical program `A025984.P12413704255757401656` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025984 has offset 0).

The definition of A025984 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-28x+260x^2-896x^3+960x^4))` (program `A025984.P12413704255757401656`, by `A025984.P12413704255757401656.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025984.P11144361347994645314

`(4^(n+1)-2^(n+1))/2+22*a(n-1)-120*a(n-2)` with `a(0)=1, a(1)=28`
-/

namespace A025984.P11144361347994645314
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 28] fun n a =>
  ((4 ^ (n + 1) : ℤ) - (2 ^ (n + 1) : ℤ) : ℚ) / 2 + 22 * a (n - 1) - 120 * a (n - 2)

end

end A025984.P11144361347994645314

namespace A025984

/-- `(4^(n+1)-2^(n+1))/2+22*a(n-1)-120*a(n-2)` -/
def P11144361347994645314.Spec : Prop :=
  ∀ n, P11144361347994645314.a n = (A025984 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P11144361347994645314.correct : P11144361347994645314.Spec := by
  sequence_tactic Tactics.generating_function [A025984] [A025984.P11144361347994645314.a, A025984.P12413704255757401656.a] [] {numerator := [1], denominator := [1, -28, 260, -896, 960], expansion := "canonical", seeds := 2, shifts := [1, 2], features := ["zpow"]}

end A025984

/-! ## A025984.P12413704255757401656

`ogf(1/(1-28x+260x^2-896x^3+960x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025984

/-- `ogf(1/(1-28x+260x^2-896x^3+960x^4))` -/
def P12413704255757401656.Spec : Prop :=
  ∀ n, P12413704255757401656.a n = A025984 n

theorem P12413704255757401656.correct : P12413704255757401656.Spec := by
  intro n
  simp only [A025984]

end A025984

/-! ## A025984.P11300949996407573217

`2^n*A021114(n)`
-/

namespace A025984.P11300949996407573217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A021114 n

end

end A025984.P11300949996407573217

namespace A025984

/-- `2^n*A021114(n)` -/
def P11300949996407573217.Spec : Prop :=
  ∀ n, P11300949996407573217.a n = A025984 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11300949996407573217.correct : P11300949996407573217.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025984] [A025984.P11300949996407573217.a, A025984.P12413704255757401656.a] [A021114, A021114.P3316533125534690387.a]

end A025984

/-! ## A025984.P8318958258127969281

`2^n*∑[A016295(n)]`
-/

namespace A025984.P8318958258127969281
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016295 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A025984.P8318958258127969281

namespace A025984

/-- `2^n*∑[A016295(n)]` -/
def P8318958258127969281.Spec : Prop :=
  ∀ n, P8318958258127969281.a n = A025984 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8318958258127969281.correct : P8318958258127969281.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025984] [A025984.P8318958258127969281.f1, A025984.P8318958258127969281.a, A025984.P12413704255757401656.a] [A016295, A016295.P3620322207642147741.a]

end A025984

/-! ## A025984.P16993773109464926938

`A016326(n)+4*a(n-1)` with `a(0)=1`
-/

namespace A025984.P16993773109464926938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016326 n + 4 * a (n - 1)

end

end A025984.P16993773109464926938

namespace A025984

/-- `A016326(n)+4*a(n-1)` -/
def P16993773109464926938.Spec : Prop :=
  ∀ n, P16993773109464926938.a n = A025984 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16993773109464926938.correct : P16993773109464926938.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025984] [A025984.P16993773109464926938.a, A025984.P12413704255757401656.a] [A016326, A016326.P8213885468996060004.a]

end A025984

/-! ## A025984.P4152755733665779888

`A016294(n)+5*2*a(n-1)` with `a(0)=1`
-/

namespace A025984.P4152755733665779888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016294 n + 5 * (2 * a (n - 1))

end

end A025984.P4152755733665779888

namespace A025984

/-- `A016294(n)+5*2*a(n-1)` -/
def P4152755733665779888.Spec : Prop :=
  ∀ n, P4152755733665779888.a n = A025984 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4152755733665779888.correct : P4152755733665779888.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025984] [A025984.P4152755733665779888.a, A025984.P12413704255757401656.a] [A016294, A016294.P9847724962132142562.a]

end A025984

/-! ## A025984.P16019523971966670954

`a(n-1)+A019747(n)+a(n-1)` with `a(0)=1`
-/

namespace A025984.P16019523971966670954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A019747 n + a (n - 1))

end

end A025984.P16019523971966670954

namespace A025984

/-- `a(n-1)+A019747(n)+a(n-1)` -/
def P16019523971966670954.Spec : Prop :=
  ∀ n, P16019523971966670954.a n = A025984 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16019523971966670954.correct : P16019523971966670954.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025984] [A025984.P16019523971966670954.a, A025984.P12413704255757401656.a] [A019747, A019747.P2158911123553019833.a]

end A025984

/-! ## A025984.P12663010665437931275

`∑[A016295(n)]*A000079(n)`
-/

namespace A025984.P12663010665437931275
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016295 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A000079 n

end

end A025984.P12663010665437931275

namespace A025984

/-- `∑[A016295(n)]*A000079(n)` -/
def P12663010665437931275.Spec : Prop :=
  ∀ n, P12663010665437931275.a n = A025984 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12663010665437931275.correct : P12663010665437931275.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025984] [A025984.P12663010665437931275.f1, A025984.P12663010665437931275.a, A025984.P12413704255757401656.a] [A000079, A000079.P10855139691139572931.a, A016295, A016295.P3620322207642147741.a]

end A025984

/-! ## A025984.P15286579356605933336

`(A025985(n)+A025983(n))/2`
-/

namespace A025984.P15286579356605933336
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A025985 n + A025983 n : ℚ) / 2

end

end A025984.P15286579356605933336

namespace A025984

/-- `(A025985(n)+A025983(n))/2` -/
def P15286579356605933336.Spec : Prop :=
  ∀ n, P15286579356605933336.a n = (A025984 n : ℚ)

end A025984

/-! ## A025984.P4414130877164982690

`∑[A016295(n)]*A117303(2*n+1)`
-/

namespace A025984.P4414130877164982690
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016295 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A117303 (2 * n + 1)

end

end A025984.P4414130877164982690

namespace A025984

/-- `∑[A016295(n)]*A117303(2*n+1)` -/
def P4414130877164982690.Spec : Prop :=
  ∀ n, P4414130877164982690.a n = A025984 n

end A025984

/-!
# A025985: Expansion of 1/((1-2*x)*(1-4*x)*(1-11*x)*(1-12*x)).

The programs for A025985, the canonical program `A025985.P17994526511652136520` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025985 has offset 0).

The definition of A025985 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A025985.anchor (n : ℕ) : (A025985 n : ℚ) = coeff n (((1 - 2 * X) * (1 - 4 * X) * (1 - 11 * X) * (1 - 12 * X))⁻¹)` in `Proof.A025.A025985`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025985.P628499439506094218

`(4^(n+1)-2^(n+1))/2+23*a(n-1)-132*a(n-2)` with `a(0)=1, a(1)=29`
-/

namespace A025985.P628499439506094218
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 29] fun n a =>
  ((4 ^ (n + 1) : ℤ) - (2 ^ (n + 1) : ℤ) : ℚ) / 2 + 23 * a (n - 1) - 132 * a (n - 2)

end

end A025985.P628499439506094218

namespace A025985

/-- `(4^(n+1)-2^(n+1))/2+23*a(n-1)-132*a(n-2)` -/
def P628499439506094218.Spec : Prop :=
  ∀ n, P628499439506094218.a n = (A025985 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P628499439506094218.correct : P628499439506094218.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025985] [A025985.P628499439506094218.a, A025985.P17994526511652136520.a] [A016633, A016633.P13745256763483574386.a]

end A025985

/-! ## A025985.P8783267123995642192

`A019752(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A025985.P8783267123995642192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A019752 n + 2 * a (n - 1)

end

end A025985.P8783267123995642192

namespace A025985

/-- `A019752(n)+2*a(n-1)` -/
def P8783267123995642192.Spec : Prop :=
  ∀ n, P8783267123995642192.a n = A025985 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8783267123995642192.correct : P8783267123995642192.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025985] [A025985.P8783267123995642192.a, A025985.P17994526511652136520.a] [A016633, A016633.P13745256763483574386.a, A019752, A019752.P3421644334659185664.a]

end A025985

/-! ## A025985.P17994526511652136520

`a(n-1)+A016633(n)+3*a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A025985

/-- `a(n-1)+A016633(n)+3*a(n-1)` -/
def P17994526511652136520.Spec : Prop :=
  ∀ n, P17994526511652136520.a n = A025985 n

theorem P17994526511652136520.correct : P17994526511652136520.Spec := by
  intro n
  simp only [A025985]

end A025985

/-! ## A025985.P13646001822854526048

`Δ[A021104(n)-A021094(n)]`
-/

namespace A025985.P13646001822854526048
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021104 n - A021094 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025985.P13646001822854526048

namespace A025985

/-- `Δ[A021104(n)-A021094(n)]` -/
def P13646001822854526048.Spec : Prop :=
  ∀ n, P13646001822854526048.a n = A025985 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13646001822854526048.correct : P13646001822854526048.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025985] [A025985.P13646001822854526048.f1, A025985.P13646001822854526048.a, A025985.P17994526511652136520.a] [A016633, A016633.P13745256763483574386.a, A021094, A021094.P4765106529237059451.a, A021104, A021104.P2080204169722371946.a]

end A025985

/-! ## A025985.P8883929696820576926

`2*A025984(n)-A025983(n)`
-/

namespace A025985.P8883929696820576926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025984 n - A025983 n

end

end A025985.P8883929696820576926

namespace A025985

/-- `2*A025984(n)-A025983(n)` -/
def P8883929696820576926.Spec : Prop :=
  ∀ n, P8883929696820576926.a n = A025985 n

end A025985

/-! ## A025985.P10137831761291387724

`A016294(n+1)-A016293(n+1)`
-/

namespace A025985.P10137831761291387724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016294 (n + 1) - A016293 (n + 1)

end

end A025985.P10137831761291387724

namespace A025985

/-- `A016294(n+1)-A016293(n+1)` -/
def P10137831761291387724.Spec : Prop :=
  ∀ n, P10137831761291387724.a n = A025985 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10137831761291387724.correct : P10137831761291387724.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025985] [A025985.P10137831761291387724.a, A025985.P17994526511652136520.a] [A016293, A016293.P10745021113694873338.a, A016294, A016294.P9847724962132142562.a, A016633, A016633.P13745256763483574386.a]

end A025985

/-!
# A025986: Expansion of 1/((1-2*x)*(1-5*x)*(1-6*x)*(1-7*x)).

The programs for A025986, the canonical program `A025986.P8880151194657952995` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025986 has offset 0).

The definition of A025986 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-20x+143x^2-424x^3+420x^4))` (program `A025986.P8880151194657952995`, by `A025986.P8880151194657952995.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025986.P4181438989118383994

`(5^(n+1)-2^(n+1))/3+13*a(n-1)-42*a(n-2)` with `a(0)=1, a(1)=20`
-/

namespace A025986.P4181438989118383994
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 20] fun n a =>
  ((5 ^ (n + 1) : ℤ) - (2 ^ (n + 1) : ℤ) : ℚ) / 3 + 13 * a (n - 1) - 42 * a (n - 2)

end

end A025986.P4181438989118383994

namespace A025986

/-- `(5^(n+1)-2^(n+1))/3+13*a(n-1)-42*a(n-2)` -/
def P4181438989118383994.Spec : Prop :=
  ∀ n, P4181438989118383994.a n = (A025986 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P4181438989118383994.correct : P4181438989118383994.Spec := by
  sequence_tactic Tactics.generating_function [A025986] [A025986.P4181438989118383994.a, A025986.P8880151194657952995.a] [] {numerator := [1], denominator := [1, -20, 143, -424, 420], expansion := "canonical", seeds := 2, shifts := [1, 2], features := ["zpow"]}

end A025986

/-! ## A025986.P8880151194657952995

`ogf(1/(1-20x+143x^2-424x^3+420x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025986

/-- `ogf(1/(1-20x+143x^2-424x^3+420x^4))` -/
def P8880151194657952995.Spec : Prop :=
  ∀ n, P8880151194657952995.a n = A025986 n

theorem P8880151194657952995.correct : P8880151194657952995.Spec := by
  intro n
  simp only [A025986]

end A025986

/-! ## A025986.P13109448136522954698

`a(n-1)+A019757(n)+a(n-1)` with `a(0)=1`
-/

namespace A025986.P13109448136522954698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A019757 n + a (n - 1))

end

end A025986.P13109448136522954698

namespace A025986

/-- `a(n-1)+A019757(n)+a(n-1)` -/
def P13109448136522954698.Spec : Prop :=
  ∀ n, P13109448136522954698.a n = A025986 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13109448136522954698.correct : P13109448136522954698.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025986] [A025986.P13109448136522954698.a, A025986.P8880151194657952995.a] [A019757, A019757.P6362715439619446998.a]

end A025986

/-! ## A025986.P2121021454963752500

`Δ[A021124(n)-A021114(n)]`
-/

namespace A025986.P2121021454963752500
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021124 n - A021114 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025986.P2121021454963752500

namespace A025986

/-- `Δ[A021124(n)-A021114(n)]` -/
def P2121021454963752500.Spec : Prop :=
  ∀ n, P2121021454963752500.a n = A025986 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2121021454963752500.correct : P2121021454963752500.Spec := by
  sequence_tactic Tactics.common_recurrence [A025986] [A025986.P2121021454963752500.f1, A025986.P2121021454963752500.a, A025986.P8880151194657952995.a] [A021114, A021114.P3316533125534690387.a, A021124, A021124.P13976478902979080514.a] {expansion := "canonical", numerator := [1], denominator := [1, -20, 143, -424, 420], common := [1, -34, 488, -3838, 17951, -50656, 83368, -72480, 25200], part := [1, -34, 488, -3838, 17951, -50656, 83368, -72480, 25200], cofactor := [1, -14, 65, -112, 60], base := 8, partial_sum := 0, terms := [[[1], [1, -14, 65, -112, 60], [1, -20, 143, -424, 420], 0, 0, []], [[1], [1, -14, 65, -112, 60], [1, -20, 143, -424, 420], 1, 0, []], [[1], [1, -15, 73, -129, 70], [1, -19, 130, -372, 360], 0, 0, []], [[1], [1, -15, 73, -129, 70], [1, -19, 130, -372, 360], 1, 0, []]]}

end A025986

/-! ## A025986.P5602046038425049322

`Δ[A021174(n)-A021124(n)]`
-/

namespace A025986.P5602046038425049322
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021174 n - A021124 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025986.P5602046038425049322

namespace A025986

/-- `Δ[A021174(n)-A021124(n)]` -/
def P5602046038425049322.Spec : Prop :=
  ∀ n, P5602046038425049322.a n = A025986 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5602046038425049322.correct : P5602046038425049322.Spec := by
  sequence_tactic Tactics.common_recurrence [A025986] [A025986.P5602046038425049322.f1, A025986.P5602046038425049322.a, A025986.P8880151194657952995.a] [A021124, A021124.P13976478902979080514.a, A021174, A021174.P6931284834891717298.a] {expansion := "canonical", numerator := [1], denominator := [1, -20, 143, -424, 420], common := [1, -35, 516, -4158, 19869, -57099, 95366, -83860, 29400], part := [1, -35, 516, -4158, 19869, -57099, 95366, -83860, 29400], cofactor := [1, -15, 73, -129, 70], base := 8, partial_sum := 0, terms := [[[1], [1, -15, 73, -129, 70], [1, -20, 143, -424, 420], 0, 0, []], [[1], [1, -15, 73, -129, 70], [1, -20, 143, -424, 420], 1, 0, []], [[1], [1, -16, 83, -152, 84], [1, -19, 129, -365, 350], 0, 0, []], [[1], [1, -16, 83, -152, 84], [1, -19, 129, -365, 350], 1, 0, []]]}

end A025986

/-! ## A025986.P13440148967359947398

`2*A025937(n)-A025930(n)`
-/

namespace A025986.P13440148967359947398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025937 n - A025930 n

end

end A025986.P13440148967359947398

namespace A025986

/-- `2*A025937(n)-A025930(n)` -/
def P13440148967359947398.Spec : Prop :=
  ∀ n, P13440148967359947398.a n = A025986 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13440148967359947398.correct : P13440148967359947398.Spec := by
  sequence_tactic Tactics.common_recurrence [A025986] [A025986.P13440148967359947398.a, A025986.P8880151194657952995.a] [A025930, A025930.P13601756097548245917.a, A025937, A025937.P16511030986786114502.a] {expansion := "canonical", numerator := [1], denominator := [1, -20, 143, -424, 420], common := [1, -36, 554, -4748, 24717, -79792, 155544, -167040, 75600], part := [1, -36, 554, -4748, 24717, -79792, 155544, -167040, 75600], cofactor := [1, -16, 91, -216, 180], base := 8, partial_sum := 0, terms := [[[1], [1, -16, 91, -216, 180], [1, -20, 143, -424, 420], 0, 0, []], [[1], [1, -18, 113, -288, 252], [1, -18, 117, -320, 300], 0, 0, []]]}

end A025986

/-! ## A025986.P12018816725775124926

`2*A025965(n)-A025959(n)`
-/

namespace A025986.P12018816725775124926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025965 n - A025959 n

end

end A025986.P12018816725775124926

namespace A025986

/-- `2*A025965(n)-A025959(n)` -/
def P12018816725775124926.Spec : Prop :=
  ∀ n, P12018816725775124926.a n = A025986 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12018816725775124926.correct : P12018816725775124926.Spec := by
  sequence_tactic Tactics.common_recurrence [A025986] [A025986.P12018816725775124926.a, A025986.P8880151194657952995.a] [A025959, A025959.P5075423728799466021.a, A025965, A025965.P5113574865928377612.a] {expansion := "canonical", numerator := [1], denominator := [1, -20, 143, -424, 420], common := [1, -38, 618, -5604, 30897, -105678, 218084, -247240, 117600], part := [1, -38, 618, -5604, 30897, -105678, 218084, -247240, 117600], cofactor := [1, -18, 115, -306, 280], base := 8, partial_sum := 0, terms := [[[1], [1, -18, 115, -306, 280], [1, -20, 143, -424, 420], 0, 0, []], [[1], [1, -19, 128, -356, 336], [1, -19, 129, -365, 350], 0, 0, []]]}

end A025986

/-! ## A025986.P12137610145497352463

`A016304(n+1)-A016296(n+1)`
-/

namespace A025986.P12137610145497352463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016304 (n + 1) - A016296 (n + 1)

end

end A025986.P12137610145497352463

namespace A025986

/-- `A016304(n+1)-A016296(n+1)` -/
def P12137610145497352463.Spec : Prop :=
  ∀ n, P12137610145497352463.a n = A025986 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12137610145497352463.correct : P12137610145497352463.Spec := by
  sequence_tactic Tactics.common_recurrence [A025986] [A025986.P12137610145497352463.a, A025986.P8880151194657952995.a] [A016296, A016296.P14472339762622013823.a, A016304, A016304.P17050932384313392448.a] {expansion := "canonical", numerator := [1], denominator := [1, -20, 143, -424, 420], common := [1, -20, 143, -424, 420], part := [1, -20, 143, -424, 420], cofactor := [1], base := 4, partial_sum := 0, terms := [[[1], [1, -14, 59, -70], [1, -6], 1, 0, []], [[1], [1, -15, 68, -84], [1, -5], 1, 0, []]]}

end A025986

/-! ## A025986.P14053461642417947141

`(A016304(n+1)-A016295(n+1))/2`
-/

namespace A025986.P14053461642417947141
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016304 (n + 1) - A016295 (n + 1) : ℚ) / 2

end

end A025986.P14053461642417947141

namespace A025986

/-- `(A016304(n+1)-A016295(n+1))/2` -/
def P14053461642417947141.Spec : Prop :=
  ∀ n, P14053461642417947141.a n = (A025986 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P14053461642417947141.correct : P14053461642417947141.Spec := by
  sequence_tactic Tactics.common_recurrence [A025986] [A025986.P14053461642417947141.a, A025986.P8880151194657952995.a] [A016295, A016295.P3620322207642147741.a, A016304, A016304.P17050932384313392448.a] {expansion := "canonical", numerator := [1], denominator := [1, -20, 143, -424, 420], common := [1, -20, 143, -424, 420], part := [1, -20, 143, -424, 420], cofactor := [1], base := 4, partial_sum := 0, terms := [[[1], [1, -13, 52, -60], [1, -7], 1, 0, []], [[1], [1, -15, 68, -84], [1, -5], 1, 0, []]]}

end A025986

/-! ## A025986.P6302109232495318244

`2*A025987(n)-A025992(n)`
-/

namespace A025986.P6302109232495318244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025987 n - A025992 n

end

end A025986.P6302109232495318244

namespace A025986

/-- `2*A025987(n)-A025992(n)` -/
def P6302109232495318244.Spec : Prop :=
  ∀ n, P6302109232495318244.a n = A025986 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6302109232495318244.correct : P6302109232495318244.Spec := by
  sequence_tactic Tactics.common_recurrence [A025986] [A025986.P6302109232495318244.a, A025986.P8880151194657952995.a] [A025987, A025987.P5637967950194534393.a, A025992, A025992.P5128376610333864294.a] {expansion := "canonical", numerator := [1], denominator := [1, -20, 143, -424, 420], common := [1, -41, 719, -7023, 41632, -152632, 335984, -403440, 201600], part := [1, -41, 719, -7023, 41632, -152632, 335984, -403440, 201600], cofactor := [1, -21, 156, -476, 480], base := 8, partial_sum := 0, terms := [[[1], [1, -21, 156, -476, 480], [1, -20, 143, -424, 420], 0, 0, []], [[1], [1, -22, 171, -542, 560], [1, -19, 130, -372, 360], 0, 0, []]]}

end A025986

/-!
# A025987: Expansion of 1/((1-2*x)*(1-5*x)*(1-6*x)*(1-8*x)).

The programs for A025987, the canonical program `A025987.P5637967950194534393` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025987 has offset 0).

The definition of A025987 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-21x+156x^2-476x^3+480x^4))` (program `A025987.P5637967950194534393`, by `A025987.P5637967950194534393.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025987.P15186525142375050096

`(5^(n+1)-2^(n+1))/3+14*a(n-1)-48*a(n-2)` with `a(0)=1, a(1)=21`
-/

namespace A025987.P15186525142375050096
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 21] fun n a =>
  ((5 ^ (n + 1) : ℤ) - (2 ^ (n + 1) : ℤ) : ℚ) / 3 + 14 * a (n - 1) - 48 * a (n - 2)

end

end A025987.P15186525142375050096

namespace A025987

/-- `(5^(n+1)-2^(n+1))/3+14*a(n-1)-48*a(n-2)` -/
def P15186525142375050096.Spec : Prop :=
  ∀ n, P15186525142375050096.a n = (A025987 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P15186525142375050096.correct : P15186525142375050096.Spec := by
  sequence_tactic Tactics.generating_function [A025987] [A025987.P15186525142375050096.a, A025987.P5637967950194534393.a] [] {numerator := [1], denominator := [1, -21, 156, -476, 480], expansion := "canonical", seeds := 2, shifts := [1, 2], features := ["zpow"]}

end A025987

/-! ## A025987.P5637967950194534393

`ogf(1/(1-21x+156x^2-476x^3+480x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025987

/-- `ogf(1/(1-21x+156x^2-476x^3+480x^4))` -/
def P5637967950194534393.Spec : Prop :=
  ∀ n, P5637967950194534393.a n = A025987 n

theorem P5637967950194534393.correct : P5637967950194534393.Spec := by
  intro n
  simp only [A025987]

end A025987

/-! ## A025987.P17981104913581012394

`(2*8^(n+3)-9*6^(n+3)+8*5^(n+3)-2^(n+3))/72`
-/

namespace A025987.P17981104913581012394
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 * 8 ^ (n + 3) : ℤ) - (9 * 6 ^ (n + 3) : ℤ) + (8 * 5 ^ (n + 3) : ℤ) - (2 ^ (n + 3) : ℤ) : ℚ) / 72

end

end A025987.P17981104913581012394

namespace A025987

/-- `(2*8^(n+3)-9*6^(n+3)+8*5^(n+3)-2^(n+3))/72` -/
def P17981104913581012394.Spec : Prop :=
  ∀ n, P17981104913581012394.a n = (A025987 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P17981104913581012394.correct : P17981104913581012394.Spec := by
  sequence_tactic Tactics.generating_function [A025987] [A025987.P17981104913581012394.a, A025987.P5637967950194534393.a] [] {numerator := [1], denominator := [1, -21, 156, -476, 480], expansion := "canonical", features := ["zpow"]}

end A025987

/-! ## A025987.P5832374017304196704

`a(n-1)+A019783(n)+a(n-1)` with `a(0)=1`
-/

namespace A025987.P5832374017304196704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A019783 n + a (n - 1))

end

end A025987.P5832374017304196704

namespace A025987

/-- `a(n-1)+A019783(n)+a(n-1)` -/
def P5832374017304196704.Spec : Prop :=
  ∀ n, P5832374017304196704.a n = A025987 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5832374017304196704.correct : P5832374017304196704.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025987] [A025987.P5832374017304196704.a, A025987.P5637967950194534393.a] [A019783, A019783.P10168253776653980187.a]

end A025987

/-! ## A025987.P3429732608384191083

`2*A025966(n)-A025960(n)`
-/

namespace A025987.P3429732608384191083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025966 n - A025960 n

end

end A025987.P3429732608384191083

namespace A025987

/-- `2*A025966(n)-A025960(n)` -/
def P3429732608384191083.Spec : Prop :=
  ∀ n, P3429732608384191083.a n = A025987 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3429732608384191083.correct : P3429732608384191083.Spec := by
  sequence_tactic Tactics.common_recurrence [A025987] [A025987.P3429732608384191083.a, A025987.P5637967950194534393.a] [A025960, A025960.P3532011996270707064.a, A025966, A025966.P8109251221758973105.a] {expansion := "canonical", numerator := [1], denominator := [1, -21, 156, -476, 480], common := [1, -40, 681, -6430, 36724, -129480, 274144, -317440, 153600], part := [1, -40, 681, -6430, 36724, -129480, 274144, -317440, 153600], cofactor := [1, -19, 126, -344, 320], base := 8, partial_sum := 0, terms := [[[1], [1, -19, 126, -344, 320], [1, -21, 156, -476, 480], 0, 0, []], [[1], [1, -20, 140, -400, 384], [1, -20, 141, -410, 400], 0, 0, []]]}

end A025987

/-! ## A025987.P10894521209735499585

`A025932(n)+A025938(n)-A025930(n)`
-/

namespace A025987.P10894521209735499585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025932 n + (A025938 n - A025930 n)

end

end A025987.P10894521209735499585

namespace A025987

/-- `A025932(n)+A025938(n)-A025930(n)` -/
def P10894521209735499585.Spec : Prop :=
  ∀ n, P10894521209735499585.a n = A025987 n

/-- Found by the tactic `common_recurrence`. -/
theorem P10894521209735499585.correct : P10894521209735499585.Spec := by
  sequence_tactic Tactics.common_recurrence [A025987] [A025987.P10894521209735499585.a, A025987.P5637967950194534393.a] [A025930, A025930.P13601756097548245917.a, A025932, A025932.P6774253899231698380.a, A025938, A025938.P1078947030807843564.a] {expansion := "canonical", numerator := [1], denominator := [1, -21, 156, -476, 480], common := [1, -37, 583, -5099, 27008, -88472, 174576, -189360, 86400], part := [1, -37, 583, -5099, 27008, -88472, 174576, -189360, 86400], cofactor := [1, -16, 91, -216, 180], base := 8, partial_sum := 0, terms := [[[1], [1, -16, 91, -216, 180], [1, -21, 156, -476, 480], 0, 0, []], [[1], [1, -18, 111, -278, 240], [1, -19, 130, -372, 360], 0, 0, []], [[1], [1, -19, 124, -324, 288], [1, -18, 117, -320, 300], 0, 0, []]]}

end A025987

/-! ## A025987.P9772945294015741447

`A025965(n)+A025971(n)-A025960(n)`
-/

namespace A025987.P9772945294015741447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025965 n + (A025971 n - A025960 n)

end

end A025987.P9772945294015741447

namespace A025987

/-- `A025965(n)+A025971(n)-A025960(n)` -/
def P9772945294015741447.Spec : Prop :=
  ∀ n, P9772945294015741447.a n = A025987 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9772945294015741447.correct : P9772945294015741447.Spec := by
  sequence_tactic Tactics.common_recurrence [A025987] [A025987.P9772945294015741447.a, A025987.P5637967950194534393.a] [A025960, A025960.P3532011996270707064.a, A025965, A025965.P5113574865928377612.a, A025971, A025971.P7842669097513433991.a] {expansion := "canonical", numerator := [1], denominator := [1, -21, 156, -476, 480], common := [1, -59, 1569, -24845, 260638, -1906152, 9952832, -37333840, 99709536, -184651264, 224781824, -161341440, 51609600], part := [1, -59, 1569, -24845, 260638, -1906152, 9952832, -37333840, 99709536, -184651264, 224781824, -161341440, 51609600], cofactor := [1, -38, 615, -5526, 30084, -101352, 205760, -229504, 107520], base := 12, partial_sum := 0, terms := [[[1], [1, -19, 126, -344, 320], [1, -40, 683, -6484, 37304, -132640, 283312, -330816, 161280], 0, 0, []], [[1], [1, -19, 128, -356, 336], [1, -40, 681, -6430, 36724, -129480, 274144, -317440, 153600], 0, 0, []], [[1], [1, -21, 154, -456, 448], [1, -38, 617, -5580, 30664, -104512, 214928, -242880, 115200], 0, 0, []]]}

end A025987

/-! ## A025987.P17524881038089719394

`Δ[A021184(n)-A021129(n)]`
-/

namespace A025987.P17524881038089719394
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021184 n - A021129 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025987.P17524881038089719394

namespace A025987

/-- `Δ[A021184(n)-A021129(n)]` -/
def P17524881038089719394.Spec : Prop :=
  ∀ n, P17524881038089719394.a n = A025987 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17524881038089719394.correct : P17524881038089719394.Spec := by
  sequence_tactic Tactics.common_recurrence [A025987] [A025987.P17524881038089719394.f1, A025987.P17524881038089719394.a, A025987.P5637967950194534393.a] [A021129, A021129.P11801104752661509616.a, A021184, A021184.P17717853491178020863.a] {expansion := "canonical", numerator := [1], denominator := [1, -21, 156, -476, 480], common := [1, -37, 573, -4819, 23878, -70692, 120856, -108160, 38400], part := [1, -37, 573, -4819, 23878, -70692, 120856, -108160, 38400], cofactor := [1, -16, 81, -146, 80], base := 8, partial_sum := 0, terms := [[[1], [1, -16, 81, -146, 80], [1, -21, 156, -476, 480], 0, 0, []], [[1], [1, -16, 81, -146, 80], [1, -21, 156, -476, 480], 1, 0, []], [[1], [1, -17, 92, -172, 96], [1, -20, 141, -410, 400], 0, 0, []], [[1], [1, -17, 92, -172, 96], [1, -20, 141, -410, 400], 1, 0, []]]}

end A025987

/-! ## A025987.P15723132851726884104

`2*A025989(n)-A025998(n)`
-/

namespace A025987.P15723132851726884104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025989 n - A025998 n

end

end A025987.P15723132851726884104

namespace A025987

/-- `2*A025989(n)-A025998(n)` -/
def P15723132851726884104.Spec : Prop :=
  ∀ n, P15723132851726884104.a n = A025987 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15723132851726884104.correct : P15723132851726884104.Spec := by
  sequence_tactic Tactics.common_recurrence [A025987] [A025987.P15723132851726884104.a, A025987.P5637967950194534393.a] [A025989, A025989.P5437743443152993448.a, A025998, A025998.P7992914598017662114.a] {expansion := "canonical", numerator := [1], denominator := [1, -21, 156, -476, 480], common := [1, -44, 821, -8466, 52600, -200752, 457040, -564000, 288000], part := [1, -44, 821, -8466, 52600, -200752, 457040, -564000, 288000], cofactor := [1, -23, 182, -580, 600], base := 8, partial_sum := 0, terms := [[[1], [1, -23, 182, -580, 600], [1, -21, 156, -476, 480], 0, 0, []], [[1], [1, -25, 216, -740, 800], [1, -19, 130, -372, 360], 0, 0, []]]}

end A025987

/-!
# A025988: Expansion of 1/((1-2*x)*(1-5*x)*(1-6*x)*(1-9*x)).

The programs for A025988, the canonical program `A025988.P17696563055670888345` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025988 has offset 0).

The definition of A025988 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-22x+169x^2-528x^3+540x^4))` (program `A025988.P17696563055670888345`, by `A025988.P17696563055670888345.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025988.P12728075600538791125

`(5^(n+1)-2^(n+1))/3+15*a(n-1)-54*a(n-2)` with `a(0)=1, a(1)=22`
-/

namespace A025988.P12728075600538791125
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 22] fun n a =>
  ((5 ^ (n + 1) : ℤ) - (2 ^ (n + 1) : ℤ) : ℚ) / 3 + 15 * a (n - 1) - 54 * a (n - 2)

end

end A025988.P12728075600538791125

namespace A025988

/-- `(5^(n+1)-2^(n+1))/3+15*a(n-1)-54*a(n-2)` -/
def P12728075600538791125.Spec : Prop :=
  ∀ n, P12728075600538791125.a n = (A025988 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P12728075600538791125.correct : P12728075600538791125.Spec := by
  sequence_tactic Tactics.generating_function [A025988] [A025988.P12728075600538791125.a, A025988.P17696563055670888345.a] [] {numerator := [1], denominator := [1, -22, 169, -528, 540], expansion := "canonical", seeds := 2, shifts := [1, 2], features := ["zpow"]}

end A025988

/-! ## A025988.P17696563055670888345

`ogf(1/(1-22x+169x^2-528x^3+540x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025988

/-- `ogf(1/(1-22x+169x^2-528x^3+540x^4))` -/
def P17696563055670888345.Spec : Prop :=
  ∀ n, P17696563055670888345.a n = A025988 n

theorem P17696563055670888345.correct : P17696563055670888345.Spec := by
  intro n
  simp only [A025988]

end A025988

/-! ## A025988.P15497746792124040212

`a(n-1)+A019793(n)+a(n-1)` with `a(0)=1`
-/

namespace A025988.P15497746792124040212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A019793 n + a (n - 1))

end

end A025988.P15497746792124040212

namespace A025988

/-- `a(n-1)+A019793(n)+a(n-1)` -/
def P15497746792124040212.Spec : Prop :=
  ∀ n, P15497746792124040212.a n = A025988 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15497746792124040212.correct : P15497746792124040212.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025988] [A025988.P15497746792124040212.a, A025988.P17696563055670888345.a] [A019793, A019793.P7884215763445598210.a]

end A025988

/-! ## A025988.P9235316641062369785

`Δ[A021194(n)-A021134(n)]`
-/

namespace A025988.P9235316641062369785
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021194 n - A021134 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025988.P9235316641062369785

namespace A025988

/-- `Δ[A021194(n)-A021134(n)]` -/
def P9235316641062369785.Spec : Prop :=
  ∀ n, P9235316641062369785.a n = A025988 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9235316641062369785.correct : P9235316641062369785.Spec := by
  sequence_tactic Tactics.common_recurrence [A025988] [A025988.P9235316641062369785.f1, A025988.P9235316641062369785.a, A025988.P17696563055670888345.a] [A021134, A021134.P8585705278944954605.a, A021194, A021194.P16034336651775927824.a] {expansion := "canonical", numerator := [1], denominator := [1, -22, 169, -528, 540], common := [1, -39, 632, -5522, 28233, -85699, 149334, -135540, 48600], part := [1, -39, 632, -5522, 28233, -85699, 149334, -135540, 48600], cofactor := [1, -17, 89, -163, 90], base := 8, partial_sum := 0, terms := [[[1], [1, -17, 89, -163, 90], [1, -22, 169, -528, 540], 0, 0, []], [[1], [1, -17, 89, -163, 90], [1, -22, 169, -528, 540], 1, 0, []], [[1], [1, -18, 101, -192, 108], [1, -21, 153, -455, 450], 0, 0, []], [[1], [1, -18, 101, -192, 108], [1, -21, 153, -455, 450], 1, 0, []]]}

end A025988

/-! ## A025988.P8619000329179811499

`2*A025933(n)-A025930(n)`
-/

namespace A025988.P8619000329179811499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025933 n - A025930 n

end

end A025988.P8619000329179811499

namespace A025988

/-- `2*A025933(n)-A025930(n)` -/
def P8619000329179811499.Spec : Prop :=
  ∀ n, P8619000329179811499.a n = A025988 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8619000329179811499.correct : P8619000329179811499.Spec := by
  sequence_tactic Tactics.common_recurrence [A025988] [A025988.P8619000329179811499.a, A025988.P17696563055670888345.a] [A025930, A025930.P13601756097548245917.a, A025933, A025933.P2437984052192019539.a] {expansion := "canonical", numerator := [1], denominator := [1, -22, 169, -528, 540], common := [1, -38, 612, -5450, 29299, -97152, 193608, -211680, 97200], part := [1, -38, 612, -5450, 29299, -97152, 193608, -211680, 97200], cofactor := [1, -16, 91, -216, 180], base := 8, partial_sum := 0, terms := [[[1], [1, -16, 91, -216, 180], [1, -22, 169, -528, 540], 0, 0, []], [[1], [1, -19, 121, -309, 270], [1, -19, 130, -372, 360], 0, 0, []]]}

end A025988

/-! ## A025988.P16249119763731759120

`A016306(n+1)-A016298(n+1)`
-/

namespace A025988.P16249119763731759120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016306 (n + 1) - A016298 (n + 1)

end

end A025988.P16249119763731759120

namespace A025988

/-- `A016306(n+1)-A016298(n+1)` -/
def P16249119763731759120.Spec : Prop :=
  ∀ n, P16249119763731759120.a n = A025988 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16249119763731759120.correct : P16249119763731759120.Spec := by
  sequence_tactic Tactics.common_recurrence [A025988] [A025988.P16249119763731759120.a, A025988.P17696563055670888345.a] [A016298, A016298.P4630635340952147726.a, A016306, A016306.P14595320327137861710.a] {expansion := "canonical", numerator := [1], denominator := [1, -22, 169, -528, 540], common := [1, -22, 169, -528, 540], part := [1, -22, 169, -528, 540], cofactor := [1], base := 4, partial_sum := 0, terms := [[[1], [1, -16, 73, -90], [1, -6], 1, 0, []], [[1], [1, -17, 84, -108], [1, -5], 1, 0, []]]}

end A025988

/-! ## A025988.P4491842002783921401

`A025931(n)+A025944(n)-A025930(n)`
-/

namespace A025988.P4491842002783921401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025931 n + (A025944 n - A025930 n)

end

end A025988.P4491842002783921401

namespace A025988

/-- `A025931(n)+A025944(n)-A025930(n)` -/
def P4491842002783921401.Spec : Prop :=
  ∀ n, P4491842002783921401.a n = A025988 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4491842002783921401.correct : P4491842002783921401.Spec := by
  sequence_tactic Tactics.common_recurrence [A025988] [A025988.P4491842002783921401.a, A025988.P17696563055670888345.a] [A025930, A025930.P13601756097548245917.a, A025931, A025931.P6192433816313007881.a, A025944, A025944.P1272182225050074504.a] {expansion := "canonical", numerator := [1], denominator := [1, -22, 169, -528, 540], common := [1, -55, 1359, -19939, 193357, -1304829, 6279061, -21696721, 53399502, -91255176, 102759840, -68461200, 20412000], part := [1, -55, 1359, -19939, 193357, -1304829, 6279061, -21696721, 53399502, -91255176, 102759840, -68461200, 20412000], cofactor := [1, -33, 464, -3626, 17205, -50713, 90642, -89820, 37800], base := 12, partial_sum := 0, terms := [[[1], [1, -16, 91, -216, 180], [1, -39, 644, -5870, 32229, -108871, 220446, -244260, 113400], 0, 0, []], [[1], [1, -17, 101, -247, 210], [1, -38, 612, -5450, 29299, -97152, 193608, -211680, 97200], 0, 0, []], [[1], [1, -21, 149, -411, 378], [1, -34, 496, -4046, 20135, -62432, 117480, -122400, 54000], 0, 0, []]]}

end A025988

/-! ## A025988.P1986844571252178211

`A025937(n)+A025944(n)-A025931(n)`
-/

namespace A025988.P1986844571252178211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025937 n + (A025944 n - A025931 n)

end

end A025988.P1986844571252178211

namespace A025988

/-- `A025937(n)+A025944(n)-A025931(n)` -/
def P1986844571252178211.Spec : Prop :=
  ∀ n, P1986844571252178211.a n = A025988 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1986844571252178211.correct : P1986844571252178211.Spec := by
  sequence_tactic Tactics.common_recurrence [A025988] [A025988.P1986844571252178211.a, A025988.P17696563055670888345.a] [A025931, A025931.P6192433816313007881.a, A025937, A025937.P16511030986786114502.a, A025944, A025944.P1272182225050074504.a] {expansion := "canonical", numerator := [1], denominator := [1, -22, 169, -528, 540], common := [1, -39, 644, -5870, 32229, -108871, 220446, -244260, 113400], part := [1, -39, 644, -5870, 32229, -108871, 220446, -244260, 113400], cofactor := [1, -17, 101, -247, 210], base := 8, partial_sum := 0, terms := [[[1], [1, -17, 101, -247, 210], [1, -22, 169, -528, 540], 0, 0, []], [[1], [1, -18, 113, -288, 252], [1, -21, 153, -455, 450], 0, 0, []], [[1], [1, -21, 149, -411, 378], [1, -18, 117, -320, 300], 0, 0, []]]}

end A025988

/-! ## A025988.P8269065995042823040

`A025937(n)+A025993(n)-A025933(n)`
-/

namespace A025988.P8269065995042823040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025937 n + (A025993 n - A025933 n)

end

end A025988.P8269065995042823040

namespace A025988

/-- `A025937(n)+A025993(n)-A025933(n)` -/
def P8269065995042823040.Spec : Prop :=
  ∀ n, P8269065995042823040.a n = A025988 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8269065995042823040.correct : P8269065995042823040.Spec := by
  sequence_tactic Tactics.common_recurrence [A025988] [A025988.P8269065995042823040.a, A025988.P17696563055670888345.a] [A025933, A025933.P2437984052192019539.a, A025937, A025937.P16511030986786114502.a, A025993, A025993.P17603860264064529613.a] {expansion := "canonical", numerator := [1], denominator := [1, -22, 169, -528, 540], common := [1, -59, 1559, -24375, 250933, -1790377, 9070637, -32855085, 84394566, -149877864, 174667104, -119964240, 36741600], part := [1, -59, 1559, -24375, 250933, -1790377, 9070637, -32855085, 84394566, -149877864, 174667104, -119964240, 36741600], cofactor := [1, -37, 576, -4922, 25229, -79413, 149994, -155628, 68040], base := 12, partial_sum := 0, terms := [[[1], [1, -19, 121, -309, 270], [1, -40, 678, -6344, 35729, -123600, 255672, -288576, 136080], 0, 0, []], [[1], [1, -18, 113, -288, 252], [1, -41, 708, -6710, 38089, -132309, 274122, -309420, 145800], 0, 0, []], [[1], [1, -23, 185, -601, 630], [1, -36, 546, -4556, 22869, -70704, 131544, -134784, 58320], 0, 0, []]]}

end A025988

/-!
# A025989: Expansion of 1/((1-2*x)*(1-5*x)*(1-6*x)*(1-10*x)).

The programs for A025989, the canonical program `A025989.P5437743443152993448` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025989 has offset 0).

The definition of A025989 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-23x+182x^2-580x^3+600x^4))` (program `A025989.P5437743443152993448`, by `A025989.P5437743443152993448.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025989.P11266495294056891567

`(5^(n+1)-2^(n+1))/3+16*a(n-1)-60*a(n-2)` with `a(0)=1, a(1)=23`
-/

namespace A025989.P11266495294056891567
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 23] fun n a =>
  ((5 ^ (n + 1) : ℤ) - (2 ^ (n + 1) : ℤ) : ℚ) / 3 + 16 * a (n - 1) - 60 * a (n - 2)

end

end A025989.P11266495294056891567

namespace A025989

/-- `(5^(n+1)-2^(n+1))/3+16*a(n-1)-60*a(n-2)` -/
def P11266495294056891567.Spec : Prop :=
  ∀ n, P11266495294056891567.a n = (A025989 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P11266495294056891567.correct : P11266495294056891567.Spec := by
  sequence_tactic Tactics.generating_function [A025989] [A025989.P11266495294056891567.a, A025989.P5437743443152993448.a] [] {numerator := [1], denominator := [1, -23, 182, -580, 600], expansion := "canonical", seeds := 2, shifts := [1, 2], features := ["zpow"]}

end A025989

/-! ## A025989.P5437743443152993448

`ogf(1/(1-23x+182x^2-580x^3+600x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025989

/-- `ogf(1/(1-23x+182x^2-580x^3+600x^4))` -/
def P5437743443152993448.Spec : Prop :=
  ∀ n, P5437743443152993448.a n = A025989 n

theorem P5437743443152993448.correct : P5437743443152993448.Spec := by
  intro n
  simp only [A025989]

end A025989

/-! ## A025989.P16865678704893791682

`A019839(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A025989.P16865678704893791682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A019839 n + 2 * a (n - 1)

end

end A025989.P16865678704893791682

namespace A025989

/-- `A019839(n)+2*a(n-1)` -/
def P16865678704893791682.Spec : Prop :=
  ∀ n, P16865678704893791682.a n = A025989 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16865678704893791682.correct : P16865678704893791682.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025989] [A025989.P16865678704893791682.a, A025989.P5437743443152993448.a] [A019839, A019839.P16995963402675635299.a]

end A025989

/-! ## A025989.P4618634361807898215

`A016299(n)+6*a(n-1)` with `a(0)=1`
-/

namespace A025989.P4618634361807898215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016299 n + 6 * a (n - 1)

end

end A025989.P4618634361807898215

namespace A025989

/-- `A016299(n)+6*a(n-1)` -/
def P4618634361807898215.Spec : Prop :=
  ∀ n, P4618634361807898215.a n = A025989 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4618634361807898215.correct : P4618634361807898215.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025989] [A025989.P4618634361807898215.a, A025989.P5437743443152993448.a] [A016299, A016299.P5753995686852618426.a]

end A025989

/-! ## A025989.P6329149812792590406

`2*A016307(n)-A016295(n)`
-/

namespace A025989.P6329149812792590406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016307 n - A016295 n

end

end A025989.P6329149812792590406

namespace A025989

/-- `2*A016307(n)-A016295(n)` -/
def P6329149812792590406.Spec : Prop :=
  ∀ n, P6329149812792590406.a n = A025989 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6329149812792590406.correct : P6329149812792590406.Spec := by
  sequence_tactic Tactics.common_recurrence [A025989] [A025989.P6329149812792590406.a, A025989.P5437743443152993448.a] [A016295, A016295.P3620322207642147741.a, A016307, A016307.P596109282486972894.a] {expansion := "canonical", numerator := [1], denominator := [1, -23, 182, -580, 600], common := [1, -23, 182, -580, 600], part := [1, -23, 182, -580, 600], cofactor := [1], base := 4, partial_sum := 0, terms := [[[1], [1, -13, 52, -60], [1, -10], 0, 0, []], [[1], [1, -18, 92, -120], [1, -5], 0, 0, []]]}

end A025989

/-! ## A025989.P16199518805364362321

`A025968(n)+A025968(n)-A025962(n)`
-/

namespace A025989.P16199518805364362321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025968 n + (A025968 n - A025962 n)

end

end A025989.P16199518805364362321

namespace A025989

/-- `A025968(n)+A025968(n)-A025962(n)` -/
def P16199518805364362321.Spec : Prop :=
  ∀ n, P16199518805364362321.a n = A025989 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16199518805364362321.correct : P16199518805364362321.Spec := by
  sequence_tactic Tactics.common_recurrence [A025989] [A025989.P16199518805364362321.a, A025989.P5437743443152993448.a] [A025962, A025962.P11549914178098841906.a, A025968, A025968.P1607622712449835661.a] {expansion := "canonical", numerator := [1], denominator := [1, -23, 182, -580, 600], common := [1, -44, 813, -8226, 49776, -184080, 405200, -484000, 240000], part := [1, -44, 813, -8226, 49776, -184080, 405200, -484000, 240000], cofactor := [1, -21, 148, -420, 400], base := 8, partial_sum := 0, terms := [[[1], [1, -21, 148, -420, 400], [1, -23, 182, -580, 600], 0, 0, []], [[1], [1, -22, 164, -488, 480], [1, -22, 165, -500, 500], 0, 0, []]]}

end A025989

/-! ## A025989.P10626452098168389765

`∑[A016299(n)/A000400(n)]*A000400(n)`
-/

namespace A025989.P10626452098168389765
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016299 n : ℚ) / (A000400 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * (A000400 n : ℚ)

end

end A025989.P10626452098168389765

namespace A025989

/-- `∑[A016299(n)/A000400(n)]*A000400(n)` -/
def P10626452098168389765.Spec : Prop :=
  ∀ n, P10626452098168389765.a n = (A025989 n : ℚ)

end A025989

/-! ## A025989.P6803767792610756657

`Δ[A021202(n)-A021144(n)]`
-/

namespace A025989.P6803767792610756657
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021202 n - A021144 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025989.P6803767792610756657

namespace A025989

/-- `Δ[A021202(n)-A021144(n)]` -/
def P6803767792610756657.Spec : Prop :=
  ∀ n, P6803767792610756657.a n = A025989 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6803767792610756657.correct : P6803767792610756657.Spec := by
  sequence_tactic Tactics.common_recurrence [A025989] [A025989.P6803767792610756657.f1, A025989.P6803767792610756657.a, A025989.P5437743443152993448.a] [A021144, A021144.P1040866349038426301.a, A021202, A021202.P12794142064880947507.a] {expansion := "canonical", numerator := [1], denominator := [1, -23, 182, -580, 600], common := [1, -41, 693, -6267, 32934, -102120, 180800, -166000, 60000], part := [1, -41, 693, -6267, 32934, -102120, 180800, -166000, 60000], cofactor := [1, -18, 97, -180, 100], base := 8, partial_sum := 0, terms := [[[1], [1, -18, 97, -180, 100], [1, -23, 182, -580, 600], 0, 0, []], [[1], [1, -18, 97, -180, 100], [1, -23, 182, -580, 600], 1, 0, []], [[1], [1, -19, 110, -212, 120], [1, -22, 165, -500, 500], 0, 0, []], [[1], [1, -19, 110, -212, 120], [1, -22, 165, -500, 500], 1, 0, []]]}

end A025989

/-! ## A025989.P11197434299841231742

`2*A025968(n)-A025962(n)`
-/

namespace A025989.P11197434299841231742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025968 n - A025962 n

end

end A025989.P11197434299841231742

namespace A025989

/-- `2*A025968(n)-A025962(n)` -/
def P11197434299841231742.Spec : Prop :=
  ∀ n, P11197434299841231742.a n = A025989 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11197434299841231742.correct : P11197434299841231742.Spec := by
  sequence_tactic Tactics.common_recurrence [A025989] [A025989.P11197434299841231742.a, A025989.P5437743443152993448.a] [A025962, A025962.P11549914178098841906.a, A025968, A025968.P1607622712449835661.a] {expansion := "canonical", numerator := [1], denominator := [1, -23, 182, -580, 600], common := [1, -44, 813, -8226, 49776, -184080, 405200, -484000, 240000], part := [1, -44, 813, -8226, 49776, -184080, 405200, -484000, 240000], cofactor := [1, -21, 148, -420, 400], base := 8, partial_sum := 0, terms := [[[1], [1, -21, 148, -420, 400], [1, -23, 182, -580, 600], 0, 0, []], [[1], [1, -22, 164, -488, 480], [1, -22, 165, -500, 500], 0, 0, []]]}

end A025989

/-! ## A025989.P8576065748871508817

`(A025998(n)+A025987(n))/2`
-/

namespace A025989.P8576065748871508817
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A025998 n + A025987 n : ℚ) / 2

end

end A025989.P8576065748871508817

namespace A025989

/-- `(A025998(n)+A025987(n))/2` -/
def P8576065748871508817.Spec : Prop :=
  ∀ n, P8576065748871508817.a n = (A025989 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P8576065748871508817.correct : P8576065748871508817.Spec := by
  sequence_tactic Tactics.common_recurrence [A025989] [A025989.P8576065748871508817.a, A025989.P5437743443152993448.a] [A025987, A025987.P5637967950194534393.a, A025998, A025998.P7992914598017662114.a] {expansion := "canonical", numerator := [1], denominator := [1, -23, 182, -580, 600], common := [1, -44, 821, -8466, 52600, -200752, 457040, -564000, 288000], part := [1, -44, 821, -8466, 52600, -200752, 457040, -564000, 288000], cofactor := [1, -21, 156, -476, 480], base := 8, partial_sum := 0, terms := [[[1], [1, -21, 156, -476, 480], [1, -23, 182, -580, 600], 0, 0, []], [[1], [1, -25, 216, -740, 800], [1, -19, 130, -372, 360], 0, 0, []]]}

end A025989

/-!
# A025990: Expansion of 1/((1-2x)(1-5x)(1-6x)(1-11x)).

The programs for A025990, the canonical program `A025990.P10115998802854494895` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025990 has offset 0).

The definition of A025990 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-24x+195x^2-632x^3+660x^4))` (program `A025990.P10115998802854494895`, by `A025990.P10115998802854494895.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025990.P10115998802854494895

`ogf(1/(1-24x+195x^2-632x^3+660x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025990

/-- `ogf(1/(1-24x+195x^2-632x^3+660x^4))` -/
def P10115998802854494895.Spec : Prop :=
  ∀ n, P10115998802854494895.a n = A025990 n

theorem P10115998802854494895.correct : P10115998802854494895.Spec := by
  intro n
  simp only [A025990]

end A025990

/-! ## A025990.P16151963390676815452

`a(n-1)+A019854(n)+a(n-1)` with `a(0)=1`
-/

namespace A025990.P16151963390676815452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A019854 n + a (n - 1))

end

end A025990.P16151963390676815452

namespace A025990

/-- `a(n-1)+A019854(n)+a(n-1)` -/
def P16151963390676815452.Spec : Prop :=
  ∀ n, P16151963390676815452.a n = A025990 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16151963390676815452.correct : P16151963390676815452.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025990] [A025990.P16151963390676815452.a, A025990.P10115998802854494895.a] [A019854, A019854.P10478815805005590429.a]

end A025990

/-! ## A025990.P16836933769936791882

`2*A021154(n)-A021114(n)`
-/

namespace A025990.P16836933769936791882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021154 n - A021114 n

end

end A025990.P16836933769936791882

namespace A025990

/-- `2*A021154(n)-A021114(n)` -/
def P16836933769936791882.Spec : Prop :=
  ∀ n, P16836933769936791882.a n = A025990 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16836933769936791882.correct : P16836933769936791882.Spec := by
  sequence_tactic Tactics.common_recurrence [A025990] [A025990.P16836933769936791882.a, A025990.P10115998802854494895.a] [A021114, A021114.P3316533125534690387.a, A021154, A021154.P15016140758553112027.a] {expansion := "canonical", numerator := [1], denominator := [1, -24, 195, -632, 660], common := [1, -38, 596, -5034, 24931, -73600, 125384, -111840, 39600], part := [1, -38, 596, -5034, 24931, -73600, 125384, -111840, 39600], cofactor := [1, -14, 65, -112, 60], base := 8, partial_sum := 0, terms := [[[1], [1, -14, 65, -112, 60], [1, -24, 195, -632, 660], 0, 0, []], [[1], [1, -19, 105, -197, 110], [1, -19, 130, -372, 360], 0, 0, []]]}

end A025990

/-! ## A025990.P8932524719021078903

`2*A025969(n)-A025963(n)`
-/

namespace A025990.P8932524719021078903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025969 n - A025963 n

end

end A025990.P8932524719021078903

namespace A025990

/-- `2*A025969(n)-A025963(n)` -/
def P8932524719021078903.Spec : Prop :=
  ∀ n, P8932524719021078903.a n = A025990 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8932524719021078903.correct : P8932524719021078903.Spec := by
  sequence_tactic Tactics.common_recurrence [A025990] [A025990.P8932524719021078903.a, A025990.P10115998802854494895.a] [A025963, A025963.P15210157227148246694.a, A025969, A025969.P9085330704218293080.a] {expansion := "canonical", numerator := [1], denominator := [1, -24, 195, -632, 660], common := [1, -46, 882, -9196, 57001, -214878, 480196, -580360, 290400], part := [1, -46, 882, -9196, 57001, -214878, 480196, -580360, 290400], cofactor := [1, -22, 159, -458, 440], base := 8, partial_sum := 0, terms := [[[1], [1, -22, 159, -458, 440], [1, -24, 195, -632, 660], 0, 0, []], [[1], [1, -23, 176, -532, 528], [1, -23, 177, -545, 550], 0, 0, []]]}

end A025990

/-! ## A025990.P11018916265902654583

`A016301(n)+A016308(n)-A016295(n)`
-/

namespace A025990.P11018916265902654583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016301 n + (A016308 n - A016295 n)

end

end A025990.P11018916265902654583

namespace A025990

/-- `A016301(n)+A016308(n)-A016295(n)` -/
def P11018916265902654583.Spec : Prop :=
  ∀ n, P11018916265902654583.a n = A025990 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11018916265902654583.correct : P11018916265902654583.Spec := by
  sequence_tactic Tactics.common_recurrence [A025990] [A025990.P11018916265902654583.a, A025990.P10115998802854494895.a] [A016295, A016295.P3620322207642147741.a, A016301, A016301.P8959792118844571756.a, A016308, A016308.P3432297855425964955.a] {expansion := "canonical", numerator := [1], denominator := [1, -24, 195, -632, 660], common := [1, -24, 195, -632, 660], part := [1, -24, 195, -632, 660], cofactor := [1], base := 4, partial_sum := 0, terms := [[[1], [1, -13, 52, -60], [1, -11], 0, 0, []], [[1], [1, -18, 87, -110], [1, -6], 0, 0, []], [[1], [1, -19, 100, -132], [1, -5], 0, 0, []]]}

end A025990

/-! ## A025990.P17666356152889608731

`A021129(n)+A021274(n)-A021114(n)`
-/

namespace A025990.P17666356152889608731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021129 n + (A021274 n - A021114 n)

end

end A025990.P17666356152889608731

namespace A025990

/-- `A021129(n)+A021274(n)-A021114(n)` -/
def P17666356152889608731.Spec : Prop :=
  ∀ n, P17666356152889608731.a n = A025990 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17666356152889608731.correct : P17666356152889608731.Spec := by
  sequence_tactic Tactics.common_recurrence [A025990] [A025990.P17666356152889608731.a, A025990.P10115998802854494895.a] [A021114, A021114.P3316533125534690387.a, A021129, A021129.P11801104752661509616.a, A021274, A021274.P5183250278270804037.a] {expansion := "canonical", numerator := [1], denominator := [1, -24, 195, -632, 660], common := [1, -54, 1285, -17794, 159379, -970306, 4105039, -12122230, 24725224, -33886704, 29566960, -14728800, 3168000], part := [1, -54, 1285, -17794, 159379, -970306, 4105039, -12122230, 24725224, -33886704, 29566960, -14728800, 3168000], cofactor := [1, -30, 370, -2432, 9241, -20642, 26412, -17720, 4800], base := 12, partial_sum := 0, terms := [[[1], [1, -14, 65, -112, 60], [1, -40, 660, -5842, 30151, -92142, 161332, -146920, 52800], 0, 0, []], [[1], [1, -16, 81, -146, 80], [1, -38, 596, -5034, 24931, -73600, 125384, -111840, 39600], 0, 0, []], [[1], [1, -22, 147, -302, 176], [1, -32, 434, -3240, 14461, -39184, 62360, -52800, 18000], 0, 0, []]]}

end A025990

/-! ## A025990.P13910368450767446851

`Δ[A021204(n)-A021154(n)]`
-/

namespace A025990.P13910368450767446851
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021204 n - A021154 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025990.P13910368450767446851

namespace A025990

/-- `Δ[A021204(n)-A021154(n)]` -/
def P13910368450767446851.Spec : Prop :=
  ∀ n, P13910368450767446851.a n = A025990 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13910368450767446851.correct : P13910368450767446851.Spec := by
  sequence_tactic Tactics.common_recurrence [A025990] [A025990.P13910368450767446851.f1, A025990.P13910368450767446851.a, A025990.P10115998802854494895.a] [A021154, A021154.P15016140758553112027.a, A021204, A021204.P9941965411782220331.a] {expansion := "canonical", numerator := [1], denominator := [1, -24, 195, -632, 660], common := [1, -43, 756, -7054, 37981, -119955, 215254, -199540, 72600], part := [1, -43, 756, -7054, 37981, -119955, 215254, -199540, 72600], cofactor := [1, -19, 105, -197, 110], base := 8, partial_sum := 0, terms := [[[1], [1, -19, 105, -197, 110], [1, -24, 195, -632, 660], 0, 0, []], [[1], [1, -19, 105, -197, 110], [1, -24, 195, -632, 660], 1, 0, []], [[1], [1, -20, 119, -232, 132], [1, -23, 177, -545, 550], 0, 0, []], [[1], [1, -20, 119, -232, 132], [1, -23, 177, -545, 550], 1, 0, []]]}

end A025990

/-! ## A025990.P1830028636578940186

`A016308(n+1)-A016301(n+1)`
-/

namespace A025990.P1830028636578940186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016308 (n + 1) - A016301 (n + 1)

end

end A025990.P1830028636578940186

namespace A025990

/-- `A016308(n+1)-A016301(n+1)` -/
def P1830028636578940186.Spec : Prop :=
  ∀ n, P1830028636578940186.a n = A025990 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1830028636578940186.correct : P1830028636578940186.Spec := by
  sequence_tactic Tactics.common_recurrence [A025990] [A025990.P1830028636578940186.a, A025990.P10115998802854494895.a] [A016301, A016301.P8959792118844571756.a, A016308, A016308.P3432297855425964955.a] {expansion := "canonical", numerator := [1], denominator := [1, -24, 195, -632, 660], common := [1, -24, 195, -632, 660], part := [1, -24, 195, -632, 660], cofactor := [1], base := 4, partial_sum := 0, terms := [[[1], [1, -18, 87, -110], [1, -6], 1, 0, []], [[1], [1, -19, 100, -132], [1, -5], 1, 0, []]]}

end A025990

/-!
# A025991: Expansion of 1/((1-2*x)*(1-5*x)*(1-6*x)*(1-12*x)).

The programs for A025991, the canonical program `A025991.P12565966242569319167` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025991 has offset 0).

The definition of A025991 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-25x+208x^2-684x^3+720x^4))` (program `A025991.P12565966242569319167`, by `A025991.P12565966242569319167.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025991.P12565966242569319167

`ogf(1/(1-25x+208x^2-684x^3+720x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025991

/-- `ogf(1/(1-25x+208x^2-684x^3+720x^4))` -/
def P12565966242569319167.Spec : Prop :=
  ∀ n, P12565966242569319167.a n = A025991 n

theorem P12565966242569319167.correct : P12565966242569319167.Spec := by
  intro n
  simp only [A025991]

end A025991

/-! ## A025991.P16560509148977468223

`(5^(n+1)-2^(n+1))/3+18*a(n-1)-72*a(n-2)` with `a(0)=1, a(1)=25`
-/

namespace A025991.P16560509148977468223
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 25] fun n a =>
  ((5 ^ (n + 1) : ℤ) - (2 ^ (n + 1) : ℤ) : ℚ) / 3 + 18 * a (n - 1) - 72 * a (n - 2)

end

end A025991.P16560509148977468223

namespace A025991

/-- `(5^(n+1)-2^(n+1))/3+18*a(n-1)-72*a(n-2)` -/
def P16560509148977468223.Spec : Prop :=
  ∀ n, P16560509148977468223.a n = (A025991 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P16560509148977468223.correct : P16560509148977468223.Spec := by
  sequence_tactic Tactics.generating_function [A025991] [A025991.P16560509148977468223.a, A025991.P12565966242569319167.a] [] {numerator := [1], denominator := [1, -25, 208, -684, 720], expansion := "canonical", seeds := 2, shifts := [1, 2], features := ["zpow"]}

end A025991

/-! ## A025991.P7360598141455786013

`A019869(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A025991.P7360598141455786013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A019869 n + 2 * a (n - 1)

end

end A025991.P7360598141455786013

namespace A025991

/-- `A019869(n)+2*a(n-1)` -/
def P7360598141455786013.Spec : Prop :=
  ∀ n, P7360598141455786013.a n = A025991 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7360598141455786013.correct : P7360598141455786013.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025991] [A025991.P7360598141455786013.a, A025991.P12565966242569319167.a] [A019869, A019869.P11901844433256020869.a]

end A025991

/-! ## A025991.P9566958605628594951

`A016295(n)+12*a(n-1)` with `a(0)=1`
-/

namespace A025991.P9566958605628594951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016295 n + 12 * a (n - 1)

end

end A025991.P9566958605628594951

namespace A025991

/-- `A016295(n)+12*a(n-1)` -/
def P9566958605628594951.Spec : Prop :=
  ∀ n, P9566958605628594951.a n = A025991 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9566958605628594951.correct : P9566958605628594951.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025991] [A025991.P9566958605628594951.a, A025991.P12565966242569319167.a] [A016295, A016295.P3620322207642147741.a]

end A025991

/-! ## A025991.P4787005643079439178

`2*A016302(n)-A016295(n)`
-/

namespace A025991.P4787005643079439178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016302 n - A016295 n

end

end A025991.P4787005643079439178

namespace A025991

/-- `2*A016302(n)-A016295(n)` -/
def P4787005643079439178.Spec : Prop :=
  ∀ n, P4787005643079439178.a n = A025991 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4787005643079439178.correct : P4787005643079439178.Spec := by
  sequence_tactic Tactics.common_recurrence [A025991] [A025991.P4787005643079439178.a, A025991.P12565966242569319167.a] [A016295, A016295.P3620322207642147741.a, A016302, A016302.P9536460820128176053.a] {expansion := "canonical", numerator := [1], denominator := [1, -25, 208, -684, 720], common := [1, -25, 208, -684, 720], part := [1, -25, 208, -684, 720], cofactor := [1], base := 4, partial_sum := 0, terms := [[[1], [1, -13, 52, -60], [1, -12], 0, 0, []], [[1], [1, -19, 94, -120], [1, -6], 0, 0, []]]}

end A025991

/-! ## A025991.P15359022432802582470

`A025970(n)+A025970(n)-A025964(n)`
-/

namespace A025991.P15359022432802582470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025970 n + (A025970 n - A025964 n)

end

end A025991.P15359022432802582470

namespace A025991

/-- `A025970(n)+A025970(n)-A025964(n)` -/
def P15359022432802582470.Spec : Prop :=
  ∀ n, P15359022432802582470.a n = A025991 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15359022432802582470.correct : P15359022432802582470.Spec := by
  sequence_tactic Tactics.common_recurrence [A025991] [A025991.P15359022432802582470.a, A025991.P12565966242569319167.a] [A025964, A025964.P5490970805256872022.a, A025970, A025970.P16565674075204638229.a] {expansion := "canonical", numerator := [1], denominator := [1, -25, 208, -684, 720], common := [1, -48, 953, -10214, 64692, -248008, 561504, -685440, 345600], part := [1, -48, 953, -10214, 64692, -248008, 561504, -685440, 345600], cofactor := [1, -23, 170, -496, 480], base := 8, partial_sum := 0, terms := [[[1], [1, -23, 170, -496, 480], [1, -25, 208, -684, 720], 0, 0, []], [[1], [1, -24, 188, -576, 576], [1, -24, 189, -590, 600], 0, 0, []]]}

end A025991

/-! ## A025991.P10229344082768978251

`Δ[A021214(n)-A021164(n)]`
-/

namespace A025991.P10229344082768978251
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021214 n - A021164 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025991.P10229344082768978251

namespace A025991

/-- `Δ[A021214(n)-A021164(n)]` -/
def P10229344082768978251.Spec : Prop :=
  ∀ n, P10229344082768978251.a n = A025991 n

/-- Found by the tactic `common_recurrence`. -/
theorem P10229344082768978251.correct : P10229344082768978251.Spec := by
  sequence_tactic Tactics.common_recurrence [A025991] [A025991.P10229344082768978251.f1, A025991.P10229344082768978251.a, A025991.P12565966242569319167.a] [A021164, A021164.P11643823099446317434.a, A021214, A021214.P6466897203467107416.a] {expansion := "canonical", numerator := [1], denominator := [1, -25, 208, -684, 720], common := [1, -45, 821, -7883, 43374, -139204, 252696, -236160, 86400], part := [1, -45, 821, -7883, 43374, -139204, 252696, -236160, 86400], cofactor := [1, -20, 113, -214, 120], base := 8, partial_sum := 0, terms := [[[1], [1, -20, 113, -214, 120], [1, -25, 208, -684, 720], 0, 0, []], [[1], [1, -20, 113, -214, 120], [1, -25, 208, -684, 720], 1, 0, []], [[1], [1, -21, 128, -252, 144], [1, -24, 189, -590, 600], 0, 0, []], [[1], [1, -21, 128, -252, 144], [1, -24, 189, -590, 600], 1, 0, []]]}

end A025991

/-! ## A025991.P2016670576511434875

`2*A025970(n)-A025964(n)`
-/

namespace A025991.P2016670576511434875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025970 n - A025964 n

end

end A025991.P2016670576511434875

namespace A025991

/-- `2*A025970(n)-A025964(n)` -/
def P2016670576511434875.Spec : Prop :=
  ∀ n, P2016670576511434875.a n = A025991 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2016670576511434875.correct : P2016670576511434875.Spec := by
  sequence_tactic Tactics.common_recurrence [A025991] [A025991.P2016670576511434875.a, A025991.P12565966242569319167.a] [A025964, A025964.P5490970805256872022.a, A025970, A025970.P16565674075204638229.a] {expansion := "canonical", numerator := [1], denominator := [1, -25, 208, -684, 720], common := [1, -48, 953, -10214, 64692, -248008, 561504, -685440, 345600], part := [1, -48, 953, -10214, 64692, -248008, 561504, -685440, 345600], cofactor := [1, -23, 170, -496, 480], base := 8, partial_sum := 0, terms := [[[1], [1, -23, 170, -496, 480], [1, -25, 208, -684, 720], 0, 0, []], [[1], [1, -24, 188, -576, 576], [1, -24, 189, -590, 600], 0, 0, []]]}

end A025991

/-! ## A025991.P11261352888838374841

`(A028114(n)+A025964(n))/2`
-/

namespace A025991.P11261352888838374841
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028114 n + A025964 n : ℚ) / 2

end

end A025991.P11261352888838374841

namespace A025991

/-- `(A028114(n)+A025964(n))/2` -/
def P11261352888838374841.Spec : Prop :=
  ∀ n, P11261352888838374841.a n = (A025991 n : ℚ)

end A025991

/-!
# A025992: Expansion of 1/((1-2*x)*(1-5*x)*(1-7*x)*(1-8*x)).

The programs for A025992, the canonical program `A025992.P5128376610333864294` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025992 has offset 0).

The definition of A025992 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-22x+171x^2-542x^3+560x^4))` (program `A025992.P5128376610333864294`, by `A025992.P5128376610333864294.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025992.P5128376610333864294

`ogf(1/(1-22x+171x^2-542x^3+560x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025992

/-- `ogf(1/(1-22x+171x^2-542x^3+560x^4))` -/
def P5128376610333864294.Spec : Prop :=
  ∀ n, P5128376610333864294.a n = A025992 n

theorem P5128376610333864294.correct : P5128376610333864294.Spec := by
  intro n
  simp only [A025992]

end A025992

/-! ## A025992.P791304405854903833

`(5*8^(n+3)-9*7^(n+3)+5^(n+4)-2^(n+3))/90`
-/

namespace A025992.P791304405854903833
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((5 * 8 ^ (n + 3) : ℤ) - (9 * 7 ^ (n + 3) : ℤ) + (5 ^ (n + 4) : ℤ) - (2 ^ (n + 3) : ℤ) : ℚ) / 90

end

end A025992.P791304405854903833

namespace A025992

/-- `(5*8^(n+3)-9*7^(n+3)+5^(n+4)-2^(n+3))/90` -/
def P791304405854903833.Spec : Prop :=
  ∀ n, P791304405854903833.a n = (A025992 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P791304405854903833.correct : P791304405854903833.Spec := by
  sequence_tactic Tactics.generating_function [A025992] [A025992.P791304405854903833.a, A025992.P5128376610333864294.a] [] {numerator := [1], denominator := [1, -22, 171, -542, 560], expansion := "canonical", features := ["zpow"]}

end A025992

/-! ## A025992.P9850682406105734367

`a(n-1)+A019928(n)+a(n-1)` with `a(0)=1`
-/

namespace A025992.P9850682406105734367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A019928 n + a (n - 1))

end

end A025992.P9850682406105734367

namespace A025992

/-- `a(n-1)+A019928(n)+a(n-1)` -/
def P9850682406105734367.Spec : Prop :=
  ∀ n, P9850682406105734367.a n = A025992 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9850682406105734367.correct : P9850682406105734367.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025992] [A025992.P9850682406105734367.a, A025992.P5128376610333864294.a] [A019928, A019928.P15031355812318697502.a]

end A025992

/-! ## A025992.P16734346776357601338

`Δ[A021129(n)-A021124(n)]`
-/

namespace A025992.P16734346776357601338
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021129 n - A021124 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025992.P16734346776357601338

namespace A025992

/-- `Δ[A021129(n)-A021124(n)]` -/
def P16734346776357601338.Spec : Prop :=
  ∀ n, P16734346776357601338.a n = A025992 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16734346776357601338.correct : P16734346776357601338.Spec := by
  sequence_tactic Tactics.common_recurrence [A025992] [A025992.P16734346776357601338.f1, A025992.P16734346776357601338.a, A025992.P5128376610333864294.a] [A021124, A021124.P13976478902979080514.a, A021129, A021129.P11801104752661509616.a] {expansion := "canonical", numerator := [1], denominator := [1, -22, 171, -542, 560], common := [1, -37, 574, -4842, 24081, -71565, 122768, -110180, 39200], part := [1, -37, 574, -4842, 24081, -71565, 122768, -110180, 39200], cofactor := [1, -15, 73, -129, 70], base := 8, partial_sum := 0, terms := [[[1], [1, -15, 73, -129, 70], [1, -22, 171, -542, 560], 0, 0, []], [[1], [1, -15, 73, -129, 70], [1, -22, 171, -542, 560], 1, 0, []], [[1], [1, -16, 81, -146, 80], [1, -21, 157, -483, 490], 0, 0, []], [[1], [1, -16, 81, -146, 80], [1, -21, 157, -483, 490], 1, 0, []]]}

end A025992

/-! ## A025992.P1606967716400880925

`2*A025943(n)-A025932(n)`
-/

namespace A025992.P1606967716400880925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025943 n - A025932 n

end

end A025992.P1606967716400880925

namespace A025992

/-- `2*A025943(n)-A025932(n)` -/
def P1606967716400880925.Spec : Prop :=
  ∀ n, P1606967716400880925.a n = A025992 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1606967716400880925.correct : P1606967716400880925.Spec := by
  sequence_tactic Tactics.common_recurrence [A025992] [A025992.P1606967716400880925.a, A025992.P5128376610333864294.a] [A025932, A025932.P6774253899231698380.a, A025943, A025943.P2575977716037337469.a] {expansion := "canonical", numerator := [1], denominator := [1, -22, 171, -542, 560], common := [1, -40, 678, -6340, 35653, -123060, 253876, -285760, 134400], part := [1, -40, 678, -6340, 35653, -123060, 253876, -285760, 134400], cofactor := [1, -18, 111, -278, 240], base := 8, partial_sum := 0, terms := [[[1], [1, -18, 111, -278, 240], [1, -22, 171, -542, 560], 0, 0, []], [[1], [1, -20, 137, -370, 336], [1, -20, 141, -410, 400], 0, 0, []]]}

end A025992

/-! ## A025992.P18198976674746332880

`2*A025987(n)-A025986(n)`
-/

namespace A025992.P18198976674746332880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025987 n - A025986 n

end

end A025992.P18198976674746332880

namespace A025992

/-- `2*A025987(n)-A025986(n)` -/
def P18198976674746332880.Spec : Prop :=
  ∀ n, P18198976674746332880.a n = A025992 n

/-- Found by the tactic `common_recurrence`. -/
theorem P18198976674746332880.correct : P18198976674746332880.Spec := by
  sequence_tactic Tactics.common_recurrence [A025992] [A025992.P18198976674746332880.a, A025992.P5128376610333864294.a] [A025986, A025986.P8880151194657952995.a, A025987, A025987.P5637967950194534393.a] {expansion := "canonical", numerator := [1], denominator := [1, -22, 171, -542, 560], common := [1, -42, 754, -7532, 45601, -170450, 381708, -465080, 235200], part := [1, -42, 754, -7532, 45601, -170450, 381708, -465080, 235200], cofactor := [1, -20, 143, -424, 420], base := 8, partial_sum := 0, terms := [[[1], [1, -20, 143, -424, 420], [1, -22, 171, -542, 560], 0, 0, []], [[1], [1, -21, 156, -476, 480], [1, -21, 157, -483, 490], 0, 0, []]]}

end A025992

/-! ## A025992.P3465643533260135631

`A016297(n+1)-A016296(n+1)`
-/

namespace A025992.P3465643533260135631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016297 (n + 1) - A016296 (n + 1)

end

end A025992.P3465643533260135631

namespace A025992

/-- `A016297(n+1)-A016296(n+1)` -/
def P3465643533260135631.Spec : Prop :=
  ∀ n, P3465643533260135631.a n = A025992 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3465643533260135631.correct : P3465643533260135631.Spec := by
  sequence_tactic Tactics.common_recurrence [A025992] [A025992.P3465643533260135631.a, A025992.P5128376610333864294.a] [A016296, A016296.P14472339762622013823.a, A016297, A016297.P4364611020213193519.a] {expansion := "canonical", numerator := [1], denominator := [1, -22, 171, -542, 560], common := [1, -22, 171, -542, 560], part := [1, -22, 171, -542, 560], cofactor := [1], base := 4, partial_sum := 0, terms := [[[1], [1, -14, 59, -70], [1, -8], 1, 0, []], [[1], [1, -15, 66, -80], [1, -7], 1, 0, []]]}

end A025992

/-! ## A025992.P13949991718361391240

`2*A025993(n)-A025997(n)`
-/

namespace A025992.P13949991718361391240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025993 n - A025997 n

end

end A025992.P13949991718361391240

namespace A025992

/-- `2*A025993(n)-A025997(n)` -/
def P13949991718361391240.Spec : Prop :=
  ∀ n, P13949991718361391240.a n = A025992 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13949991718361391240.correct : P13949991718361391240.Spec := by
  sequence_tactic Tactics.common_recurrence [A025992] [A025992.P13949991718361391240.a, A025992.P5128376610333864294.a] [A025993, A025993.P17603860264064529613.a, A025997, A025997.P9988080924420042388.a] {expansion := "canonical", numerator := [1], denominator := [1, -22, 171, -542, 560], common := [1, -45, 862, -9146, 58513, -229781, 537072, -678020, 352800], part := [1, -45, 862, -9146, 58513, -229781, 537072, -678020, 352800], cofactor := [1, -23, 185, -601, 630], base := 8, partial_sum := 0, terms := [[[1], [1, -23, 185, -601, 630], [1, -22, 171, -542, 560], 0, 0, []], [[1], [1, -24, 201, -674, 720], [1, -21, 157, -483, 490], 0, 0, []]]}

end A025992

/-! ## A025992.P12452706941081065146

`2*A025995(n)-A028007(n)`
-/

namespace A025992.P12452706941081065146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025995 n - A028007 n

end

end A025992.P12452706941081065146

namespace A025992

/-- `2*A025995(n)-A028007(n)` -/
def P12452706941081065146.Spec : Prop :=
  ∀ n, P12452706941081065146.a n = A025992 n

end A025992

/-!
# A025993: Expansion of 1/((1-2*x)*(1-5*x)*(1-7*x)*(1-9*x)).

The programs for A025993, the canonical program `A025993.P17603860264064529613` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025993 has offset 0).

The definition of A025993 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-23x+185x^2-601x^3+630x^4))` (program `A025993.P17603860264064529613`, by `A025993.P17603860264064529613.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025993.P558647285130040744

`(5^(n+1)-2^(n+1))/3+16*a(n-1)-63*a(n-2)` with `a(0)=1, a(1)=23`
-/

namespace A025993.P558647285130040744
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 23] fun n a =>
  ((5 ^ (n + 1) : ℤ) - (2 ^ (n + 1) : ℤ) : ℚ) / 3 + 16 * a (n - 1) - 63 * a (n - 2)

end

end A025993.P558647285130040744

namespace A025993

/-- `(5^(n+1)-2^(n+1))/3+16*a(n-1)-63*a(n-2)` -/
def P558647285130040744.Spec : Prop :=
  ∀ n, P558647285130040744.a n = (A025993 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P558647285130040744.correct : P558647285130040744.Spec := by
  sequence_tactic Tactics.generating_function [A025993] [A025993.P558647285130040744.a, A025993.P17603860264064529613.a] [] {numerator := [1], denominator := [1, -23, 185, -601, 630], expansion := "canonical", seeds := 2, shifts := [1, 2], features := ["zpow"]}

end A025993

/-! ## A025993.P17603860264064529613

`ogf(1/(1-23x+185x^2-601x^3+630x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025993

/-- `ogf(1/(1-23x+185x^2-601x^3+630x^4))` -/
def P17603860264064529613.Spec : Prop :=
  ∀ n, P17603860264064529613.a n = A025993 n

theorem P17603860264064529613.correct : P17603860264064529613.Spec := by
  intro n
  simp only [A025993]

end A025993

/-! ## A025993.P15155185953094358751

`a(n-1)+A019943(n)+a(n-1)` with `a(0)=1`
-/

namespace A025993.P15155185953094358751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A019943 n + a (n - 1))

end

end A025993.P15155185953094358751

namespace A025993

/-- `a(n-1)+A019943(n)+a(n-1)` -/
def P15155185953094358751.Spec : Prop :=
  ∀ n, P15155185953094358751.a n = A025993 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15155185953094358751.correct : P15155185953094358751.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025993] [A025993.P15155185953094358751.a, A025993.P17603860264064529613.a] [A019943, A019943.P8023524826576985925.a]

end A025993

/-! ## A025993.P2001639002292906388

`2*A021229(n)-A021124(n)`
-/

namespace A025993.P2001639002292906388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021229 n - A021124 n

end

end A025993.P2001639002292906388

namespace A025993

/-- `2*A021229(n)-A021124(n)` -/
def P2001639002292906388.Spec : Prop :=
  ∀ n, P2001639002292906388.a n = A025993 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2001639002292906388.correct : P2001639002292906388.Spec := by
  sequence_tactic Tactics.common_recurrence [A025993] [A025993.P2001639002292906388.a, A025993.P17603860264064529613.a] [A021124, A021124.P13976478902979080514.a, A021229, A021229.P11328576648863332156.a] {expansion := "canonical", numerator := [1], denominator := [1, -23, 185, -601, 630], common := [1, -38, 603, -5184, 26187, -78798, 136469, -123340, 44100], part := [1, -38, 603, -5184, 26187, -78798, 136469, -123340, 44100], cofactor := [1, -15, 73, -129, 70], base := 8, partial_sum := 0, terms := [[[1], [1, -15, 73, -129, 70], [1, -23, 185, -601, 630], 0, 0, []], [[1], [1, -19, 113, -221, 126], [1, -19, 129, -365, 350], 0, 0, []]]}

end A025993

/-! ## A025993.P7728419039587973171

`2*A025944(n)-A025933(n)`
-/

namespace A025993.P7728419039587973171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025944 n - A025933 n

end

end A025993.P7728419039587973171

namespace A025993

/-- `2*A025944(n)-A025933(n)` -/
def P7728419039587973171.Spec : Prop :=
  ∀ n, P7728419039587973171.a n = A025993 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7728419039587973171.correct : P7728419039587973171.Spec := by
  sequence_tactic Tactics.common_recurrence [A025993] [A025993.P7728419039587973171.a, A025993.P17603860264064529613.a] [A025933, A025933.P2437984052192019539.a, A025944, A025944.P1272182225050074504.a] {expansion := "canonical", numerator := [1], denominator := [1, -23, 185, -601, 630], common := [1, -42, 743, -7208, 41811, -148066, 311889, -356940, 170100], part := [1, -42, 743, -7208, 41811, -148066, 311889, -356940, 170100], cofactor := [1, -19, 121, -309, 270], base := 8, partial_sum := 0, terms := [[[1], [1, -19, 121, -309, 270], [1, -23, 185, -601, 630], 0, 0, []], [[1], [1, -21, 149, -411, 378], [1, -21, 153, -455, 450], 0, 0, []]]}

end A025993

/-! ## A025993.P4393935386601889890

`(A025997(n)+A025992(n))/2`
-/

namespace A025993.P4393935386601889890
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A025997 n + A025992 n : ℚ) / 2

end

end A025993.P4393935386601889890

namespace A025993

/-- `(A025997(n)+A025992(n))/2` -/
def P4393935386601889890.Spec : Prop :=
  ∀ n, P4393935386601889890.a n = (A025993 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P4393935386601889890.correct : P4393935386601889890.Spec := by
  sequence_tactic Tactics.common_recurrence [A025993] [A025993.P4393935386601889890.a, A025993.P17603860264064529613.a] [A025992, A025992.P5128376610333864294.a, A025997, A025997.P9988080924420042388.a] {expansion := "canonical", numerator := [1], denominator := [1, -23, 185, -601, 630], common := [1, -45, 862, -9146, 58513, -229781, 537072, -678020, 352800], part := [1, -45, 862, -9146, 58513, -229781, 537072, -678020, 352800], cofactor := [1, -22, 171, -542, 560], base := 8, partial_sum := 0, terms := [[[1], [1, -22, 171, -542, 560], [1, -23, 185, -601, 630], 0, 0, []], [[1], [1, -24, 201, -674, 720], [1, -21, 157, -483, 490], 0, 0, []]]}

end A025993

/-! ## A025993.P14907921221374869763

`∑[2*A016312(n)-A016296(n)]`
-/

namespace A025993.P14907921221374869763
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016312 n - A016296 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A025993.P14907921221374869763

namespace A025993

/-- `∑[2*A016312(n)-A016296(n)]` -/
def P14907921221374869763.Spec : Prop :=
  ∀ n, P14907921221374869763.a n = A025993 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14907921221374869763.correct : P14907921221374869763.Spec := by
  sequence_tactic Tactics.common_recurrence [A025993] [A025993.P14907921221374869763.f1, A025993.P14907921221374869763.a, A025993.P17603860264064529613.a] [A016296, A016296.P14472339762622013823.a, A016312, A016312.P11406788407636616888.a] {expansion := "canonical", numerator := [1], denominator := [1, -23, 185, -601, 630], common := [1, -24, 208, -786, 1231, -630], part := [1, -23, 185, -601, 630], cofactor := [1, -1], base := 5, partial_sum := 1, terms := [[[1], [1, -14, 59, -70], [1, -9], 0, 0, []], [[1], [1, -18, 95, -126], [1, -5], 0, 0, []]]}

end A025993

/-! ## A025993.P16962401657102463410

`(A016298(n+1)-A016296(n+1))/2`
-/

namespace A025993.P16962401657102463410
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016298 (n + 1) - A016296 (n + 1) : ℚ) / 2

end

end A025993.P16962401657102463410

namespace A025993

/-- `(A016298(n+1)-A016296(n+1))/2` -/
def P16962401657102463410.Spec : Prop :=
  ∀ n, P16962401657102463410.a n = (A025993 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P16962401657102463410.correct : P16962401657102463410.Spec := by
  sequence_tactic Tactics.common_recurrence [A025993] [A025993.P16962401657102463410.a, A025993.P17603860264064529613.a] [A016296, A016296.P14472339762622013823.a, A016298, A016298.P4630635340952147726.a] {expansion := "canonical", numerator := [1], denominator := [1, -23, 185, -601, 630], common := [1, -23, 185, -601, 630], part := [1, -23, 185, -601, 630], cofactor := [1], base := 4, partial_sum := 0, terms := [[[1], [1, -14, 59, -70], [1, -9], 1, 0, []], [[1], [1, -16, 73, -90], [1, -7], 1, 0, []]]}

end A025993

/-! ## A025993.P998947509879921834

`A021224(n)+A021264(n)-A021124(n)`
-/

namespace A025993.P998947509879921834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021224 n + (A021264 n - A021124 n)

end

end A025993.P998947509879921834

namespace A025993

/-- `A021224(n)+A021264(n)-A021124(n)` -/
def P998947509879921834.Spec : Prop :=
  ∀ n, P998947509879921834.a n = A025993 n

/-- Found by the tactic `common_recurrence`. -/
theorem P998947509879921834.correct : P998947509879921834.Spec := by
  sequence_tactic Tactics.common_recurrence [A025993] [A025993.P998947509879921834.a, A025993.P17603860264064529613.a] [A021124, A021124.P13976478902979080514.a, A021224, A021224.P759418163543006549.a, A021264, A021264.P9366244983471317747.a] {expansion := "canonical", numerator := [1], denominator := [1, -23, 185, -601, 630], common := [1, -56, 1390, -20150, 189244, -1207766, 5346062, -16461610, 34855475, -49344058, 44248148, -22545880, 4939200], part := [1, -56, 1390, -20150, 189244, -1207766, 5346062, -16461610, 34855475, -49344058, 44248148, -22545880, 4939200], cofactor := [1, -33, 446, -3186, 12993, -30681, 40928, -28308, 7840], base := 12, partial_sum := 0, terms := [[[1], [1, -15, 73, -129, 70], [1, -41, 702, -6498, 35169, -112449, 204608, -192052, 70560], 0, 0, []], [[1], [1, -18, 103, -198, 112], [1, -38, 603, -5184, 26187, -78798, 136469, -123340, 44100], 0, 0, []], [[1], [1, -20, 125, -250, 144], [1, -36, 545, -4500, 21975, -64332, 109067, -97020, 34300], 0, 0, []]]}

end A025993

/-! ## A025993.P3694811808024080824

`A025933(n)+A025988(n)-A025937(n)`
-/

namespace A025993.P3694811808024080824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025933 n + (A025988 n - A025937 n)

end

end A025993.P3694811808024080824

namespace A025993

/-- `A025933(n)+A025988(n)-A025937(n)` -/
def P3694811808024080824.Spec : Prop :=
  ∀ n, P3694811808024080824.a n = A025993 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3694811808024080824.correct : P3694811808024080824.Spec := by
  sequence_tactic Tactics.common_recurrence [A025993] [A025993.P3694811808024080824.a, A025993.P17603860264064529613.a] [A025933, A025933.P2437984052192019539.a, A025937, A025937.P16511030986786114502.a, A025988, A025988.P17696563055670888345.a] {expansion := "canonical", numerator := [1], denominator := [1, -23, 185, -601, 630], common := [1, -60, 1612, -25616, 267862, -1939736, 9964860, -36560384, 95017857, -170532684, 200616048, -138937680, 42865200], part := [1, -60, 1612, -25616, 267862, -1939736, 9964860, -36560384, 95017857, -170532684, 200616048, -138937680, 42865200], cofactor := [1, -37, 576, -4922, 25229, -79413, 149994, -155628, 68040], base := 12, partial_sum := 0, terms := [[[1], [1, -19, 121, -309, 270], [1, -41, 712, -6818, 39229, -138329, 290898, -332892, 158760], 0, 0, []], [[1], [1, -18, 113, -288, 252], [1, -42, 743, -7208, 41811, -148066, 311889, -356940, 170100], 0, 0, []], [[1], [1, -22, 169, -528, 540], [1, -38, 607, -5312, 27811, -89150, 170985, -179676, 79380], 0, 0, []]]}

end A025993

/-!
# A025994: Expansion of 1/((1-2*x)*(1-5*x)*(1-7*x)*(1-10*x)).

The programs for A025994, the canonical program `A025994.P1423662015105356385` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025994 has offset 0).

The definition of A025994 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-24x+199x^2-660x^3+700x^4))` (program `A025994.P1423662015105356385`, by `A025994.P1423662015105356385.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025994.P1423662015105356385

`ogf(1/(1-24x+199x^2-660x^3+700x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025994

/-- `ogf(1/(1-24x+199x^2-660x^3+700x^4))` -/
def P1423662015105356385.Spec : Prop :=
  ∀ n, P1423662015105356385.a n = A025994 n

theorem P1423662015105356385.correct : P1423662015105356385.Spec := by
  intro n
  simp only [A025994]

end A025994

/-! ## A025994.P4820431556971117889

`(5^(n+1)-2^(n+1))/3+17*a(n-1)-70*a(n-2)` with `a(0)=1, a(1)=24`
-/

namespace A025994.P4820431556971117889
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 24] fun n a =>
  ((5 ^ (n + 1) : ℤ) - (2 ^ (n + 1) : ℤ) : ℚ) / 3 + 17 * a (n - 1) - 70 * a (n - 2)

end

end A025994.P4820431556971117889

namespace A025994

/-- `(5^(n+1)-2^(n+1))/3+17*a(n-1)-70*a(n-2)` -/
def P4820431556971117889.Spec : Prop :=
  ∀ n, P4820431556971117889.a n = (A025994 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P4820431556971117889.correct : P4820431556971117889.Spec := by
  sequence_tactic Tactics.generating_function [A025994] [A025994.P4820431556971117889.a, A025994.P1423662015105356385.a] [] {numerator := [1], denominator := [1, -24, 199, -660, 700], expansion := "canonical", seeds := 2, shifts := [1, 2], features := ["zpow"]}

end A025994

/-! ## A025994.P4448241438150388100

`A019958(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A025994.P4448241438150388100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A019958 n + 2 * a (n - 1)

end

end A025994.P4448241438150388100

namespace A025994

/-- `A019958(n)+2*a(n-1)` -/
def P4448241438150388100.Spec : Prop :=
  ∀ n, P4448241438150388100.a n = A025994 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4448241438150388100.correct : P4448241438150388100.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025994] [A025994.P4448241438150388100.a, A025994.P1423662015105356385.a] [A019958, A019958.P9728189556524321835.a]

end A025994

/-! ## A025994.P4114195397769929382

`2*A016313(n)-A016296(n)`
-/

namespace A025994.P4114195397769929382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016313 n - A016296 n

end

end A025994.P4114195397769929382

namespace A025994

/-- `2*A016313(n)-A016296(n)` -/
def P4114195397769929382.Spec : Prop :=
  ∀ n, P4114195397769929382.a n = A025994 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4114195397769929382.correct : P4114195397769929382.Spec := by
  sequence_tactic Tactics.common_recurrence [A025994] [A025994.P4114195397769929382.a, A025994.P1423662015105356385.a] [A016296, A016296.P14472339762622013823.a, A016313, A016313.P8200083047995504706.a] {expansion := "canonical", numerator := [1], denominator := [1, -24, 199, -660, 700], common := [1, -24, 199, -660, 700], part := [1, -24, 199, -660, 700], cofactor := [1], base := 4, partial_sum := 0, terms := [[[1], [1, -14, 59, -70], [1, -10], 0, 0, []], [[1], [1, -19, 104, -140], [1, -5], 0, 0, []]]}

end A025994

/-! ## A025994.P12891074199104411966

`2*A025962(n)-A025959(n)`
-/

namespace A025994.P12891074199104411966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025962 n - A025959 n

end

end A025994.P12891074199104411966

namespace A025994

/-- `2*A025962(n)-A025959(n)` -/
def P12891074199104411966.Spec : Prop :=
  ∀ n, P12891074199104411966.a n = A025994 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12891074199104411966.correct : P12891074199104411966.Spec := by
  sequence_tactic Tactics.common_recurrence [A025994] [A025994.P12891074199104411966.a, A025994.P1423662015105356385.a] [A025959, A025959.P5075423728799466021.a, A025962, A025962.P11549914178098841906.a] {expansion := "canonical", numerator := [1], denominator := [1, -24, 199, -660, 700], common := [1, -42, 746, -7308, 43089, -156114, 338180, -399000, 196000], part := [1, -42, 746, -7308, 43089, -156114, 338180, -399000, 196000], cofactor := [1, -18, 115, -306, 280], base := 8, partial_sum := 0, terms := [[[1], [1, -18, 115, -306, 280], [1, -24, 199, -660, 700], 0, 0, []], [[1], [1, -21, 148, -420, 400], [1, -21, 157, -483, 490], 0, 0, []]]}

end A025994

/-! ## A025994.P4887400252127511271

`A025945(n)+A025945(n)-A025934(n)`
-/

namespace A025994.P4887400252127511271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025945 n + (A025945 n - A025934 n)

end

end A025994.P4887400252127511271

namespace A025994

/-- `A025945(n)+A025945(n)-A025934(n)` -/
def P4887400252127511271.Spec : Prop :=
  ∀ n, P4887400252127511271.a n = A025994 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4887400252127511271.correct : P4887400252127511271.Spec := by
  sequence_tactic Tactics.common_recurrence [A025994] [A025994.P4887400252127511271.a, A025994.P1423662015105356385.a] [A025934, A025934.P7806361068706034674.a, A025945, A025945.P11866499576573147729.a] {expansion := "canonical", numerator := [1], denominator := [1, -24, 199, -660, 700], common := [1, -44, 810, -8124, 48429, -175320, 375800, -436000, 210000], part := [1, -44, 810, -8124, 48429, -175320, 375800, -436000, 210000], cofactor := [1, -20, 131, -340, 300], base := 8, partial_sum := 0, terms := [[[1], [1, -20, 131, -340, 300], [1, -24, 199, -660, 700], 0, 0, []], [[1], [1, -22, 161, -452, 420], [1, -22, 165, -500, 500], 0, 0, []]]}

end A025994

/-! ## A025994.P16469682764518322324

`2*A025945(n)-A025934(n)`
-/

namespace A025994.P16469682764518322324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025945 n - A025934 n

end

end A025994.P16469682764518322324

namespace A025994

/-- `2*A025945(n)-A025934(n)` -/
def P16469682764518322324.Spec : Prop :=
  ∀ n, P16469682764518322324.a n = A025994 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16469682764518322324.correct : P16469682764518322324.Spec := by
  sequence_tactic Tactics.common_recurrence [A025994] [A025994.P16469682764518322324.a, A025994.P1423662015105356385.a] [A025934, A025934.P7806361068706034674.a, A025945, A025945.P11866499576573147729.a] {expansion := "canonical", numerator := [1], denominator := [1, -24, 199, -660, 700], common := [1, -44, 810, -8124, 48429, -175320, 375800, -436000, 210000], part := [1, -44, 810, -8124, 48429, -175320, 375800, -436000, 210000], cofactor := [1, -20, 131, -340, 300], base := 8, partial_sum := 0, terms := [[[1], [1, -20, 131, -340, 300], [1, -24, 199, -660, 700], 0, 0, []], [[1], [1, -22, 161, -452, 420], [1, -22, 165, -500, 500], 0, 0, []]]}

end A025994

/-! ## A025994.P16073078321139372523

`Δ[(A021234(n)-A021124(n))/5]`
-/

namespace A025994.P16073078321139372523
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A021234 n - A021124 n : ℚ) / 5

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025994.P16073078321139372523

namespace A025994

/-- `Δ[(A021234(n)-A021124(n))/5]` -/
def P16073078321139372523.Spec : Prop :=
  ∀ n, P16073078321139372523.a n = (A025994 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P16073078321139372523.correct : P16073078321139372523.Spec := by
  sequence_tactic Tactics.common_recurrence [A025994] [A025994.P16073078321139372523.f1, A025994.P16073078321139372523.a, A025994.P1423662015105356385.a] [A021124, A021124.P13976478902979080514.a, A021234, A021234.P15410938248954583349.a] {expansion := "canonical", numerator := [1], denominator := [1, -24, 199, -660, 700], common := [1, -39, 632, -5526, 28293, -86031, 150170, -136500, 49000], part := [1, -39, 632, -5526, 28293, -86031, 150170, -136500, 49000], cofactor := [1, -15, 73, -129, 70], base := 8, partial_sum := 0, terms := [[[1], [1, -15, 73, -129, 70], [1, -24, 199, -660, 700], 0, 0, []], [[1], [1, -15, 73, -129, 70], [1, -24, 199, -660, 700], 1, 0, []], [[1], [1, -20, 123, -244, 140], [1, -19, 129, -365, 350], 0, 0, []], [[1], [1, -20, 123, -244, 140], [1, -19, 129, -365, 350], 1, 0, []]]}

end A025994

/-! ## A025994.P237876710754359592

`(A016313(n+1)-A016299(n+1))/2`
-/

namespace A025994.P237876710754359592
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016313 (n + 1) - A016299 (n + 1) : ℚ) / 2

end

end A025994.P237876710754359592

namespace A025994

/-- `(A016313(n+1)-A016299(n+1))/2` -/
def P237876710754359592.Spec : Prop :=
  ∀ n, P237876710754359592.a n = (A025994 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P237876710754359592.correct : P237876710754359592.Spec := by
  sequence_tactic Tactics.common_recurrence [A025994] [A025994.P237876710754359592.a, A025994.P1423662015105356385.a] [A016299, A016299.P5753995686852618426.a, A016313, A016313.P8200083047995504706.a] {expansion := "canonical", numerator := [1], denominator := [1, -24, 199, -660, 700], common := [1, -24, 199, -660, 700], part := [1, -24, 199, -660, 700], cofactor := [1], base := 4, partial_sum := 0, terms := [[[1], [1, -17, 80, -100], [1, -7], 1, 0, []], [[1], [1, -19, 104, -140], [1, -5], 1, 0, []]]}

end A025994

/-! ## A025994.P17811390121091351647

`A025992(n)+A028006(n)-A025998(n)`
-/

namespace A025994.P17811390121091351647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025992 n + (A028006 n - A025998 n)

end

end A025994.P17811390121091351647

namespace A025994

/-- `A025992(n)+A028006(n)-A025998(n)` -/
def P17811390121091351647.Spec : Prop :=
  ∀ n, P17811390121091351647.a n = A025994 n

end A025994

/-!
# A025995: Expansion of 1/((1-2x)(1-5x)(1-7x)(1-11x)).

The programs for A025995, the canonical program `A025995.P15709415879383879307` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025995 has offset 0).

The definition of A025995 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-25x+213x^2-719x^3+770x^4))` (program `A025995.P15709415879383879307`, by `A025995.P15709415879383879307.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025995.P15709415879383879307

`ogf(1/(1-25x+213x^2-719x^3+770x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025995

/-- `ogf(1/(1-25x+213x^2-719x^3+770x^4))` -/
def P15709415879383879307.Spec : Prop :=
  ∀ n, P15709415879383879307.a n = A025995 n

theorem P15709415879383879307.correct : P15709415879383879307.Spec := by
  intro n
  simp only [A025995]

end A025995

/-! ## A025995.P14892973181858954287

`A020000(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A025995.P14892973181858954287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A020000 n + 2 * a (n - 1)

end

end A025995.P14892973181858954287

namespace A025995

/-- `A020000(n)+2*a(n-1)` -/
def P14892973181858954287.Spec : Prop :=
  ∀ n, P14892973181858954287.a n = A025995 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14892973181858954287.correct : P14892973181858954287.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025995] [A025995.P14892973181858954287.a, A025995.P15709415879383879307.a] [A020000, A020000.P5455861845725218706.a]

end A025995

/-! ## A025995.P14702060536278965214

`2*A025935(n)-A025931(n)`
-/

namespace A025995.P14702060536278965214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025935 n - A025931 n

end

end A025995.P14702060536278965214

namespace A025995

/-- `2*A025935(n)-A025931(n)` -/
def P14702060536278965214.Spec : Prop :=
  ∀ n, P14702060536278965214.a n = A025995 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14702060536278965214.correct : P14702060536278965214.Spec := by
  sequence_tactic Tactics.common_recurrence [A025995] [A025995.P14702060536278965214.a, A025995.P15709415879383879307.a] [A025931, A025931.P6192433816313007881.a, A025935, A025935.P573524739943700715.a] {expansion := "canonical", numerator := [1], denominator := [1, -25, 213, -719, 770], common := [1, -42, 739, -7112, 40891, -143570, 300093, -341180, 161700], part := [1, -42, 739, -7112, 40891, -143570, 300093, -341180, 161700], cofactor := [1, -17, 101, -247, 210], base := 8, partial_sum := 0, terms := [[[1], [1, -17, 101, -247, 210], [1, -25, 213, -719, 770], 0, 0, []], [[1], [1, -21, 141, -371, 330], [1, -21, 157, -483, 490], 0, 0, []]]}

end A025995

/-! ## A025995.P5711757914706157697

`2*A025946(n)-A025935(n)`
-/

namespace A025995.P5711757914706157697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025946 n - A025935 n

end

end A025995.P5711757914706157697

namespace A025995

/-- `2*A025946(n)-A025935(n)` -/
def P5711757914706157697.Spec : Prop :=
  ∀ n, P5711757914706157697.a n = A025995 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5711757914706157697.correct : P5711757914706157697.Spec := by
  sequence_tactic Tactics.common_recurrence [A025995] [A025995.P5711757914706157697.a, A025995.P15709415879383879307.a] [A025935, A025935.P573524739943700715.a, A025946, A025946.P9825712097474966841.a] {expansion := "canonical", numerator := [1], denominator := [1, -25, 213, -719, 770], common := [1, -46, 879, -9088, 55507, -204822, 445609, -522940, 254100], part := [1, -46, 879, -9088, 55507, -204822, 445609, -522940, 254100], cofactor := [1, -21, 141, -371, 330], base := 8, partial_sum := 0, terms := [[[1], [1, -21, 141, -371, 330], [1, -25, 213, -719, 770], 0, 0, []], [[1], [1, -23, 173, -493, 462], [1, -23, 177, -545, 550], 0, 0, []]]}

end A025995

/-! ## A025995.P14060688257024110440

`A021154(n)+A021244(n)-A021124(n)`
-/

namespace A025995.P14060688257024110440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021154 n + (A021244 n - A021124 n)

end

end A025995.P14060688257024110440

namespace A025995

/-- `A021154(n)+A021244(n)-A021124(n)` -/
def P14060688257024110440.Spec : Prop :=
  ∀ n, P14060688257024110440.a n = A025995 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14060688257024110440.correct : P14060688257024110440.Spec := by
  sequence_tactic Tactics.common_recurrence [A025995] [A025995.P14060688257024110440.a, A025995.P15709415879383879307.a] [A021124, A021124.P13976478902979080514.a, A021154, A021154.P15016140758553112027.a, A021244, A021244.P14968163150115551335.a] {expansion := "canonical", numerator := [1], denominator := [1, -25, 213, -719, 770], common := [1, -40, 661, -5868, 30399, -93264, 163871, -149660, 53900], part := [1, -40, 661, -5868, 30399, -93264, 163871, -149660, 53900], cofactor := [1, -15, 73, -129, 70], base := 8, partial_sum := 0, terms := [[[1], [1, -15, 73, -129, 70], [1, -25, 213, -719, 770], 0, 0, []], [[1], [1, -19, 105, -197, 110], [1, -21, 157, -483, 490], 0, 0, []], [[1], [1, -21, 133, -267, 154], [1, -19, 129, -365, 350], 0, 0, []]]}

end A025995

/-! ## A025995.P6458281385708313843

`A025932(n)+A025950(n)-A025931(n)`
-/

namespace A025995.P6458281385708313843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025932 n + (A025950 n - A025931 n)

end

end A025995.P6458281385708313843

namespace A025995

/-- `A025932(n)+A025950(n)-A025931(n)` -/
def P6458281385708313843.Spec : Prop :=
  ∀ n, P6458281385708313843.a n = A025995 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6458281385708313843.correct : P6458281385708313843.Spec := by
  sequence_tactic Tactics.common_recurrence [A025995] [A025995.P6458281385708313843.a, A025995.P15709415879383879307.a] [A025931, A025931.P6192433816313007881.a, A025932, A025932.P6774253899231698380.a, A025950, A025950.P8020826076332995931.a] {expansion := "canonical", numerator := [1], denominator := [1, -25, 213, -719, 770], common := [1, -60, 1606, -25354, 262852, -1884562, 9577750, -34753702, 89339563, -158664234, 184819060, -126835800, 38808000], part := [1, -60, 1606, -25354, 262852, -1884562, 9577750, -34753702, 89339563, -158664234, 184819060, -126835800, 38808000], cofactor := [1, -35, 518, -4230, 20833, -63355, 116216, -117660, 50400], base := 12, partial_sum := 0, terms := [[[1], [1, -17, 101, -247, 210], [1, -43, 774, -7606, 44545, -158883, 336472, -386620, 184800], 0, 0, []], [[1], [1, -18, 111, -278, 240], [1, -42, 739, -7112, 40891, -143570, 300093, -341180, 161700], 0, 0, []], [[1], [1, -24, 189, -554, 528], [1, -36, 553, -4724, 24487, -78668, 152595, -163100, 73500], 0, 0, []]]}

end A025995

/-! ## A025995.P13534445099587299018

`A025944(n)+A025953(n)-A025935(n)`
-/

namespace A025995.P13534445099587299018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025944 n + (A025953 n - A025935 n)

end

end A025995.P13534445099587299018

namespace A025995

/-- `A025944(n)+A025953(n)-A025935(n)` -/
def P13534445099587299018.Spec : Prop :=
  ∀ n, P13534445099587299018.a n = A025995 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13534445099587299018.correct : P13534445099587299018.Spec := by
  sequence_tactic Tactics.common_recurrence [A025995] [A025995.P13534445099587299018.a, A025995.P15709415879383879307.a] [A025935, A025935.P573524739943700715.a, A025944, A025944.P1272182225050074504.a, A025953, A025953.P11023742091155807756.a] {expansion := "canonical", numerator := [1], denominator := [1, -25, 213, -719, 770], common := [1, -67, 1994, -34812, 396610, -3103238, 17084844, -66647848, 182795069, -343822175, 421229442, -302106420, 96049800], part := [1, -67, 1994, -34812, 396610, -3103238, 17084844, -66647848, 182795069, -343822175, 421229442, -302106420, 96049800], cofactor := [1, -42, 731, -6872, 38139, -128098, 254949, -275868, 124740], base := 12, partial_sum := 0, terms := [[[1], [1, -21, 141, -371, 330], [1, -46, 887, -9328, 58259, -220294, 490753, -588252, 291060], 0, 0, []], [[1], [1, -21, 149, -411, 378], [1, -46, 879, -9088, 55507, -204822, 445609, -522940, 254100], 0, 0, []], [[1], [1, -25, 205, -615, 594], [1, -42, 739, -7112, 40891, -143570, 300093, -341180, 161700], 0, 0, []]]}

end A025995

/-!
# A025996: Expansion of 1/((1-2*x)*(1-5*x)*(1-7*x)*(1-12*x)).

The programs for A025996, the canonical program `A025996.P16466059029129954503` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025996 has offset 0).

The definition of A025996 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-26x+227x^2-778x^3+840x^4))` (program `A025996.P16466059029129954503`, by `A025996.P16466059029129954503.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025996.P16466059029129954503

`ogf(1/(1-26x+227x^2-778x^3+840x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025996

/-- `ogf(1/(1-26x+227x^2-778x^3+840x^4))` -/
def P16466059029129954503.Spec : Prop :=
  ∀ n, P16466059029129954503.a n = A025996 n

theorem P16466059029129954503.correct : P16466059029129954503.Spec := by
  intro n
  simp only [A025996]

end A025996

/-! ## A025996.P5431571487100450228

`A016315(n)+5*a(n-1)` with `a(0)=1`
-/

namespace A025996.P5431571487100450228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016315 n + 5 * a (n - 1)

end

end A025996.P5431571487100450228

namespace A025996

/-- `A016315(n)+5*a(n-1)` -/
def P5431571487100450228.Spec : Prop :=
  ∀ n, P5431571487100450228.a n = A025996 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5431571487100450228.correct : P5431571487100450228.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025996] [A025996.P5431571487100450228.a, A025996.P16466059029129954503.a] [A016315, A016315.P5175093448313470322.a]

end A025996

/-! ## A025996.P3094672820731465392

`a(n-1)+A020341(n)+a(n-1)` with `a(0)=1`
-/

namespace A025996.P3094672820731465392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A020341 n + a (n - 1))

end

end A025996.P3094672820731465392

namespace A025996

/-- `a(n-1)+A020341(n)+a(n-1)` -/
def P3094672820731465392.Spec : Prop :=
  ∀ n, P3094672820731465392.a n = A025996 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3094672820731465392.correct : P3094672820731465392.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025996] [A025996.P3094672820731465392.a, A025996.P16466059029129954503.a] [A020341, A020341.P4013413415319430787.a]

end A025996

/-! ## A025996.P778790665058043290

`A016302(n)+A016315(n)-A016296(n)`
-/

namespace A025996.P778790665058043290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016302 n + (A016315 n - A016296 n)

end

end A025996.P778790665058043290

namespace A025996

/-- `A016302(n)+A016315(n)-A016296(n)` -/
def P778790665058043290.Spec : Prop :=
  ∀ n, P778790665058043290.a n = A025996 n

/-- Found by the tactic `common_recurrence`. -/
theorem P778790665058043290.correct : P778790665058043290.Spec := by
  sequence_tactic Tactics.common_recurrence [A025996] [A025996.P778790665058043290.a, A025996.P16466059029129954503.a] [A016296, A016296.P14472339762622013823.a, A016302, A016302.P9536460820128176053.a, A016315, A016315.P5175093448313470322.a] {expansion := "canonical", numerator := [1], denominator := [1, -26, 227, -778, 840], common := [1, -26, 227, -778, 840], part := [1, -26, 227, -778, 840], cofactor := [1], base := 4, partial_sum := 0, terms := [[[1], [1, -14, 59, -70], [1, -12], 0, 0, []], [[1], [1, -19, 94, -120], [1, -7], 0, 0, []], [[1], [1, -21, 122, -168], [1, -5], 0, 0, []]]}

end A025996

/-! ## A025996.P18405239964178925053

`A025947(n)+A025947(n)-A025936(n)`
-/

namespace A025996.P18405239964178925053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025947 n + (A025947 n - A025936 n)

end

end A025996.P18405239964178925053

namespace A025996

/-- `A025947(n)+A025947(n)-A025936(n)` -/
def P18405239964178925053.Spec : Prop :=
  ∀ n, P18405239964178925053.a n = A025996 n

/-- Found by the tactic `common_recurrence`. -/
theorem P18405239964178925053.correct : P18405239964178925053.Spec := by
  sequence_tactic Tactics.common_recurrence [A025996] [A025996.P18405239964178925053.a, A025996.P16466059029129954503.a] [A025936, A025936.P16454778568757350075.a, A025947, A025947.P15478292792959248557.a] {expansion := "canonical", numerator := [1], denominator := [1, -26, 227, -778, 840], common := [1, -48, 950, -10100, 63045, -236572, 521316, -617760, 302400], part := [1, -48, 950, -10100, 63045, -236572, 521316, -617760, 302400], cofactor := [1, -22, 151, -402, 360], base := 8, partial_sum := 0, terms := [[[1], [1, -22, 151, -402, 360], [1, -26, 227, -778, 840], 0, 0, []], [[1], [1, -24, 185, -534, 504], [1, -24, 189, -590, 600], 0, 0, []]]}

end A025996

/-! ## A025996.P1140392134599559274

`2*A025947(n)-A025936(n)`
-/

namespace A025996.P1140392134599559274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025947 n - A025936 n

end

end A025996.P1140392134599559274

namespace A025996

/-- `2*A025947(n)-A025936(n)` -/
def P1140392134599559274.Spec : Prop :=
  ∀ n, P1140392134599559274.a n = A025996 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1140392134599559274.correct : P1140392134599559274.Spec := by
  sequence_tactic Tactics.common_recurrence [A025996] [A025996.P1140392134599559274.a, A025996.P16466059029129954503.a] [A025936, A025936.P16454778568757350075.a, A025947, A025947.P15478292792959248557.a] {expansion := "canonical", numerator := [1], denominator := [1, -26, 227, -778, 840], common := [1, -48, 950, -10100, 63045, -236572, 521316, -617760, 302400], part := [1, -48, 950, -10100, 63045, -236572, 521316, -617760, 302400], cofactor := [1, -22, 151, -402, 360], base := 8, partial_sum := 0, terms := [[[1], [1, -22, 151, -402, 360], [1, -26, 227, -778, 840], 0, 0, []], [[1], [1, -24, 185, -534, 504], [1, -24, 189, -590, 600], 0, 0, []]]}

end A025996

/-! ## A025996.P8760739009375144416

`(A016315(n+1)-A016302(n+1))/2`
-/

namespace A025996.P8760739009375144416
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016315 (n + 1) - A016302 (n + 1) : ℚ) / 2

end

end A025996.P8760739009375144416

namespace A025996

/-- `(A016315(n+1)-A016302(n+1))/2` -/
def P8760739009375144416.Spec : Prop :=
  ∀ n, P8760739009375144416.a n = (A025996 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P8760739009375144416.correct : P8760739009375144416.Spec := by
  sequence_tactic Tactics.common_recurrence [A025996] [A025996.P8760739009375144416.a, A025996.P16466059029129954503.a] [A016302, A016302.P9536460820128176053.a, A016315, A016315.P5175093448313470322.a] {expansion := "canonical", numerator := [1], denominator := [1, -26, 227, -778, 840], common := [1, -26, 227, -778, 840], part := [1, -26, 227, -778, 840], cofactor := [1], base := 4, partial_sum := 0, terms := [[[1], [1, -19, 94, -120], [1, -7], 1, 0, []], [[1], [1, -21, 122, -168], [1, -5], 1, 0, []]]}

end A025996

/-!
# A025997: Expansion of 1/((1-2*x)*(1-5*x)*(1-8*x)*(1-9*x)).

The programs for A025997, the canonical program `A025997.P9988080924420042388` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025997 has offset 0).

The definition of A025997 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-24x+201x^2-674x^3+720x^4))` (program `A025997.P9988080924420042388`, by `A025997.P9988080924420042388.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025997.P14700812991296914922

`(5^(n+1)-2^(n+1))/3+17*a(n-1)-72*a(n-2)` with `a(0)=1, a(1)=24`
-/

namespace A025997.P14700812991296914922
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 24] fun n a =>
  ((5 ^ (n + 1) : ℤ) - (2 ^ (n + 1) : ℤ) : ℚ) / 3 + 17 * a (n - 1) - 72 * a (n - 2)

end

end A025997.P14700812991296914922

namespace A025997

/-- `(5^(n+1)-2^(n+1))/3+17*a(n-1)-72*a(n-2)` -/
def P14700812991296914922.Spec : Prop :=
  ∀ n, P14700812991296914922.a n = (A025997 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P14700812991296914922.correct : P14700812991296914922.Spec := by
  sequence_tactic Tactics.generating_function [A025997] [A025997.P14700812991296914922.a, A025997.P9988080924420042388.a] [] {numerator := [1], denominator := [1, -24, 201, -674, 720], expansion := "canonical", seeds := 2, shifts := [1, 2], features := ["zpow"]}

end A025997

/-! ## A025997.P9988080924420042388

`ogf(1/(1-24x+201x^2-674x^3+720x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025997

/-- `ogf(1/(1-24x+201x^2-674x^3+720x^4))` -/
def P9988080924420042388.Spec : Prop :=
  ∀ n, P9988080924420042388.a n = A025997 n

theorem P9988080924420042388.correct : P9988080924420042388.Spec := by
  intro n
  simp only [A025997]

end A025997

/-! ## A025997.P5841455575809525002

`a(n-1)+A020343(n)+a(n-1)` with `a(0)=1`
-/

namespace A025997.P5841455575809525002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A020343 n + a (n - 1))

end

end A025997.P5841455575809525002

namespace A025997

/-- `a(n-1)+A020343(n)+a(n-1)` -/
def P5841455575809525002.Spec : Prop :=
  ∀ n, P5841455575809525002.a n = A025997 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5841455575809525002.correct : P5841455575809525002.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025997] [A025997.P5841455575809525002.a, A025997.P9988080924420042388.a] [A020343, A020343.P3468612448788039694.a]

end A025997

/-! ## A025997.P8830675216888518549

`Δ[A021134(n)-A021129(n)]`
-/

namespace A025997.P8830675216888518549
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021134 n - A021129 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025997.P8830675216888518549

namespace A025997

/-- `Δ[A021134(n)-A021129(n)]` -/
def P8830675216888518549.Spec : Prop :=
  ∀ n, P8830675216888518549.a n = A025997 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8830675216888518549.correct : P8830675216888518549.Spec := by
  sequence_tactic Tactics.common_recurrence [A025997] [A025997.P8830675216888518549.f1, A025997.P8830675216888518549.a, A025997.P9988080924420042388.a] [A021129, A021129.P11801104752661509616.a, A021134, A021134.P8585705278944954605.a] {expansion := "canonical", numerator := [1], denominator := [1, -24, 201, -674, 720], common := [1, -40, 666, -5980, 31369, -97380, 172804, -159040, 57600], part := [1, -40, 666, -5980, 31369, -97380, 172804, -159040, 57600], cofactor := [1, -16, 81, -146, 80], base := 8, partial_sum := 0, terms := [[[1], [1, -16, 81, -146, 80], [1, -24, 201, -674, 720], 0, 0, []], [[1], [1, -16, 81, -146, 80], [1, -24, 201, -674, 720], 1, 0, []], [[1], [1, -17, 89, -163, 90], [1, -23, 186, -608, 640], 0, 0, []], [[1], [1, -17, 89, -163, 90], [1, -23, 186, -608, 640], 1, 0, []]]}

end A025997

/-! ## A025997.P13096900010581932323

`2*A021264(n)-A021129(n)`
-/

namespace A025997.P13096900010581932323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021264 n - A021129 n

end

end A025997.P13096900010581932323

namespace A025997

/-- `2*A021264(n)-A021129(n)` -/
def P13096900010581932323.Spec : Prop :=
  ∀ n, P13096900010581932323.a n = A025997 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13096900010581932323.correct : P13096900010581932323.Spec := by
  sequence_tactic Tactics.common_recurrence [A025997] [A025997.P13096900010581932323.a, A025997.P9988080924420042388.a] [A021129, A021129.P11801104752661509616.a, A021264, A021264.P9366244983471317747.a] {expansion := "canonical", numerator := [1], denominator := [1, -24, 201, -674, 720], common := [1, -40, 666, -5980, 31369, -97380, 172804, -159040, 57600], part := [1, -40, 666, -5980, 31369, -97380, 172804, -159040, 57600], cofactor := [1, -16, 81, -146, 80], base := 8, partial_sum := 0, terms := [[[1], [1, -16, 81, -146, 80], [1, -24, 201, -674, 720], 0, 0, []], [[1], [1, -20, 125, -250, 144], [1, -20, 141, -410, 400], 0, 0, []]]}

end A025997

/-! ## A025997.P16818871790518458662

`2*A025993(n)-A025992(n)`
-/

namespace A025997.P16818871790518458662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025993 n - A025992 n

end

end A025997.P16818871790518458662

namespace A025997

/-- `2*A025993(n)-A025992(n)` -/
def P16818871790518458662.Spec : Prop :=
  ∀ n, P16818871790518458662.a n = A025997 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16818871790518458662.correct : P16818871790518458662.Spec := by
  sequence_tactic Tactics.common_recurrence [A025997] [A025997.P16818871790518458662.a, A025997.P9988080924420042388.a] [A025992, A025992.P5128376610333864294.a, A025993, A025993.P17603860264064529613.a] {expansion := "canonical", numerator := [1], denominator := [1, -24, 201, -674, 720], common := [1, -46, 900, -9742, 63487, -253476, 600988, -767680, 403200], part := [1, -46, 900, -9742, 63487, -253476, 600988, -767680, 403200], cofactor := [1, -22, 171, -542, 560], base := 8, partial_sum := 0, terms := [[[1], [1, -22, 171, -542, 560], [1, -24, 201, -674, 720], 0, 0, []], [[1], [1, -23, 185, -601, 630], [1, -23, 186, -608, 640], 0, 0, []]]}

end A025997

/-! ## A025997.P2405954861138477873

`Δ[A021134(n)]-A016297(n+1)`
-/

namespace A025997.P2405954861138477873
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021134 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A016297 (n + 1)

end

end A025997.P2405954861138477873

namespace A025997

/-- `Δ[A021134(n)]-A016297(n+1)` -/
def P2405954861138477873.Spec : Prop :=
  ∀ n, P2405954861138477873.a n = A025997 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2405954861138477873.correct : P2405954861138477873.Spec := by
  sequence_tactic Tactics.common_recurrence [A025997] [A025997.P2405954861138477873.f1, A025997.P2405954861138477873.a, A025997.P9988080924420042388.a] [A016297, A016297.P4364611020213193519.a, A021134, A021134.P8585705278944954605.a] {expansion := "canonical", numerator := [1], denominator := [1, -24, 201, -674, 720], common := [1, -41, 698, -6390, 34069, -107149, 192032, -178020, 64800], part := [1, -41, 698, -6390, 34069, -107149, 192032, -178020, 64800], cofactor := [1, -17, 89, -163, 90], base := 8, partial_sum := 0, terms := [[[1], [1, -15, 66, -80], [1, -26, 242, -964, 1557, -810], 1, 0, []], [[1], [1, -17, 89, -163, 90], [1, -24, 201, -674, 720], 0, 0, []], [[1], [1, -17, 89, -163, 90], [1, -24, 201, -674, 720], 1, 0, []]]}

end A025997

/-! ## A025997.P17883221636140718714

`A016298(n+1)-A016297(n+1)`
-/

namespace A025997.P17883221636140718714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016298 (n + 1) - A016297 (n + 1)

end

end A025997.P17883221636140718714

namespace A025997

/-- `A016298(n+1)-A016297(n+1)` -/
def P17883221636140718714.Spec : Prop :=
  ∀ n, P17883221636140718714.a n = A025997 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17883221636140718714.correct : P17883221636140718714.Spec := by
  sequence_tactic Tactics.common_recurrence [A025997] [A025997.P17883221636140718714.a, A025997.P9988080924420042388.a] [A016297, A016297.P4364611020213193519.a, A016298, A016298.P4630635340952147726.a] {expansion := "canonical", numerator := [1], denominator := [1, -24, 201, -674, 720], common := [1, -24, 201, -674, 720], part := [1, -24, 201, -674, 720], cofactor := [1], base := 4, partial_sum := 0, terms := [[[1], [1, -15, 66, -80], [1, -9], 1, 0, []], [[1], [1, -16, 73, -90], [1, -8], 1, 0, []]]}

end A025997

/-! ## A025997.P18397868878649485240

`Δ[A021134(n)-A016297(n)]-A016297(n)`
-/

namespace A025997.P18397868878649485240
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021134 n - A016297 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A016297 n

end

end A025997.P18397868878649485240

namespace A025997

/-- `Δ[A021134(n)-A016297(n)]-A016297(n)` -/
def P18397868878649485240.Spec : Prop :=
  ∀ n, P18397868878649485240.a n = A025997 n

/-- Found by the tactic `common_recurrence`. -/
theorem P18397868878649485240.correct : P18397868878649485240.Spec := by
  sequence_tactic Tactics.common_recurrence [A025997] [A025997.P18397868878649485240.f1, A025997.P18397868878649485240.a, A025997.P9988080924420042388.a] [A016297, A016297.P4364611020213193519.a, A021134, A021134.P8585705278944954605.a] {expansion := "canonical", numerator := [1], denominator := [1, -24, 201, -674, 720], common := [1, -41, 698, -6390, 34069, -107149, 192032, -178020, 64800], part := [1, -41, 698, -6390, 34069, -107149, 192032, -178020, 64800], cofactor := [1, -17, 89, -163, 90], base := 8, partial_sum := 0, terms := [[[1], [1, -15, 66, -80], [1, -26, 242, -964, 1557, -810], 0, 0, []], [[1], [1, -15, 66, -80], [1, -26, 242, -964, 1557, -810], 1, 0, []], [[1], [1, -17, 89, -163, 90], [1, -24, 201, -674, 720], 0, 0, []], [[1], [1, -17, 89, -163, 90], [1, -24, 201, -674, 720], 1, 0, []]]}

end A025997

/-! ## A025997.P2579126547096242519

`A025995(n)+A028007(n)-A028010(n)`
-/

namespace A025997.P2579126547096242519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025995 n + (A028007 n - A028010 n)

end

end A025997.P2579126547096242519

namespace A025997

/-- `A025995(n)+A028007(n)-A028010(n)` -/
def P2579126547096242519.Spec : Prop :=
  ∀ n, P2579126547096242519.a n = A025997 n

end A025997

/-!
# A025998: Expansion of 1/((1-2*x)*(1-5*x)*(1-8*x)*(1-10*x)).

The programs for A025998, the canonical program `A025998.P7992914598017662114` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025998 has offset 0).

The definition of A025998 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-25x+216x^2-740x^3+800x^4))` (program `A025998.P7992914598017662114`, by `A025998.P7992914598017662114.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025998.P7992914598017662114

`ogf(1/(1-25x+216x^2-740x^3+800x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025998

/-- `ogf(1/(1-25x+216x^2-740x^3+800x^4))` -/
def P7992914598017662114.Spec : Prop :=
  ∀ n, P7992914598017662114.a n = A025998 n

theorem P7992914598017662114.correct : P7992914598017662114.Spec := by
  intro n
  simp only [A025998]

end A025998

/-! ## A025998.P8737998090361348427

`(5^(n+1)-2^(n+1))/3+18*a(n-1)-80*a(n-2)` with `a(0)=1, a(1)=25`
-/

namespace A025998.P8737998090361348427
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 25] fun n a =>
  ((5 ^ (n + 1) : ℤ) - (2 ^ (n + 1) : ℤ) : ℚ) / 3 + 18 * a (n - 1) - 80 * a (n - 2)

end

end A025998.P8737998090361348427

namespace A025998

/-- `(5^(n+1)-2^(n+1))/3+18*a(n-1)-80*a(n-2)` -/
def P8737998090361348427.Spec : Prop :=
  ∀ n, P8737998090361348427.a n = (A025998 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P8737998090361348427.correct : P8737998090361348427.Spec := by
  sequence_tactic Tactics.generating_function [A025998] [A025998.P8737998090361348427.a, A025998.P7992914598017662114.a] [] {numerator := [1], denominator := [1, -25, 216, -740, 800], expansion := "canonical", seeds := 2, shifts := [1, 2], features := ["zpow"]}

end A025998

/-! ## A025998.P5953995749831219150

`A020346(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A025998.P5953995749831219150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A020346 n + 2 * a (n - 1)

end

end A025998.P5953995749831219150

namespace A025998

/-- `A020346(n)+2*a(n-1)` -/
def P5953995749831219150.Spec : Prop :=
  ∀ n, P5953995749831219150.a n = A025998 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5953995749831219150.correct : P5953995749831219150.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025998] [A025998.P5953995749831219150.a, A025998.P7992914598017662114.a] [A020346, A020346.P16177700198743179575.a]

end A025998

/-! ## A025998.P10481882927097059050

`2*A016317(n)-A016297(n)`
-/

namespace A025998.P10481882927097059050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016317 n - A016297 n

end

end A025998.P10481882927097059050

namespace A025998

/-- `2*A016317(n)-A016297(n)` -/
def P10481882927097059050.Spec : Prop :=
  ∀ n, P10481882927097059050.a n = A025998 n

/-- Found by the tactic `common_recurrence`. -/
theorem P10481882927097059050.correct : P10481882927097059050.Spec := by
  sequence_tactic Tactics.common_recurrence [A025998] [A025998.P10481882927097059050.a, A025998.P7992914598017662114.a] [A016297, A016297.P4364611020213193519.a, A016317, A016317.P7368477840031860448.a] {expansion := "canonical", numerator := [1], denominator := [1, -25, 216, -740, 800], common := [1, -25, 216, -740, 800], part := [1, -25, 216, -740, 800], cofactor := [1], base := 4, partial_sum := 0, terms := [[[1], [1, -15, 66, -80], [1, -10], 0, 0, []], [[1], [1, -20, 116, -160], [1, -5], 0, 0, []]]}

end A025998

/-! ## A025998.P8532849660350304059

`2*A025989(n)-A025987(n)`
-/

namespace A025998.P8532849660350304059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025989 n - A025987 n

end

end A025998.P8532849660350304059

namespace A025998

/-- `2*A025989(n)-A025987(n)` -/
def P8532849660350304059.Spec : Prop :=
  ∀ n, P8532849660350304059.a n = A025998 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8532849660350304059.correct : P8532849660350304059.Spec := by
  sequence_tactic Tactics.common_recurrence [A025998] [A025998.P8532849660350304059.a, A025998.P7992914598017662114.a] [A025987, A025987.P5637967950194534393.a, A025989, A025989.P5437743443152993448.a] {expansion := "canonical", numerator := [1], denominator := [1, -25, 216, -740, 800], common := [1, -46, 897, -9652, 62416, -247056, 580720, -736000, 384000], part := [1, -46, 897, -9652, 62416, -247056, 580720, -736000, 384000], cofactor := [1, -21, 156, -476, 480], base := 8, partial_sum := 0, terms := [[[1], [1, -21, 156, -476, 480], [1, -25, 216, -740, 800], 0, 0, []], [[1], [1, -23, 182, -580, 600], [1, -23, 186, -608, 640], 0, 0, []]]}

end A025998

/-! ## A025998.P912401862591729508

`A025934(n)+A025949(n)-A025932(n)`
-/

namespace A025998.P912401862591729508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025934 n + (A025949 n - A025932 n)

end

end A025998.P912401862591729508

namespace A025998

/-- `A025934(n)+A025949(n)-A025932(n)` -/
def P912401862591729508.Spec : Prop :=
  ∀ n, P912401862591729508.a n = A025998 n

/-- Found by the tactic `common_recurrence`. -/
theorem P912401862591729508.correct : P912401862591729508.Spec := by
  sequence_tactic Tactics.common_recurrence [A025998] [A025998.P912401862591729508.a, A025998.P7992914598017662114.a] [A025932, A025932.P6774253899231698380.a, A025934, A025934.P7806361068706034674.a, A025949, A025949.P18230896524775221650.a] {expansion := "canonical", numerator := [1], denominator := [1, -25, 216, -740, 800], common := [1, -43, 777, -7681, 45286, -162588, 346360, -400000, 192000], part := [1, -43, 777, -7681, 45286, -162588, 346360, -400000, 192000], cofactor := [1, -18, 111, -278, 240], base := 8, partial_sum := 0, terms := [[[1], [1, -18, 111, -278, 240], [1, -25, 216, -740, 800], 0, 0, []], [[1], [1, -20, 131, -340, 300], [1, -23, 186, -608, 640], 0, 0, []], [[1], [1, -23, 176, -508, 480], [1, -20, 141, -410, 400], 0, 0, []]]}

end A025998

/-! ## A025998.P9421804184030720625

`A025992(n)+A028006(n)-A025994(n)`
-/

namespace A025998.P9421804184030720625
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025992 n + (A028006 n - A025994 n)

end

end A025998.P9421804184030720625

namespace A025998

/-- `A025992(n)+A028006(n)-A025994(n)` -/
def P9421804184030720625.Spec : Prop :=
  ∀ n, P9421804184030720625.a n = A025998 n

end A025998

/-!
# A025999: Expansion of g.f. 1/((1-2*x)*(1-5*x)*(1-8*x)*(1-11*x)).

The programs for A025999, the canonical program `A025999.P10189985505514758916` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025999 has offset 0).

The definition of A025999 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-26x+231x^2-806x^3+880x^4))` (program `A025999.P10189985505514758916`, by `A025999.P10189985505514758916.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025999.P10189985505514758916

`ogf(1/(1-26x+231x^2-806x^3+880x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025999

/-- `ogf(1/(1-26x+231x^2-806x^3+880x^4))` -/
def P10189985505514758916.Spec : Prop :=
  ∀ n, P10189985505514758916.a n = A025999 n

theorem P10189985505514758916.correct : P10189985505514758916.Spec := by
  intro n
  simp only [A025999]

end A025999

/-! ## A025999.P6701326036239924971

`(5^(n+1)-2^(n+1))/3+19*a(n-1)-88*a(n-2)` with `a(0)=1, a(1)=26`
-/

namespace A025999.P6701326036239924971
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 26] fun n a =>
  ((5 ^ (n + 1) : ℤ) - (2 ^ (n + 1) : ℤ) : ℚ) / 3 + 19 * a (n - 1) - 88 * a (n - 2)

end

end A025999.P6701326036239924971

namespace A025999

/-- `(5^(n+1)-2^(n+1))/3+19*a(n-1)-88*a(n-2)` -/
def P6701326036239924971.Spec : Prop :=
  ∀ n, P6701326036239924971.a n = (A025999 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P6701326036239924971.correct : P6701326036239924971.Spec := by
  sequence_tactic Tactics.generating_function [A025999] [A025999.P6701326036239924971.a, A025999.P10189985505514758916.a] [] {numerator := [1], denominator := [1, -26, 231, -806, 880], expansion := "canonical", seeds := 2, shifts := [1, 2], features := ["zpow"]}

end A025999

/-! ## A025999.P10573566878539003176

`a(n-1)+A020447(n)+a(n-1)` with `a(0)=1`
-/

namespace A025999.P10573566878539003176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A020447 n + a (n - 1))

end

end A025999.P10573566878539003176

namespace A025999

/-- `a(n-1)+A020447(n)+a(n-1)` -/
def P10573566878539003176.Spec : Prop :=
  ∀ n, P10573566878539003176.a n = A025999 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10573566878539003176.correct : P10573566878539003176.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025999] [A025999.P10573566878539003176.a, A025999.P10189985505514758916.a] [A020447, A020447.P4162345062211220173.a]

end A025999

/-! ## A025999.P8674760710098138559

`A225468(A167614(2+n))`
-/

namespace A025999.P8674760710098138559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225468 (A167614 (2 + n)).toNat

end

end A025999.P8674760710098138559

namespace A025999

/-- `A225468(A167614(2+n))` -/
def P8674760710098138559.Spec : Prop :=
  ∀ n, P8674760710098138559.a n = A025999 n

end A025999

