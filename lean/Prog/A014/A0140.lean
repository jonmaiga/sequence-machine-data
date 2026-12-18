import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C004
import Seq.B000.C005
import Seq.B000.C006
import Seq.B000.C007
import Seq.B000.C009
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C012
import Seq.B000.C016
import Seq.B000.C017
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C022
import Seq.B000.C024
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C043
import Seq.B000.C045
import Seq.B000.C050
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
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
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C003
import Seq.B003.C004
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C000
import Seq.B006.C001
import Seq.B007.C001
import Seq.B008.C000
import Seq.B009.C000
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
import Seq.Opaque.C016
import Seq.Opaque.C017
import Seq.Opaque.C018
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
# A014001: Pisot sequence E(7,15), a(n)=[ a(n-1)^2/a(n-2)+1/2 ].

The programs for A014001, the canonical program `A014001.P642232641326234831` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014001 has offset 0).

The definition of A014001 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A014001.P642232641326234831

`floor(a(n-1)²/a(n-2)+1/2)` with `a(0)=7, a(1)=15`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A014001

/-- `floor(a(n-1)²/a(n-2)+1/2)` -/
def P642232641326234831.Spec : Prop :=
  ∀ n, P642232641326234831.a n = A014001 n

theorem P642232641326234831.correct : P642232641326234831.Spec := by
  intro n
  simp only [A014001]

end A014001

/-! ## A014001.P9692340187134236406

`round(a(n-1)²/a(n-2))` with `a(0)=7, a(1)=15`
-/

namespace A014001.P9692340187134236406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [7, 15] fun n a =>
  SequenceMachineLib.roundAway ((a (n - 1) ^ 2 : ℚ) / (a (n - 2) : ℚ))

end

end A014001.P9692340187134236406

namespace A014001

/-- `round(a(n-1)²/a(n-2))` -/
def P9692340187134236406.Spec : Prop :=
  ∀ n, P9692340187134236406.a n = A014001 n

end A014001

/-!
# A014002: Pisot sequence E(8,14), a(n)=[ a(n-1)^2/a(n-2)+1/2 ].

The programs for A014002, the canonical program `A014002.P6171828677105164662` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014002 has offset 0).

The definition of A014002 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A014002.P6171828677105164662

`floor(a(n-1)²/a(n-2)+1/2)` with `a(0)=8, a(1)=14`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A014002

/-- `floor(a(n-1)²/a(n-2)+1/2)` -/
def P6171828677105164662.Spec : Prop :=
  ∀ n, P6171828677105164662.a n = A014002 n

theorem P6171828677105164662.correct : P6171828677105164662.Spec := by
  intro n
  simp only [A014002]

end A014002

/-! ## A014002.P6297985126886506335

`round(a(n-1)/a(n-2)*a(n-1))` with `a(0)=8, a(1)=14`
-/

namespace A014002.P6297985126886506335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [8, 14] fun n a =>
  SequenceMachineLib.roundAway ((a (n - 1) : ℚ) / (a (n - 2) : ℚ) * (a (n - 1) : ℚ))

end

end A014002.P6297985126886506335

namespace A014002

/-- `round(a(n-1)/a(n-2)*a(n-1))` -/
def P6297985126886506335.Spec : Prop :=
  ∀ n, P6297985126886506335.a n = A014002 n

end A014002

/-! ## A014002.P4259805959447546869

`round(a(n-1)²/a(n-2))` with `a(0)=8, a(1)=14`
-/

namespace A014002.P4259805959447546869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [8, 14] fun n a =>
  SequenceMachineLib.roundAway ((a (n - 1) ^ 2 : ℚ) / (a (n - 2) : ℚ))

end

end A014002.P4259805959447546869

namespace A014002

/-- `round(a(n-1)²/a(n-2))` -/
def P4259805959447546869.Spec : Prop :=
  ∀ n, P4259805959447546869.a n = A014002 n

end A014002

/-! ## A014002.P18423605615373655316

`A090995(A077741(n+1))-A287381(n)`
-/

namespace A014002.P18423605615373655316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090995 (A077741 (n + 1)).toNat - A287381 n

end

end A014002.P18423605615373655316

namespace A014002

/-- `A090995(A077741(n+1))-A287381(n)` -/
def P18423605615373655316.Spec : Prop :=
  ∀ n, P18423605615373655316.a n = A014002 n

end A014002

/-! ## A014002.P3596157844570227821

`A090995(A032559(n+1))-A287381(n)`
-/

namespace A014002.P3596157844570227821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090995 (A032559 (n + 1)).toNat - A287381 n

end

end A014002.P3596157844570227821

namespace A014002

/-- `A090995(A032559(n+1))-A287381(n)` -/
def P3596157844570227821.Spec : Prop :=
  ∀ n, P3596157844570227821.a n = A014002 n

end A014002

/-!
# A014003: Pisot sequence E(9,15), a(n) = floor( a(n-1)^2/a(n-2) + 1/2 ).

The programs for A014003, the canonical program `A014003.P14812474714788576136` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014003 has offset 0).

The definition of A014003 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(a(n-1)²/a(n-2)+1/2)` (program `A014003.P14812474714788576136`, by `A014003.P14812474714788576136.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014003.P14812474714788576136

`floor(a(n-1)²/a(n-2)+1/2)` with `a(0)=9, a(1)=15`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A014003

/-- `floor(a(n-1)²/a(n-2)+1/2)` -/
def P14812474714788576136.Spec : Prop :=
  ∀ n, P14812474714788576136.a n = A014003 n

theorem P14812474714788576136.correct : P14812474714788576136.Spec := by
  intro n
  simp only [A014003]

end A014003

/-! ## A014003.P5374604658231010011

`round(a(n-1)²/a(n-2))` with `a(0)=9, a(1)=15`
-/

namespace A014003.P5374604658231010011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [9, 15] fun n a =>
  SequenceMachineLib.roundAway ((a (n - 1) ^ 2 : ℚ) / (a (n - 2) : ℚ))

end

end A014003.P5374604658231010011

namespace A014003

/-- `round(a(n-1)²/a(n-2))` -/
def P5374604658231010011.Spec : Prop :=
  ∀ n, P5374604658231010011.a n = A014003 n

end A014003

/-! ## A014003.P246364903288112318

`ceil(sqrt(3*A299798(n+3)))`
-/

namespace A014003.P246364903288112318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (3 * A299798 (n + 3) : ℝ)⌉

end

end A014003.P246364903288112318

namespace A014003

/-- `ceil(sqrt(3*A299798(n+3)))` -/
def P246364903288112318.Spec : Prop :=
  ∀ n, P246364903288112318.a n = A014003 n

end A014003

/-! ## A014003.P10090441178176776181

`A104338(A053999(2*n+3))+A034084(n+4)`
-/

namespace A014003.P10090441178176776181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104338 (A053999 (2 * n + 3)).toNat + A034084 (n + 4)

end

end A014003.P10090441178176776181

namespace A014003

/-- `A104338(A053999(2*n+3))+A034084(n+4)` -/
def P10090441178176776181.Spec : Prop :=
  ∀ n, P10090441178176776181.a n = A014003 n

end A014003

/-!
# A014004: Pisot sequence E(9,17), a(n) = floor( a(n-1)^2/a(n-2) + 1/2 ).

The programs for A014004, the canonical program `A014004.P5895830945212216660` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014004 has offset 0).

The definition of A014004 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(a(n-1)²/a(n-2)+1/2)` (program `A014004.P5895830945212216660`, by `A014004.P5895830945212216660.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014004.P5895830945212216660

`floor(a(n-1)²/a(n-2)+1/2)` with `a(0)=9, a(1)=17`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A014004

/-- `floor(a(n-1)²/a(n-2)+1/2)` -/
def P5895830945212216660.Spec : Prop :=
  ∀ n, P5895830945212216660.a n = A014004 n

theorem P5895830945212216660.correct : P5895830945212216660.Spec := by
  intro n
  simp only [A014004]

end A014004

/-! ## A014004.P10765708842844797928

`round(a(n-1)²/a(n-2))` with `a(0)=9, a(1)=17`
-/

namespace A014004.P10765708842844797928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [9, 17] fun n a =>
  SequenceMachineLib.roundAway ((a (n - 1) ^ 2 : ℚ) / (a (n - 2) : ℚ))

end

end A014004.P10765708842844797928

namespace A014004

/-- `round(a(n-1)²/a(n-2))` -/
def P10765708842844797928.Spec : Prop :=
  ∀ n, P10765708842844797928.a n = A014004 n

end A014004

/-!
# A014005: Pisot sequence E(9,19), a(n)=[ a(n-1)^2/a(n-2)+1/2 ].

The programs for A014005, the canonical program `A014005.P4405679261828666766` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014005 has offset 0).

The definition of A014005 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A014005.P4405679261828666766

`floor(a(n-1)²/a(n-2)+1/2)` with `a(0)=9, a(1)=19`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A014005

/-- `floor(a(n-1)²/a(n-2)+1/2)` -/
def P4405679261828666766.Spec : Prop :=
  ∀ n, P4405679261828666766.a n = A014005 n

theorem P4405679261828666766.correct : P4405679261828666766.Spec := by
  intro n
  simp only [A014005]

end A014005

/-! ## A014005.P6892268976051826203

`round(a(n-1)/a(n-2)*a(n-1))` with `a(0)=9, a(1)=19`
-/

namespace A014005.P6892268976051826203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [9, 19] fun n a =>
  SequenceMachineLib.roundAway ((a (n - 1) : ℚ) / (a (n - 2) : ℚ) * (a (n - 1) : ℚ))

end

end A014005.P6892268976051826203

namespace A014005

/-- `round(a(n-1)/a(n-2)*a(n-1))` -/
def P6892268976051826203.Spec : Prop :=
  ∀ n, P6892268976051826203.a n = A014005 n

end A014005

/-! ## A014005.P12165156738651056347

`round(a(n-1)²/a(n-2))` with `a(0)=9, a(1)=19`
-/

namespace A014005.P12165156738651056347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [9, 19] fun n a =>
  SequenceMachineLib.roundAway ((a (n - 1) ^ 2 : ℚ) / (a (n - 2) : ℚ))

end

end A014005.P12165156738651056347

namespace A014005

/-- `round(a(n-1)²/a(n-2))` -/
def P12165156738651056347.Spec : Prop :=
  ∀ n, P12165156738651056347.a n = A014005 n

end A014005

/-!
# A014006: Pisot sequence E(10,18), a(n)=[ a(n-1)^2/a(n-2)+1/2 ].

The programs for A014006, the canonical program `A014006.P4499140552250564368` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014006 has offset 0).

The definition of A014006 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A014006.P4499140552250564368

`floor(a(n-1)²/a(n-2)+1/2)` with `a(0)=10, a(1)=18`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A014006

/-- `floor(a(n-1)²/a(n-2)+1/2)` -/
def P4499140552250564368.Spec : Prop :=
  ∀ n, P4499140552250564368.a n = A014006 n

theorem P4499140552250564368.correct : P4499140552250564368.Spec := by
  intro n
  simp only [A014006]

end A014006

/-! ## A014006.P2163166665264058146

`round(a(n-1)²/a(n-2))` with `a(0)=10, a(1)=18`
-/

namespace A014006.P2163166665264058146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [10, 18] fun n a =>
  SequenceMachineLib.roundAway ((a (n - 1) ^ 2 : ℚ) / (a (n - 2) : ℚ))

end

end A014006.P2163166665264058146

namespace A014006

/-- `round(a(n-1)²/a(n-2))` -/
def P2163166665264058146.Spec : Prop :=
  ∀ n, P2163166665264058146.a n = A014006 n

end A014006

/-! ## A014006.P15330470298446318945

`A255122(Δ[A255071(n+5)]+1)`
-/

namespace A014006.P15330470298446318945
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255071 (n + 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255122 (f1 (n + 1) - f1 n + 1).toNat

end

end A014006.P15330470298446318945

namespace A014006

/-- `A255122(Δ[A255071(n+5)]+1)` -/
def P15330470298446318945.Spec : Prop :=
  ∀ n, P15330470298446318945.a n = A014006 n

end A014006

/-!
# A014007: Pisot sequence E(10,21), a(n) = floor( a(n-1)^2/a(n-2)+1/2 ).

The programs for A014007, the canonical program `A014007.P1668306809995914698` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014007 has offset 0).

The definition of A014007 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(a(n-1)²/a(n-2)+1/2)` (program `A014007.P1668306809995914698`, by `A014007.P1668306809995914698.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014007.P1668306809995914698

`floor(a(n-1)²/a(n-2)+1/2)` with `a(0)=10, a(1)=21`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A014007

/-- `floor(a(n-1)²/a(n-2)+1/2)` -/
def P1668306809995914698.Spec : Prop :=
  ∀ n, P1668306809995914698.a n = A014007 n

theorem P1668306809995914698.correct : P1668306809995914698.Spec := by
  intro n
  simp only [A014007]

end A014007

/-! ## A014007.P5577926208288205279

`round(a(n-1)/a(n-2)*a(n-1))` with `a(0)=10, a(1)=21`
-/

namespace A014007.P5577926208288205279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [10, 21] fun n a =>
  SequenceMachineLib.roundAway ((a (n - 1) : ℚ) / (a (n - 2) : ℚ) * (a (n - 1) : ℚ))

end

end A014007.P5577926208288205279

namespace A014007

/-- `round(a(n-1)/a(n-2)*a(n-1))` -/
def P5577926208288205279.Spec : Prop :=
  ∀ n, P5577926208288205279.a n = A014007 n

end A014007

/-! ## A014007.P13370764964831392432

`round(a(n-1)²/a(n-2))` with `a(0)=10, a(1)=21`
-/

namespace A014007.P13370764964831392432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [10, 21] fun n a =>
  SequenceMachineLib.roundAway ((a (n - 1) ^ 2 : ℚ) / (a (n - 2) : ℚ))

end

end A014007.P13370764964831392432

namespace A014007

/-- `round(a(n-1)²/a(n-2))` -/
def P13370764964831392432.Spec : Prop :=
  ∀ n, P13370764964831392432.a n = A014007 n

end A014007

/-! ## A014007.P13819368305637945142

`A060384(10*a(n-1))` with `a(0)=10`
-/

namespace A014007.P13819368305637945142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [10] fun n a =>
  A060384 (10 * a (n - 1)).toNat

end

end A014007.P13819368305637945142

namespace A014007

/-- `A060384(10*a(n-1))` -/
def P13819368305637945142.Spec : Prop :=
  ∀ n, P13819368305637945142.a n = A014007 n

end A014007

/-!
# A014008: Pisot sequence E(10,22), a(n) = floor( a(n-1)^2/a(n-2)+1/2 ).

The programs for A014008, the canonical program `A014008.P5221021376703895886` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014008 has offset 0).

The definition of A014008 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(a(n-1)²/a(n-2)+1/2)` (program `A014008.P5221021376703895886`, by `A014008.P5221021376703895886.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014008.P5221021376703895886

`floor(a(n-1)²/a(n-2)+1/2)` with `a(0)=10, a(1)=22`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A014008

/-- `floor(a(n-1)²/a(n-2)+1/2)` -/
def P5221021376703895886.Spec : Prop :=
  ∀ n, P5221021376703895886.a n = A014008 n

theorem P5221021376703895886.correct : P5221021376703895886.Spec := by
  intro n
  simp only [A014008]

end A014008

/-! ## A014008.P1629051464282058614

`round(a(n-1)²/a(n-2))` with `a(0)=10, a(1)=22`
-/

namespace A014008.P1629051464282058614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [10, 22] fun n a =>
  SequenceMachineLib.roundAway ((a (n - 1) ^ 2 : ℚ) / (a (n - 2) : ℚ))

end

end A014008.P1629051464282058614

namespace A014008

/-- `round(a(n-1)²/a(n-2))` -/
def P1629051464282058614.Spec : Prop :=
  ∀ n, P1629051464282058614.a n = A014008 n

end A014008

/-! ## A014008.P6023931201143288303

`A020911(5*a(n-1)+1)` with `a(0)=10`
-/

namespace A014008.P6023931201143288303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [10] fun n a =>
  A020911 (5 * a (n - 1) + 1).toNat

end

end A014008.P6023931201143288303

namespace A014008

/-- `A020911(5*a(n-1)+1)` -/
def P6023931201143288303.Spec : Prop :=
  ∀ n, P6023931201143288303.a n = A014008 n

end A014008

/-! ## A014008.P17056090282717335736

`A020915(A020909(5*a(n-1)))` with `a(0)=10`
-/

namespace A014008.P17056090282717335736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [10] fun n a =>
  A020915 (A020909 (5 * a (n - 1)).toNat).toNat

end

end A014008.P17056090282717335736

namespace A014008

/-- `A020915(A020909(5*a(n-1)))` -/
def P17056090282717335736.Spec : Prop :=
  ∀ n, P17056090282717335736.a n = A014008 n

end A014008

/-!
# A014009: First differences of Shallit sequence S(3,7) (A020730).

The programs for A014009, the canonical program `A014009.P4228678718295041253` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014009 has offset 0).

The definition of A014009 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 127 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A014009.P4228678718295041253

`Δ[ceil(a(n-1)²/a(n-2))]` with `a(0)=0, a(1)=3, a(2)=7`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A014009

/-- `Δ[ceil(a(n-1)²/a(n-2))]` -/
def P4228678718295041253.Spec : Prop :=
  ∀ n, P4228678718295041253.a n = A014009 n

theorem P4228678718295041253.correct : P4228678718295041253.Spec := by
  intro n
  simp only [A014009]

end A014009

/-! ## A014009.P14373945978360328951

`A029922(4*a(n-1))` with `a(0)=3, a(1)=4`
-/

namespace A014009.P14373945978360328951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 4] fun n a =>
  A029922 (4 * a (n - 1)).toNat

end

end A014009.P14373945978360328951

namespace A014009

/-- `A029922(4*a(n-1))` -/
def P14373945978360328951.Spec : Prop :=
  ∀ n, P14373945978360328951.a n = A014009 n

end A014009

/-! ## A014009.P15520176788713796638

`A097508(6*a(n-1)+1)` with `a(0)=3, a(1)=4`
-/

namespace A014009.P15520176788713796638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 4] fun n a =>
  A097508 (6 * a (n - 1) + 1).toNat

end

end A014009.P15520176788713796638

namespace A014009

/-- `A097508(6*a(n-1)+1)` -/
def P15520176788713796638.Spec : Prop :=
  ∀ n, P15520176788713796638.a n = A014009 n

end A014009

/-!
# A014010: Linear recursion relative of Shallit sequence S(2,6).

The programs for A014010, the canonical program `A014010.P2138803115856816874` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014010 has offset 0).

The definition of A014010 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A014010.P1725047407764915239

`ogf((2-x^2-2x^4)/(1-3x-x^2+x^3-x^4+3x^5))`
-/

namespace A014010.P1725047407764915239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 0, -1, 0, -2] [1, -3, -1, 1, -1, 3] n

end

end A014010.P1725047407764915239

namespace A014010

/-- `ogf((2-x^2-2x^4)/(1-3x-x^2+x^3-x^4+3x^5))` -/
def P1725047407764915239.Spec : Prop :=
  ∀ n, P1725047407764915239.a n = A014010 n

/-- Found by the tactic `generating_function`. -/
theorem P1725047407764915239.correct : P1725047407764915239.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A014010, Nat.add_sub_cancel, A014010.P1725047407764915239.a, A014010.P2138803115856816874.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A014010

/-! ## A014010.P2138803115856816874

`3*a(n-1)+a(n-2)-a(n-3)+a(n-4)-3*a(n-5)` with `a(0)=2, a(1)=6, a(2)=19, a(3)=61, a(4)=196`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A014010

/-- `3*a(n-1)+a(n-2)-a(n-3)+a(n-4)-3*a(n-5)` -/
def P2138803115856816874.Spec : Prop :=
  ∀ n, P2138803115856816874.a n = A014010 n

theorem P2138803115856816874.correct : P2138803115856816874.Spec := by
  intro n
  simp only [A014010]

end A014010

/-! ## A014010.P3509469545031903838

`A185284(Δ[n²])+A018906(n)`
-/

namespace A014010.P3509469545031903838
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185284 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat + A018906 n

end

end A014010.P3509469545031903838

namespace A014010

/-- `A185284(Δ[n²])+A018906(n)` -/
def P3509469545031903838.Spec : Prop :=
  ∀ n, P3509469545031903838.a n = A014010 n

end A014010

/-! ## A014010.P3923036029416520052

`A018906(n)+A185284(2*n+1)²`
-/

namespace A014010.P3923036029416520052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018906 n + A185284 (2 * n + 1) ^ 2

end

end A014010.P3923036029416520052

namespace A014010

/-- `A018906(n)+A185284(2*n+1)²` -/
def P3923036029416520052.Spec : Prop :=
  ∀ n, P3923036029416520052.a n = A014010 n

end A014010

/-! ## A014010.P16491078065753477898

`A018906(n)-A014038(A013915(n))`
-/

namespace A014010.P16491078065753477898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018906 n - A014038 (A013915 n).toNat

end

end A014010.P16491078065753477898

namespace A014010

/-- `A018906(n)-A014038(A013915(n))` -/
def P16491078065753477898.Spec : Prop :=
  ∀ n, P16491078065753477898.a n = A014010 n

end A014010

/-!
# A014011: Defined by a chi-inequality greedy algorithm.

The programs for A014011, there is no canonical definition to state claims against.
-/

/-! ## A014011.P4449588085277294169

`∑[A226390(or(1, n))]`
-/

namespace A014011.P4449588085277294169
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226390 (Nat.lor 1 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014011.P4449588085277294169

/-! ## A014011.P12845621168473495262

`A226390(n)+a(n-1)` with `a(0)=1`
-/

namespace A014011.P12845621168473495262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A226390 n + a (n - 1)

end

end A014011.P12845621168473495262

/-! ## A014011.P2897783896508902358

`∑[A226390(char[2*n]+n)]`
-/

namespace A014011.P2897783896508902358
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226390 ((if ∃ j, f2 j = n then 1 else 0) + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014011.P2897783896508902358

/-! ## A014011.P18406921748009459339

`∑[A051742(n+1)+1]-A226390(n+1)`
-/

namespace A014011.P18406921748009459339
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051742 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A226390 (n + 1)

end

end A014011.P18406921748009459339

/-! ## A014011.P15122776326574218462

`A051741(n+1)-(n+3)*A226390(n+1)`
-/

namespace A014011.P15122776326574218462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051741 (n + 1) - (n + 3 : ℤ) * A226390 (n + 1)

end

end A014011.P15122776326574218462

/-! ## A014011.P15074291219825806966

`∑[A227388(n+2)]/(n+2)`
-/

namespace A014011.P15074291219825806966
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227388 (n + 2)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / (n + 2 : ℚ)

end

end A014011.P15074291219825806966

/-!
# A014014: Alternating Engel expansion of Pi.

The programs for A014014, there is no canonical definition to state claims against.
-/

/-! ## A014014.P3209538380231608380

`abs(2-A061233(n))+2`
-/

namespace A014014.P3209538380231608380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 - A061233 n| + 2

end

end A014014.P3209538380231608380

/-! ## A014014.P8181989857856645255

`A061233(n)+A000038(n)`
-/

namespace A014014.P8181989857856645255
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061233 n + A000038 n

end

end A014014.P8181989857856645255

/-! ## A014014.P9743938462154989825

`or(A000038(2*n), A061233(n))`
-/

namespace A014014.P9743938462154989825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000038 (2 * n)) (A061233 n)

end

end A014014.P9743938462154989825

/-! ## A014014.P6033250559929043665

`A000732(C(2, n+2))*A061233(n)`
-/

namespace A014014.P6033250559929043665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000732 (Nat.choose 2 (n + 2)) * A061233 n

end

end A014014.P6033250559929043665

/-! ## A014014.P6264345376525556708

`round(A159075(n)+A061233(n)+acot(n)²)`
-/

namespace A014014.P6264345376525556708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A159075 n : ℝ) + ((A061233 n : ℝ) + SequenceMachineLib.acot (n : ℝ) ^ 2))

end

end A014014.P6264345376525556708

/-! ## A014014.P1866679475968116923

`max(A061233(n), A303877(n))`
-/

namespace A014014.P1866679475968116923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  max (A061233 n) (A303877 n)

end

end A014014.P1866679475968116923

/-! ## A014014.P7151225679064893743

`A061233(n)+C(2, A000732(n))`
-/

namespace A014014.P7151225679064893743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061233 n + (Nat.choose 2 (A000732 n).toNat : ℤ)

end

end A014014.P7151225679064893743

/-!
# A014016: Expansion of inverse of 7th cyclotomic polynomial; period 7: repeat [1, -1, 0, 0, 0, 0, 0].

The programs for A014016, the canonical program `A014016.P12035295178090766100` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014016 has offset 0).

The definition of A014016 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A014016.P12035295178090766100

`ogf(1/(1+x+x^2+x^3+x^4+x^5+x^6))`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A014016

/-- `ogf(1/(1+x+x^2+x^3+x^4+x^5+x^6))` -/
def P12035295178090766100.Spec : Prop :=
  ∀ n, P12035295178090766100.a n = A014016 n

theorem P12035295178090766100.correct : P12035295178090766100.Spec := by
  intro n
  simp only [A014016]

end A014016

/-!
# A014017: Inverse of 8th cyclotomic polynomial.

The programs for A014017, the canonical program `A014017.P15686158458271042443` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014017 has offset 0).

The definition of A014017 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A014017.P15686158458271042443

`ogf(1/(1+x^4))`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A014017

/-- `ogf(1/(1+x^4))` -/
def P15686158458271042443.Spec : Prop :=
  ∀ n, P15686158458271042443.a n = A014017 n

theorem P15686158458271042443.correct : P15686158458271042443.Spec := by
  intro n
  simp only [A014017]

end A014017

/-!
# A014018: Inverse of 9th cyclotomic polynomial.

The programs for A014018, the canonical program `A014018.P7476334852539744715` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014018 has offset 0).

The definition of A014018 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A014018.P7476334852539744715

`ogf(1/(1+x^3+x^6))`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A014018

/-- `ogf(1/(1+x^3+x^6))` -/
def P7476334852539744715.Spec : Prop :=
  ∀ n, P7476334852539744715.a n = A014018 n

theorem P7476334852539744715.correct : P7476334852539744715.Spec := by
  intro n
  simp only [A014018]

end A014018

/-!
# A014019: Inverse of 10th cyclotomic polynomial.

The programs for A014019, the canonical program `A014019.P6267366408852008489` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014019 has offset 0).

The definition of A014019 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A014019.P6267366408852008489

`ogf(1/(1-x+x^2-x^3+x^4))`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A014019

/-- `ogf(1/(1-x+x^2-x^3+x^4))` -/
def P6267366408852008489.Spec : Prop :=
  ∀ n, P6267366408852008489.a n = A014019 n

theorem P6267366408852008489.correct : P6267366408852008489.Spec := by
  intro n
  simp only [A014019]

end A014019

/-!
# A014020: Inverse of 11th cyclotomic polynomial.

The programs for A014020, there is no canonical definition to state claims against.
-/

/-! ## A014020.P3120137249826114852

`A014031(n)*A033999(n)`
-/

namespace A014020.P3120137249826114852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014031 n * A033999 n

end

end A014020.P3120137249826114852

/-!
# A014021: Inverse of 12th cyclotomic polynomial.

The programs for A014021, the canonical program `A014021.P9068418944485466028` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014021 has offset 0).

The definition of A014021 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A014021.P9068418944485466028

`ogf(1/(1-x^2+x^4))`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A014021

/-- `ogf(1/(1-x^2+x^4))` -/
def P9068418944485466028.Spec : Prop :=
  ∀ n, P9068418944485466028.a n = A014021 n

theorem P9068418944485466028.correct : P9068418944485466028.Spec := by
  intro n
  simp only [A014021]

end A014021

/-!
# A014022: Inverse of 13th cyclotomic polynomial.

The programs for A014022, the canonical program `A014022.P13529364460648374080` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014022 has offset 0).

The definition of A014022 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A014022.P13529364460648374080

`A014035(n)*A033999(n)`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A014022

/-- `A014035(n)*A033999(n)` -/
def P13529364460648374080.Spec : Prop :=
  ∀ n, P13529364460648374080.a n = A014022 n

theorem P13529364460648374080.correct : P13529364460648374080.Spec := by
  intro n
  simp only [A014022]

end A014022

/-!
# A014023: Inverse of 14th cyclotomic polynomial.

The programs for A014023, the canonical program `A014023.P5996855397169974` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014023 has offset 0).

The definition of A014023 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A014023.P5996855397169974

`ogf(1/(1-x+x^2-x^3+x^4-x^5+x^6))`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A014023

/-- `ogf(1/(1-x+x^2-x^3+x^4-x^5+x^6))` -/
def P5996855397169974.Spec : Prop :=
  ∀ n, P5996855397169974.a n = A014023 n

theorem P5996855397169974.correct : P5996855397169974.Spec := by
  intro n
  simp only [A014023]

end A014023

/-!
# A014024: Inverse of 15th cyclotomic polynomial.

The programs for A014024, the canonical program `A014024.P8684973157512155438` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014024 has offset 0).

The definition of A014024 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A014024.P8684973157512155438

`ogf(1/(1-x+x^3-x^4+x^5-x^7+x^8))`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A014024

/-- `ogf(1/(1-x+x^3-x^4+x^5-x^7+x^8))` -/
def P8684973157512155438.Spec : Prop :=
  ∀ n, P8684973157512155438.a n = A014024 n

theorem P8684973157512155438.correct : P8684973157512155438.Spec := by
  intro n
  simp only [A014024]

end A014024

/-!
# A014025: Expansion of the inverse of the 16th cyclotomic polynomial.

The programs for A014025, the canonical program `A014025.P13781293080529619749` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014025 has offset 0).

The definition of A014025 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A014025.P13781293080529619749

`ogf(1/(1+x^8))`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A014025

/-- `ogf(1/(1+x^8))` -/
def P13781293080529619749.Spec : Prop :=
  ∀ n, P13781293080529619749.a n = A014025 n

theorem P13781293080529619749.correct : P13781293080529619749.Spec := by
  intro n
  simp only [A014025]

end A014025

/-!
# A014026: Inverse of 17th cyclotomic polynomial.

The programs for A014026, the canonical program `A014026.P1243097456804924514` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014026 has offset 0).

The definition of A014026 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A014026.P1243097456804924514

`ogf(1/(1+x+x^2+x^3+x^4+x^5+x^6+x^7+x^8+x^9+x^10+x^11+x^12+x^13+x^14+x^15+x^16))`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A014026

/-- `ogf(1/(1+x+x^2+x^3+x^4+x^5+x^6+x^7+x^8+x^9+x^10+x^11+x^12+x^13+x^14+x^15+x^16))` -/
def P1243097456804924514.Spec : Prop :=
  ∀ n, P1243097456804924514.a n = A014026 n

theorem P1243097456804924514.correct : P1243097456804924514.Spec := by
  intro n
  simp only [A014026]

end A014026

/-!
# A014027: Inverse of 18th cyclotomic polynomial.

The programs for A014027, the canonical program `A014027.P8616612861785507738` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014027 has offset 0).

The definition of A014027 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A014027.P8616612861785507738

`ogf(1/(1-x^3+x^6))`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A014027

/-- `ogf(1/(1-x^3+x^6))` -/
def P8616612861785507738.Spec : Prop :=
  ∀ n, P8616612861785507738.a n = A014027 n

theorem P8616612861785507738.correct : P8616612861785507738.Spec := by
  intro n
  simp only [A014027]

end A014027

/-!
# A014028: Inverse of 19th cyclotomic polynomial.

The programs for A014028, there is no canonical definition to state claims against.
-/

/-! ## A014028.P10215422084267624927

`A014047(n)*A033999(n)`
-/

namespace A014028.P10215422084267624927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014047 n * A033999 n

end

end A014028.P10215422084267624927

/-!
# A014029: Inverse of 20th cyclotomic polynomial.

The programs for A014029, the canonical program `A014029.P10471465498335842958` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014029 has offset 0).

The definition of A014029 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A014029.P10471465498335842958

`ogf(1/(1-x^2+x^4-x^6+x^8))`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A014029

/-- `ogf(1/(1-x^2+x^4-x^6+x^8))` -/
def P10471465498335842958.Spec : Prop :=
  ∀ n, P10471465498335842958.a n = A014029 n

theorem P10471465498335842958.correct : P10471465498335842958.Spec := by
  intro n
  simp only [A014029]

end A014029

/-!
# A014030: Inverse of 21st cyclotomic polynomial.

The programs for A014030, the canonical program `A014030.P14784751327268084890` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014030 has offset 0).

The definition of A014030 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A014030.P14784751327268084890

`ogf(1/(1-x+x^3-x^4+x^6-x^8+x^9-x^11+x^12))`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A014030

/-- `ogf(1/(1-x+x^3-x^4+x^6-x^8+x^9-x^11+x^12))` -/
def P14784751327268084890.Spec : Prop :=
  ∀ n, P14784751327268084890.a n = A014030 n

theorem P14784751327268084890.correct : P14784751327268084890.Spec := by
  intro n
  simp only [A014030]

end A014030

/-!
# A014031: Inverse of 22nd cyclotomic polynomial.

The programs for A014031, there is no canonical definition to state claims against.
-/

/-! ## A014031.P17877461111683205642

`A014020(n)*A033999(n)`
-/

namespace A014031.P17877461111683205642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014020 n * A033999 n

end

end A014031.P17877461111683205642

/-!
# A014032: Inverse of 23rd cyclotomic polynomial.

The programs for A014032, there is no canonical definition to state claims against.
-/

/-! ## A014032.P11129245700203068743

`(-1)^n*A014055(n)`
-/

namespace A014032.P11129245700203068743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A014055 n

end

end A014032.P11129245700203068743

/-!
# A014033: Inverse of 24th cyclotomic polynomial.

The programs for A014033, the canonical program `A014033.P2221260297677711707` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014033 has offset 0).

The definition of A014033 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A014033.P2221260297677711707

`ogf(1/(1-x^4+x^8))`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A014033

/-- `ogf(1/(1-x^4+x^8))` -/
def P2221260297677711707.Spec : Prop :=
  ∀ n, P2221260297677711707.a n = A014033 n

theorem P2221260297677711707.correct : P2221260297677711707.Spec := by
  intro n
  simp only [A014033]

end A014033

/-!
# A014034: Inverse of 25th cyclotomic polynomial.

The programs for A014034, the canonical program `A014034.P12558889378384144081` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014034 has offset 0).

The definition of A014034 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A014034.P12558889378384144081

`ogf(1/(1+x^5+x^10+x^15+x^20))`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A014034

/-- `ogf(1/(1+x^5+x^10+x^15+x^20))` -/
def P12558889378384144081.Spec : Prop :=
  ∀ n, P12558889378384144081.a n = A014034 n

theorem P12558889378384144081.correct : P12558889378384144081.Spec := by
  intro n
  simp only [A014034]

end A014034

/-!
# A014035: Inverse of 26th cyclotomic polynomial.

The programs for A014035, the canonical program `A014035.P9043399292843675734` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014035 has offset 0).

The definition of A014035 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A014035.P9043399292843675734

`A014025(A057363(n))`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A014035

/-- `A014025(A057363(n))` -/
def P9043399292843675734.Spec : Prop :=
  ∀ n, P9043399292843675734.a n = A014035 n

theorem P9043399292843675734.correct : P9043399292843675734.Spec := by
  intro n
  simp only [A014035]

end A014035

/-!
# A014036: Inverse of 27th cyclotomic polynomial.

The programs for A014036, the canonical program `A014036.P17980878853712901788` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014036 has offset 0).

The definition of A014036 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A014036.P17980878853712901788

`ogf(1/(1+x^9+x^18))`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A014036

/-- `ogf(1/(1+x^9+x^18))` -/
def P17980878853712901788.Spec : Prop :=
  ∀ n, P17980878853712901788.a n = A014036 n

theorem P17980878853712901788.correct : P17980878853712901788.Spec := by
  intro n
  simp only [A014036]

end A014036

/-!
# A014037: Inverse of 28th cyclotomic polynomial.

The programs for A014037, the canonical program `A014037.P13287449711097190083` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014037 has offset 0).

The definition of A014037 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A014037.P13287449711097190083

`ogf(1/(1-x^2+x^4-x^6+x^8-x^10+x^12))`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A014037

/-- `ogf(1/(1-x^2+x^4-x^6+x^8-x^10+x^12))` -/
def P13287449711097190083.Spec : Prop :=
  ∀ n, P13287449711097190083.a n = A014037 n

theorem P13287449711097190083.correct : P13287449711097190083.Spec := by
  intro n
  simp only [A014037]

end A014037

/-!
# A014038: Inverse of 29th cyclotomic polynomial.

The programs for A014038, there is no canonical definition to state claims against.
-/

/-! ## A014038.P9820260836992005502

`A014067(n)*(-1)^n`
-/

namespace A014038.P9820260836992005502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014067 n * (-1) ^ n

end

end A014038.P9820260836992005502

/-!
# A014039: Inverse of 30th cyclotomic polynomial.

The programs for A014039, the canonical program `A014039.P7209045196811655047` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014039 has offset 0).

The definition of A014039 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A014039.P7209045196811655047

`ogf(1/(1+x-x^3-x^4-x^5+x^7+x^8))`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A014039

/-- `ogf(1/(1+x-x^3-x^4-x^5+x^7+x^8))` -/
def P7209045196811655047.Spec : Prop :=
  ∀ n, P7209045196811655047.a n = A014039 n

theorem P7209045196811655047.correct : P7209045196811655047.Spec := by
  intro n
  simp only [A014039]

end A014039

/-!
# A014040: Inverse of 31st cyclotomic polynomial.

The programs for A014040, there is no canonical definition to state claims against.
-/

/-! ## A014040.P7278088118884079005

`A014071(n)*A033999(n)`
-/

namespace A014040.P7278088118884079005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014071 n * A033999 n

end

end A014040.P7278088118884079005

/-!
# A014041: Inverse of 32nd cyclotomic polynomial.

The programs for A014041, the canonical program `A014041.P14725064856251074395` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014041 has offset 0).

The definition of A014041 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A014041.P14725064856251074395

`ogf(1/(1+x^16))`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A014041

/-- `ogf(1/(1+x^16))` -/
def P14725064856251074395.Spec : Prop :=
  ∀ n, P14725064856251074395.a n = A014041 n

theorem P14725064856251074395.correct : P14725064856251074395.Spec := by
  intro n
  simp only [A014041]

end A014041

/-!
# A014042: Inverse of 33rd cyclotomic polynomial.

The programs for A014042, the canonical program `A014042.P2652100816279776159` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014042 has offset 0).

The definition of A014042 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A014042.P2652100816279776159

`ogf(1/(1-x+x^3-x^4+x^6-x^7+x^9-x^10+x^11-x^13+x^14-x^16+x^17-x^19+x^20))`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A014042

/-- `ogf(1/(1-x+x^3-x^4+x^6-x^7+x^9-x^10+x^11-x^13+x^14-x^16+x^17-x^19+x^20))` -/
def P2652100816279776159.Spec : Prop :=
  ∀ n, P2652100816279776159.a n = A014042 n

theorem P2652100816279776159.correct : P2652100816279776159.Spec := by
  intro n
  simp only [A014042]

end A014042

/-!
# A014043: Inverse of 34th cyclotomic polynomial.

The programs for A014043, the canonical program `A014043.P1402232794533510229` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014043 has offset 0).

The definition of A014043 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A014043.P1402232794533510229

`A014026(n)*A033999(n)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A014043

/-- `A014026(n)*A033999(n)` -/
def P1402232794533510229.Spec : Prop :=
  ∀ n, P1402232794533510229.a n = A014043 n

theorem P1402232794533510229.correct : P1402232794533510229.Spec := by
  intro n
  simp only [A014043]

end A014043

/-!
# A014044: Inverse of 35th cyclotomic polynomial.

The programs for A014044, the canonical program `A014044.P2716091919977651212` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014044 has offset 0).

The definition of A014044 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A014044.P2716091919977651212

`ogf(1/(1-x+x^5-x^6+x^7-x^8+x^10-x^11+x^12-x^13+x^14-x^16+x^17-x^18+x^19-x^23+x^24))`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A014044

/-- `ogf(1/(1-x+x^5-x^6+x^7-x^8+x^10-x^11+x^12-x^13+x^14-x^16+x^17-x^18+x^19-x^23+x^24))` -/
def P2716091919977651212.Spec : Prop :=
  ∀ n, P2716091919977651212.a n = A014044 n

theorem P2716091919977651212.correct : P2716091919977651212.Spec := by
  intro n
  simp only [A014044]

end A014044

/-!
# A014045: Inverse of 36th cyclotomic polynomial.

The programs for A014045, the canonical program `A014045.P18433801526221418330` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014045 has offset 0).

The definition of A014045 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A014045.P18433801526221418330

`ogf(1/(1-x^6+x^12))`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A014045

/-- `ogf(1/(1-x^6+x^12))` -/
def P18433801526221418330.Spec : Prop :=
  ∀ n, P18433801526221418330.a n = A014045 n

theorem P18433801526221418330.correct : P18433801526221418330.Spec := by
  intro n
  simp only [A014045]

end A014045

/-!
# A014047: Inverse of 38th cyclotomic polynomial.

The programs for A014047, there is no canonical definition to state claims against.
-/

/-! ## A014047.P15042702812957702316

`A014028(n)*A033999(n)`
-/

namespace A014047.P15042702812957702316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014028 n * A033999 n

end

end A014047.P15042702812957702316

/-!
# A014048: Inverse of 39th cyclotomic polynomial.

The programs for A014048, there is no canonical definition to state claims against.
-/

/-! ## A014048.P4011209524093813990

`A014087(n)*A033999(n)`
-/

namespace A014048.P4011209524093813990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014087 n * A033999 n

end

end A014048.P4011209524093813990

/-!
# A014049: Inverse of 40th cyclotomic polynomial.

The programs for A014049, the canonical program `A014049.P6714396449392787227` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014049 has offset 0).

The definition of A014049 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A014049.P6714396449392787227

`A014029(lcm(2, n)/2)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A014049

/-- `A014029(lcm(2, n)/2)` -/
def P6714396449392787227.Spec : Prop :=
  ∀ n, P6714396449392787227.a n = A014049 n

theorem P6714396449392787227.correct : P6714396449392787227.Spec := by
  intro n
  simp only [A014049]

end A014049

/-!
# A014050: a(n) = (n^2+1)^n.

The programs for A014050, the canonical program `A014050.P7039779300862470690` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014050 has offset 0).

The definition of A014050 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n²+1)^n` (program `A014050.P7039779300862470690`, by `A014050.P7039779300862470690.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014050.P7039779300862470690

`(n²+1)^n`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A014050

/-- `(n²+1)^n` -/
def P7039779300862470690.Spec : Prop :=
  ∀ n, (P7039779300862470690.a n : ℤ) = A014050 n

theorem P7039779300862470690.correct : P7039779300862470690.Spec := by
  intro n
  simp only [A014050]

end A014050

/-! ## A014050.P4282295479376759163

`∑{#}[n, C(n, #)*n^(2*#)]`
-/

namespace A014050.P4282295479376759163
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose n k * n ^ (2 * k)

end

end A014050.P4282295479376759163

namespace A014050

/-- `∑{#}[n, C(n, #)*n^(2*#)]` -/
def P4282295479376759163.Spec : Prop :=
  ∀ n, (P4282295479376759163.a n : ℤ) = A014050 n

end A014050

/-! ## A014050.P10015462502139983061

`fp[sqrt(n)]^n`
-/

namespace A014050.P10015462502139983061
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (n : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0 ^ n

end

end A014050.P10015462502139983061

namespace A014050

/-- `fp[sqrt(n)]^n` -/
def P10015462502139983061.Spec : Prop :=
  ∀ n, (P10015462502139983061.a n : ℤ) = A014050 n

end A014050

/-! ## A014050.P11442823414295910257

`(cos(atan(n))^-n)²`
-/

namespace A014050.P11442823414295910257
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (Real.cos (Real.arctan (n : ℝ)) ^ (-(n : ℤ) : ℤ)) ^ 2

end

end A014050.P11442823414295910257

namespace A014050

/-- `(cos(atan(n))^-n)²` -/
def P11442823414295910257.Spec : Prop :=
  ∀ n, P11442823414295910257.a n = (A014050 n : ℝ)

end A014050

/-! ## A014050.P14555534328424830199

`(sin(acot(n))^-n)²`
-/

namespace A014050.P14555534328424830199
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (Real.sin (SequenceMachineLib.acot (n : ℝ)) ^ (-(n : ℤ) : ℤ)) ^ 2

end

end A014050.P14555534328424830199

namespace A014050

/-- `(sin(acot(n))^-n)²` -/
def P14555534328424830199.Spec : Prop :=
  ∀ n, P14555534328424830199.a n = (A014050 n : ℝ)

end A014050

/-!
# A014051: Inverse of 42nd cyclotomic polynomial.

The programs for A014051, the canonical program `A014051.P18181555456456612202` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014051 has offset 0).

The definition of A014051 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A014051.P18181555456456612202

`A014030(n)*A033999(n)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A014051

/-- `A014030(n)*A033999(n)` -/
def P18181555456456612202.Spec : Prop :=
  ∀ n, P18181555456456612202.a n = A014051 n

theorem P18181555456456612202.correct : P18181555456456612202.Spec := by
  intro n
  simp only [A014051]

end A014051

/-!
# A014052: a(n) = floor((n+1/n)^n).

The programs for A014052, the canonical program `A014052.P12793985293094531398` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014052 has offset 1).

The definition of A014052 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor((n+1+1/(n+1))^(n+1))` (program `A014052.P12793985293094531398`, by `A014052.P12793985293094531398.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014052.P12793985293094531398

`floor((n+1+1/(n+1))^(n+1))`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A014052

/-- `floor((n+1+1/(n+1))^(n+1))` -/
def P12793985293094531398.Spec : Prop :=
  ∀ n, P12793985293094531398.a n = A014052 (n + 1)

theorem P12793985293094531398.correct : P12793985293094531398.Spec := by
  intro n
  simp only [A014052, Nat.add_sub_cancel]

end A014052

/-! ## A014052.P14844650373773979202

`ceil((ratio[n+1]+n)^(n+1))-ceil(sin(n)²)`
-/

namespace A014052.P14844650373773979202
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((f1 (n + 1) : ℚ) / (f1 n : ℚ) + (n : ℚ)) ^ (n + 1)⌉ - ⌈Real.sin (n : ℝ) ^ 2⌉

end

end A014052.P14844650373773979202

namespace A014052

/-- `ceil((ratio[n+1]+n)^(n+1))-ceil(sin(n)²)` -/
def P14844650373773979202.Spec : Prop :=
  ∀ n, P14844650373773979202.a n = A014052 (n + 1)

end A014052

/-! ## A014052.P91808002087821032

`A014058(n+1)-char[col(n)+1]`
-/

namespace A014052.P91808002087821032
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n + 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014058 (n + 1) - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A014052.P91808002087821032

namespace A014052

/-- `A014058(n+1)-char[col(n)+1]` -/
def P91808002087821032.Spec : Prop :=
  ∀ n, P91808002087821032.a n = A014052 (n + 1)

end A014052

/-! ## A014052.P6001975197816646796

`A057428(n)+ceil((ratio[n+1]+n)^(n+1))`
-/

namespace A014052.P6001975197816646796
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057428 n + ⌈((f1 (n + 1) : ℚ) / (f1 n : ℚ) + (n : ℚ)) ^ (n + 1)⌉

end

end A014052.P6001975197816646796

namespace A014052

/-- `A057428(n)+ceil((ratio[n+1]+n)^(n+1))` -/
def P6001975197816646796.Spec : Prop :=
  ∀ n, P6001975197816646796.a n = A014052 (n + 1)

end A014052

/-! ## A014052.P11146969813891136066

`ceil((ratio[n+1]+n)^(n+1))-A057427(n)`
-/

namespace A014052.P11146969813891136066
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((f1 (n + 1) : ℚ) / (f1 n : ℚ) + (n : ℚ)) ^ (n + 1)⌉ - A057427 n

end

end A014052.P11146969813891136066

namespace A014052

/-- `ceil((ratio[n+1]+n)^(n+1))-A057427(n)` -/
def P11146969813891136066.Spec : Prop :=
  ∀ n, P11146969813891136066.a n = A014052 (n + 1)

end A014052

/-! ## A014052.P9034406392417222512

`ceil((ratio[n+1]+n)^(n+1))-char[A064989(n+1)]`
-/

namespace A014052.P9034406392417222512
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064989 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((f1 (n + 1) : ℚ) / (f1 n : ℚ) + (n : ℚ)) ^ (n + 1)⌉ - ((if ∃ j, f2 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A014052.P9034406392417222512

namespace A014052

/-- `ceil((ratio[n+1]+n)^(n+1))-char[A064989(n+1)]` -/
def P9034406392417222512.Spec : Prop :=
  ∀ n, P9034406392417222512.a n = A014052 (n + 1)

end A014052

/-! ## A014052.P18004891206212534485

`A014058(n+1)-A178334(n)`
-/

namespace A014052.P18004891206212534485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014058 (n + 1) - A178334 n

end

end A014052.P18004891206212534485

namespace A014052

/-- `A014058(n+1)-A178334(n)` -/
def P18004891206212534485.Spec : Prop :=
  ∀ n, P18004891206212534485.a n = A014052 (n + 1)

end A014052

/-! ## A014052.P1527659424399806925

`ceil((ratio[n+1]+n)^(n+1))-A001222(A008578(n+1))`
-/

namespace A014052.P1527659424399806925
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((f1 (n + 1) : ℚ) / (f1 n : ℚ) + (n : ℚ)) ^ (n + 1)⌉ - A001222 (A008578 (n + 1)).toNat

end

end A014052.P1527659424399806925

namespace A014052

/-- `ceil((ratio[n+1]+n)^(n+1))-A001222(A008578(n+1))` -/
def P1527659424399806925.Spec : Prop :=
  ∀ n, P1527659424399806925.a n = A014052 (n + 1)

end A014052

/-! ## A014052.P4575640245280634902

`A014058(n+1)+A197604(n+1)-A197904(n+1)`
-/

namespace A014052.P4575640245280634902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014058 (n + 1) + (A197604 (n + 1) - A197904 (n + 1))

end

end A014052.P4575640245280634902

namespace A014052

/-- `A014058(n+1)+A197604(n+1)-A197904(n+1)` -/
def P4575640245280634902.Spec : Prop :=
  ∀ n, P4575640245280634902.a n = A014052 (n + 1)

end A014052

/-!
# A014053: Inverse of 44th cyclotomic polynomial.

The programs for A014053, there is no canonical definition to state claims against.
-/

/-! ## A014053.P11533572948507191209

`A014031(A026741(n)+A014031(n))`
-/

namespace A014053.P11533572948507191209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014031 (A026741 n + A014031 n).toNat

end

end A014053.P11533572948507191209

/-!
# A014054: Inverse of 45th cyclotomic polynomial.

The programs for A014054, there is no canonical definition to state claims against.
-/

/-! ## A014054.P2114231364711650684

`(xor(1, n)-n)*A014099(n)`
-/

namespace A014054.P2114231364711650684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((Nat.xor 1 n : ℤ) - (n : ℤ)) * A014099 n

end

end A014054.P2114231364711650684

/-!
# A014055: Inverse of 46th cyclotomic polynomial.

The programs for A014055, there is no canonical definition to state claims against.
-/

/-! ## A014055.P14262243227544489745

`A014032(n)*A033999(n)`
-/

namespace A014055.P14262243227544489745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014032 n * A033999 n

end

end A014055.P14262243227544489745

/-!
# A014056: a(n) = round( (n + 1/n)^n ).

The programs for A014056, the canonical program `A014056.P6535286672757630371` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014056 has offset 1).

The definition of A014056 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `round((n+1+1/(n+1))^(n+1))` (program `A014056.P6535286672757630371`, by `A014056.P6535286672757630371.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014056.P6535286672757630371

`round((n+1+1/(n+1))^(n+1))`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A014056

/-- `round((n+1+1/(n+1))^(n+1))` -/
def P6535286672757630371.Spec : Prop :=
  ∀ n, P6535286672757630371.a n = A014056 (n + 1)

theorem P6535286672757630371.correct : P6535286672757630371.Spec := by
  intro n
  simp only [A014056, Nat.add_sub_cancel]

end A014056

/-! ## A014056.P10025692860290432391

`A107846(A129519(n))+A014052(n+1)`
-/

namespace A014056.P10025692860290432391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107846 (A129519 n).toNat + A014052 (n + 1)

end

end A014056.P10025692860290432391

namespace A014056

/-- `A107846(A129519(n))+A014052(n+1)` -/
def P10025692860290432391.Spec : Prop :=
  ∀ n, P10025692860290432391.a n = A014056 (n + 1)

end A014056

/-! ## A014056.P15628034520887467141

`A014058(n+1)-A069513(A069557(n+1))`
-/

namespace A014056.P15628034520887467141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014058 (n + 1) - A069513 (A069557 (n + 1)).toNat

end

end A014056.P15628034520887467141

namespace A014056

/-- `A014058(n+1)-A069513(A069557(n+1))` -/
def P15628034520887467141.Spec : Prop :=
  ∀ n, P15628034520887467141.a n = A014056 (n + 1)

end A014056

/-! ## A014056.P6803878112188026925

`A014030(A014006(n))+floor((ratio[n+1]+n)^(n+1))`
-/

namespace A014056.P6803878112188026925
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014030 (A014006 n).toNat + ⌊((f1 (n + 1) : ℚ) / (f1 n : ℚ) + (n : ℚ)) ^ (n + 1)⌋

end

end A014056.P6803878112188026925

namespace A014056

/-- `A014030(A014006(n))+floor((ratio[n+1]+n)^(n+1))` -/
def P6803878112188026925.Spec : Prop :=
  ∀ n, P6803878112188026925.a n = A014056 (n + 1)

end A014056

/-! ## A014056.P16411911326977213217

`A046660(A070933(n))+floor((ratio[n+1]+n)^(n+1))`
-/

namespace A014056.P16411911326977213217
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046660 (A070933 n).toNat + ⌊((f1 (n + 1) : ℚ) / (f1 n : ℚ) + (n : ℚ)) ^ (n + 1)⌋

end

end A014056.P16411911326977213217

namespace A014056

/-- `A046660(A070933(n))+floor((ratio[n+1]+n)^(n+1))` -/
def P16411911326977213217.Spec : Prop :=
  ∀ n, P16411911326977213217.a n = A014056 (n + 1)

end A014056

/-!
# A014057: Inverse of 48th cyclotomic polynomial.

The programs for A014057, the canonical program `A014057.P17185432036105878235` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014057 has offset 0).

The definition of A014057 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A014057.P17185432036105878235

`A014033(gcd(n, ∑[n]))`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A014057

/-- `A014033(gcd(n, ∑[n]))` -/
def P17185432036105878235.Spec : Prop :=
  ∀ n, P17185432036105878235.a n = A014057 n

theorem P17185432036105878235.correct : P17185432036105878235.Spec := by
  intro n
  simp only [A014057]

end A014057

/-!
# A014058: a(n) = ceiling((n+1/n)^n).

The programs for A014058, the canonical program `A014058.P5997024804329497672` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014058 has offset 1).

The definition of A014058 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ceil((n+1+1/(n+1))^(n+1))` (program `A014058.P5997024804329497672`, by `A014058.P5997024804329497672.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014058.P5997024804329497672

`ceil((n+1+1/(n+1))^(n+1))`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A014058

/-- `ceil((n+1+1/(n+1))^(n+1))` -/
def P5997024804329497672.Spec : Prop :=
  ∀ n, P5997024804329497672.a n = A014058 (n + 1)

theorem P5997024804329497672.correct : P5997024804329497672.Spec := by
  intro n
  simp only [A014058, Nat.add_sub_cancel]

end A014058

/-! ## A014058.P16107485084005946461

`A014052(n+1)+ceil(abs(sin(n)))`
-/

namespace A014058.P16107485084005946461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014052 (n + 1) + ⌈|Real.sin (n : ℝ)|⌉

end

end A014058.P16107485084005946461

namespace A014058

/-- `A014052(n+1)+ceil(abs(sin(n)))` -/
def P16107485084005946461.Spec : Prop :=
  ∀ n, P16107485084005946461.a n = A014058 (n + 1)

end A014058

/-! ## A014058.P16563831918574585500

`A178334(n)+floor((ratio[n+1]+n)^(n+1))`
-/

namespace A014058.P16563831918574585500
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178334 n + ⌊((f1 (n + 1) : ℚ) / (f1 n : ℚ) + (n : ℚ)) ^ (n + 1)⌋

end

end A014058.P16563831918574585500

namespace A014058

/-- `A178334(n)+floor((ratio[n+1]+n)^(n+1))` -/
def P16563831918574585500.Spec : Prop :=
  ∀ n, P16563831918574585500.a n = A014058 (n + 1)

end A014058

/-! ## A014058.P10053872511445300452

`floor((ratio[n+1]+n)^(n+1))-A057428(n)`
-/

namespace A014058.P10053872511445300452
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((f1 (n + 1) : ℚ) / (f1 n : ℚ) + (n : ℚ)) ^ (n + 1)⌋ - A057428 n

end

end A014058.P10053872511445300452

namespace A014058

/-- `floor((ratio[n+1]+n)^(n+1))-A057428(n)` -/
def P10053872511445300452.Spec : Prop :=
  ∀ n, P10053872511445300452.a n = A014058 (n + 1)

end A014058

/-! ## A014058.P16117991207470479028

`A057427(n)+floor((n+1+1/(n+1))^(n+1))`
-/

namespace A014058.P16117991207470479028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n + ⌊((n + 1 : ℚ) + 1 / (n + 1 : ℚ)) ^ (n + 1)⌋

end

end A014058.P16117991207470479028

namespace A014058

/-- `A057427(n)+floor((n+1+1/(n+1))^(n+1))` -/
def P16117991207470479028.Spec : Prop :=
  ∀ n, P16117991207470479028.a n = A014058 (n + 1)

end A014058

/-! ## A014058.P8808398612959802731

`char[A064989(n+1)]+floor((n+1+1/(n+1))^(n+1))`
-/

namespace A014058.P8808398612959802731
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064989 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) + ⌊((n + 1 : ℚ) + 1 / (n + 1 : ℚ)) ^ (n + 1)⌋

end

end A014058.P8808398612959802731

namespace A014058

/-- `char[A064989(n+1)]+floor((n+1+1/(n+1))^(n+1))` -/
def P8808398612959802731.Spec : Prop :=
  ∀ n, P8808398612959802731.a n = A014058 (n + 1)

end A014058

/-! ## A014058.P13510285604068306283

`A001222(A008578(n+1))+floor((ratio[n+1]+n)^(n+1))`
-/

namespace A014058.P13510285604068306283
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A008578 (n + 1)).toNat + ⌊((f1 (n + 1) : ℚ) / (f1 n : ℚ) + (n : ℚ)) ^ (n + 1)⌋

end

end A014058.P13510285604068306283

namespace A014058

/-- `A001222(A008578(n+1))+floor((ratio[n+1]+n)^(n+1))` -/
def P13510285604068306283.Spec : Prop :=
  ∀ n, P13510285604068306283.a n = A014058 (n + 1)

end A014058

/-! ## A014058.P3668757056705170797

`A014052(n+1)+A001876(A001876(n))`
-/

namespace A014058.P3668757056705170797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014052 (n + 1) + A001876 (A001876 n).toNat

end

end A014058.P3668757056705170797

namespace A014058

/-- `A014052(n+1)+A001876(A001876(n))` -/
def P3668757056705170797.Spec : Prop :=
  ∀ n, P3668757056705170797.a n = A014058 (n + 1)

end A014058

/-! ## A014058.P3533022265052866522

`A014052(n+1)+A001221(A062383(n))`
-/

namespace A014058.P3533022265052866522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014052 (n + 1) + A001221 (A062383 n).toNat

end

end A014058.P3533022265052866522

namespace A014058

/-- `A014052(n+1)+A001221(A062383(n))` -/
def P3533022265052866522.Spec : Prop :=
  ∀ n, P3533022265052866522.a n = A014058 (n + 1)

end A014058

/-! ## A014058.P6332194949483109444

`A014052(n+1)+val(A010000(n), A059100(n))`
-/

namespace A014058.P6332194949483109444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014052 (n + 1) + (SequenceMachineLib.valuation (A010000 n).toNat (A059100 n).toNat : ℤ)

end

end A014058.P6332194949483109444

namespace A014058

/-- `A014052(n+1)+val(A010000(n), A059100(n))` -/
def P6332194949483109444.Spec : Prop :=
  ∀ n, P6332194949483109444.a n = A014058 (n + 1)

end A014058

/-!
# A014059: Inverse of 50th cyclotomic polynomial.

The programs for A014059, the canonical program `A014059.P13593079728019297414` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014059 has offset 0).

The definition of A014059 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A014059.P13593079728019297414

`A014034(n)*(-1)^n`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A014059

/-- `A014034(n)*(-1)^n` -/
def P13593079728019297414.Spec : Prop :=
  ∀ n, P13593079728019297414.a n = A014059 n

theorem P13593079728019297414.correct : P13593079728019297414.Spec := by
  intro n
  simp only [A014059]

end A014059

/-!
# A014060: Inverse of 51st cyclotomic polynomial.

The programs for A014060, there is no canonical definition to state claims against.
-/

/-! ## A014060.P17891205227949646984

`A014111(n)*A033999(n)`
-/

namespace A014060.P17891205227949646984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014111 n * A033999 n

end

end A014060.P17891205227949646984

/-!
# A014061: Inverse of 52nd cyclotomic polynomial.

The programs for A014061, the canonical program `A014061.P12385080731141190968` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014061 has offset 0).

The definition of A014061 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A014061.P12385080731141190968

`A014035(A026741(n)+A014035(n))`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A014061

/-- `A014035(A026741(n)+A014035(n))` -/
def P12385080731141190968.Spec : Prop :=
  ∀ n, P12385080731141190968.a n = A014061 n

theorem P12385080731141190968.correct : P12385080731141190968.Spec := by
  intro n
  simp only [A014061]

end A014061

/-!
# A014062: a(n) = binomial(n^2, n).

The programs for A014062, the canonical program `A014062.P18046771491226311874` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014062 has offset 0).

The definition of A014062 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `C(n², n)` (program `A014062.P18046771491226311874`, by `A014062.P18046771491226311874.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014062.P18046771491226311874

`C(n², n)`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A014062

/-- `C(n², n)` -/
def P18046771491226311874.Spec : Prop :=
  ∀ n, (P18046771491226311874.a n : ℤ) = A014062 n

theorem P18046771491226311874.correct : P18046771491226311874.Spec := by
  intro n
  simp only [A014062]

end A014062

/-! ## A014062.P13971450616008259889

`∑{#}[n, C(#^(C(#, n)+1), n)]`
-/

namespace A014062.P13971450616008259889
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose (k ^ (Nat.choose k n + 1)) n

end

end A014062.P13971450616008259889

namespace A014062

/-- `∑{#}[n, C(#^(C(#, n)+1), n)]` -/
def P13971450616008259889.Spec : Prop :=
  ∀ n, (P13971450616008259889.a n : ℤ) = A014062 n

end A014062

/-! ## A014062.P16979449521110682984

`∑{#}[n, C(n*#, n*n-#)]`
-/

namespace A014062.P16979449521110682984
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose (n * k) ((n * n : ℤ) - (k : ℤ)).toNat

end

end A014062.P16979449521110682984

namespace A014062

/-- `∑{#}[n, C(n*#, n*n-#)]` -/
def P16979449521110682984.Spec : Prop :=
  ∀ n, (P16979449521110682984.a n : ℤ) = A014062 n

end A014062

/-! ## A014062.P9846294412347650004

`∑{#}[n, C(#, n)*C(n*n, n)]`
-/

namespace A014062.P9846294412347650004
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose k n * Nat.choose (n * n) n

end

end A014062.P9846294412347650004

namespace A014062

/-- `∑{#}[n, C(#, n)*C(n*n, n)]` -/
def P9846294412347650004.Spec : Prop :=
  ∀ n, (P9846294412347650004.a n : ℤ) = A014062 n

end A014062

/-! ## A014062.P8976735589958108004

`A055789(n²)`
-/

namespace A014062.P8976735589958108004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055789 (n ^ 2)

end

end A014062.P8976735589958108004

namespace A014062

/-- `A055789(n²)` -/
def P8976735589958108004.Spec : Prop :=
  ∀ n, P8976735589958108004.a n = A014062 n

end A014062

/-!
# A014063: Inverse of 54th cyclotomic polynomial.

The programs for A014063, the canonical program `A014063.P15730385007772296176` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014063 has offset 0).

The definition of A014063 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A014063.P15730385007772296176

`A014045(round(2*n/3))`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A014063

/-- `A014045(round(2*n/3))` -/
def P15730385007772296176.Spec : Prop :=
  ∀ n, P15730385007772296176.a n = A014063 n

theorem P15730385007772296176.correct : P15730385007772296176.Spec := by
  intro n
  simp only [A014063]

end A014063

/-!
# A014064: Coefficients of the reciprocal of the 55th cyclotomic polynomial.

The programs for A014064, there is no canonical definition to state claims against.
-/

/-! ## A014064.P4974366269672143067

`A014119(n)*A033999(n)`
-/

namespace A014064.P4974366269672143067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014119 n * A033999 n

end

end A014064.P4974366269672143067

/-!
# A014065: Inverse of 56th cyclotomic polynomial.

The programs for A014065, the canonical program `A014065.P13821590454930267756` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014065 has offset 0).

The definition of A014065 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A014065.P13821590454930267756

`A014037(n/gcd(2, n))`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A014065

/-- `A014037(n/gcd(2, n))` -/
def P13821590454930267756.Spec : Prop :=
  ∀ n, P13821590454930267756.a n = A014065 n

theorem P13821590454930267756.correct : P13821590454930267756.Spec := by
  intro n
  simp only [A014065]

end A014065

/-!
# A014066: Inverse of 57th cyclotomic polynomial.

The programs for A014066, there is no canonical definition to state claims against.
-/

/-! ## A014066.P6229681882632139583

`A014123(n)*A033999(n)`
-/

namespace A014066.P6229681882632139583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014123 n * A033999 n

end

end A014066.P6229681882632139583

/-!
# A014067: Inverse of 58th cyclotomic polynomial.

The programs for A014067, there is no canonical definition to state claims against.
-/

/-! ## A014067.P16036022768022023933

`(-1)^n*A014038(n)`
-/

namespace A014067.P16036022768022023933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A014038 n

end

end A014067.P16036022768022023933

/-!
# A014068: a(n) = binomial(n*(n+1)/2, n).

The programs for A014068, the canonical program `A014068.P13171358390880219621` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014068 has offset 0).

The definition of A014068 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `C(n*(n+1)/2, n)` (program `A014068.P13171358390880219621`, by `A014068.P13171358390880219621.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014068.P17149564106774240238

`C(C(n+1, 2), n)`
-/

namespace A014068.P17149564106774240238
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Nat.choose (n + 1) 2) n

end

end A014068.P17149564106774240238

namespace A014068

/-- `C(C(n+1, 2), n)` -/
def P17149564106774240238.Spec : Prop :=
  ∀ n, (P17149564106774240238.a n : ℤ) = A014068 n

end A014068

/-! ## A014068.P13171358390880219621

`C(n*(n+1)/2, n)`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A014068

/-- `C(n*(n+1)/2, n)` -/
def P13171358390880219621.Spec : Prop :=
  ∀ n, (P13171358390880219621.a n : ℤ) = A014068 n

theorem P13171358390880219621.correct : P13171358390880219621.Spec := by
  intro n
  simp only [A014068]

end A014068

/-! ## A014068.P9070554383013191378

`A107862(∑[n])`
-/

namespace A014068.P9070554383013191378
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107862 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A014068.P9070554383013191378

namespace A014068

/-- `A107862(∑[n])` -/
def P9070554383013191378.Spec : Prop :=
  ∀ n, P9070554383013191378.a n = A014068 n

end A014068

/-! ## A014068.P16264960431262182753

`A180272(∑[n])`
-/

namespace A014068.P16264960431262182753
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180272 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A014068.P16264960431262182753

namespace A014068

/-- `A180272(∑[n])` -/
def P16264960431262182753.Spec : Prop :=
  ∀ n, P16264960431262182753.a n = A014068 n

end A014068

/-! ## A014068.P3261977165069420876

`record[A107862(n)+A049581(n)]-n`
-/

namespace A014068.P3261977165069420876
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107862 n + A049581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - (n : ℤ)

end

end A014068.P3261977165069420876

namespace A014068

/-- `record[A107862(n)+A049581(n)]-n` -/
def P3261977165069420876.Spec : Prop :=
  ∀ n, P3261977165069420876.a n = A014068 n

end A014068

/-! ## A014068.P3342736085455975236

`A189831(n+1)+A000272(n+1)`
-/

namespace A014068.P3342736085455975236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189831 (n + 1) + A000272 (n + 1)

end

end A014068.P3342736085455975236

namespace A014068

/-- `A189831(n+1)+A000272(n+1)` -/
def P3342736085455975236.Spec : Prop :=
  ∀ n, P3342736085455975236.a n = A014068 n

end A014068

/-! ## A014068.P143925698888163668

`C(n²-C(n, 2), n)`
-/

namespace A014068.P143925698888163668
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ((n ^ 2 : ℤ) - (Nat.choose n 2 : ℤ)).toNat n

end

end A014068.P143925698888163668

namespace A014068

/-- `C(n²-C(n, 2), n)` -/
def P143925698888163668.Spec : Prop :=
  ∀ n, (P143925698888163668.a n : ℤ) = A014068 n

end A014068

/-! ## A014068.P15870260400043728795

`A176566(∑[n]+n)`
-/

namespace A014068.P15870260400043728795
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176566 (∑ j ∈ Finset.range (n + 1), f1 j + n)

end

end A014068.P15870260400043728795

namespace A014068

/-- `A176566(∑[n]+n)` -/
def P15870260400043728795.Spec : Prop :=
  ∀ n, P15870260400043728795.a n = A014068 n

end A014068

/-!
# A014069: Inverse of 60th cyclotomic polynomial.

The programs for A014069, there is no canonical definition to state claims against.
-/

/-! ## A014069.P8522285889307172475

`A014093(A047337(n+1))`
-/

namespace A014069.P8522285889307172475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014093 (A047337 (n + 1)).toNat

end

end A014069.P8522285889307172475

/-!
# A014070: a(n) = binomial(2^n, n).

The programs for A014070, the canonical program `A014070.P14941075198158148012` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014070 has offset 0).

The definition of A014070 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `C(2^n, n)` (program `A014070.P14941075198158148012`, by `A014070.P14941075198158148012.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014070.P14941075198158148012

`C(2^n, n)`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A014070

/-- `C(2^n, n)` -/
def P14941075198158148012.Spec : Prop :=
  ∀ n, (P14941075198158148012.a n : ℤ) = A014070 n

theorem P14941075198158148012.correct : P14941075198158148012.Spec := by
  intro n
  simp only [A014070]

end A014070

/-! ## A014070.P8859082846650664496

`A136501(∑[4*n])`
-/

namespace A014070.P8859082846650664496
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136501 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A014070.P8859082846650664496

namespace A014070

/-- `A136501(∑[4*n])` -/
def P8859082846650664496.Spec : Prop :=
  ∀ n, P8859082846650664496.a n = A014070 n

end A014070

/-! ## A014070.P15538993199464087163

`record[C(A059268(n), col(n))]`
-/

namespace A014070.P15538993199464087163
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A059268 n).toNat (SequenceMachineLib.triCol n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A014070.P15538993199464087163

namespace A014070

/-- `record[C(A059268(n), col(n))]` -/
def P15538993199464087163.Spec : Prop :=
  ∀ n, (P15538993199464087163.a n : ℤ) = A014070 n

end A014070

/-! ## A014070.P10523954565729095384

`A136462(∑[n+2]-1)`
-/

namespace A014070.P10523954565729095384
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136462 (∑ j ∈ Finset.range (n + 1), f1 j - 1)

end

end A014070.P10523954565729095384

namespace A014070

/-- `A136462(∑[n+2]-1)` -/
def P10523954565729095384.Spec : Prop :=
  ∀ n, P10523954565729095384.a n = A014070 n

end A014070

/-! ## A014070.P700303969241062542

`A370819(A000051(n))`
-/

namespace A014070.P700303969241062542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370819 (A000051 n).toNat

end

end A014070.P700303969241062542

namespace A014070

/-- `A370819(A000051(n))` -/
def P700303969241062542.Spec : Prop :=
  ∀ n, P700303969241062542.a n = A014070 n

end A014070

/-!
# A014071: Inverse of 62nd cyclotomic polynomial.

The programs for A014071, there is no canonical definition to state claims against.
-/

/-! ## A014071.P8598445928249035590

`A014040(n)*A033999(n)`
-/

namespace A014071.P8598445928249035590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014040 n * A033999 n

end

end A014071.P8598445928249035590

/-!
# A014072: Inverse of 63rd cyclotomic polynomial.

The programs for A014072, there is no canonical definition to state claims against.
-/

/-! ## A014072.P10287844949600997053

`(-1)^n*A014135(n)`
-/

namespace A014072.P10287844949600997053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A014135 n

end

end A014072.P10287844949600997053

/-!
# A014073: Number of vectors abcdefg with a,b,... >= 0, a+...+g=n, a>={b,...g}.

The programs for A014073, there is no canonical definition to state claims against.
-/

/-! ## A014073.P15591138001909130554

`A156041(A167487(n+4))`
-/

namespace A014073.P15591138001909130554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156041 (A167487 (n + 4)).toNat

end

end A014073.P15591138001909130554

/-!
# A014074: Inverse of 65th cyclotomic polynomial.

The programs for A014074, there is no canonical definition to state claims against.
-/

/-! ## A014074.P9003162915847361976

`A014139(n)*A033999(n)`
-/

namespace A014074.P9003162915847361976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014139 n * A033999 n

end

end A014074.P9003162915847361976

/-!
# A014075: Inverse of 66th cyclotomic polynomial.

The programs for A014075, the canonical program `A014075.P12065698396964180449` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014075 has offset 0).

The definition of A014075 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A014075.P12065698396964180449

`A014042(n)*A033999(n)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A014075

/-- `A014042(n)*A033999(n)` -/
def P12065698396964180449.Spec : Prop :=
  ∀ n, P12065698396964180449.a n = A014075 n

theorem P12065698396964180449.correct : P12065698396964180449.Spec := by
  intro n
  simp only [A014075]

end A014075

/-!
# A014076: Odd nonprimes.

The programs for A014076, the canonical program `A014076.P11944548580381270581` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014076 has offset 1).

The definition of A014076 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A014076.P6671338744043782968

`comp[∪[2*n, p?[2*n+1]]]`
-/

namespace A014076.P6671338744043782968
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f4 (SequenceMachineLib.nth (fun j => (f4 j).Prime) n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = x) ∨ ∃ j, f3 j = x) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A014076.P6671338744043782968

namespace A014076

/-- `comp[∪[2*n, p?[2*n+1]]]` -/
def P6671338744043782968.Spec : Prop :=
  ∀ n, (P6671338744043782968.a n : ℤ) = A014076 (n + 1)

end A014076

/-! ## A014076.P11944548580381270581

`eq[0, A370482(n)]`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A014076

/-- `eq[0, A370482(n)]` -/
def P11944548580381270581.Spec : Prop :=
  ∀ n, (P11944548580381270581.a n : ℤ) = A014076 (n + 1)

theorem P11944548580381270581.correct : P11944548580381270581.Spec := by
  intro n
  simp only [A014076, Nat.add_sub_cancel]

end A014076

/-! ## A014076.P5495970035533882824

`sqrt(A062532(1+n))`
-/

namespace A014076.P5495970035533882824
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A062532 (1 + n) : ℝ)

end

end A014076.P5495970035533882824

namespace A014076

/-- `sqrt(A062532(1+n))` -/
def P5495970035533882824.Spec : Prop :=
  ∀ n, P5495970035533882824.a n = (A014076 (n + 1) : ℝ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5495970035533882824.correct : P5495970035533882824.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014076] [A014076.P5495970035533882824.a, A014076.P11944548580381270581.f1, A014076.P11944548580381270581.f2, A014076.P11944548580381270581.a] [A062532, A062532.P17785931247852482798.a, A370482, A370482.P16791367345826463561.f1, A370482.P16791367345826463561.a]

end A014076

/-! ## A014076.P10547455872264787667

`record[A171435(7+n)]`
-/

namespace A014076.P10547455872264787667
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171435 (7 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A014076.P10547455872264787667

namespace A014076

/-- `record[A171435(7+n)]` -/
def P10547455872264787667.Spec : Prop :=
  ∀ n, P10547455872264787667.a n = A014076 (n + 1)

end A014076

/-! ## A014076.P6450122487547448081

`eq[gcd(2, n), A292438(n)]`
-/

namespace A014076.P6450122487547448081
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 2 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292438 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A014076.P6450122487547448081

namespace A014076

/-- `eq[gcd(2, n), A292438(n)]` -/
def P6450122487547448081.Spec : Prop :=
  ∀ n, (P6450122487547448081.a n : ℤ) = A014076 (n + 1)

end A014076

/-! ## A014076.P4180190228847757690

`2*A047845(n+1)+1`
-/

namespace A014076.P4180190228847757690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A047845 (n + 1) + 1

end

end A014076.P4180190228847757690

namespace A014076

/-- `2*A047845(n+1)+1` -/
def P4180190228847757690.Spec : Prop :=
  ∀ n, P4180190228847757690.a n = A014076 (n + 1)

end A014076

/-! ## A014076.P16293572649176611232

`2*A104275(n+1)-1`
-/

namespace A014076.P16293572649176611232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A104275 (n + 1) - 1

end

end A014076.P16293572649176611232

namespace A014076

/-- `2*A104275(n+1)-1` -/
def P16293572649176611232.Spec : Prop :=
  ∀ n, P16293572649176611232.a n = A014076 (n + 1)

end A014076

/-! ## A014076.P6395220990498154824

`2*A153043(n+1)-3`
-/

namespace A014076.P6395220990498154824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A153043 (n + 1) - 3

end

end A014076.P6395220990498154824

namespace A014076

/-- `2*A153043(n+1)-3` -/
def P6395220990498154824.Spec : Prop :=
  ∀ n, P6395220990498154824.a n = A014076 (n + 1)

end A014076

/-! ## A014076.P2938154559482685229

`A067970(n)+a(n-1)` with `a(0)=1`
-/

namespace A014076.P2938154559482685229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A067970 n + a (n - 1)

end

end A014076.P2938154559482685229

namespace A014076

/-- `A067970(n)+a(n-1)` -/
def P2938154559482685229.Spec : Prop :=
  ∀ n, P2938154559482685229.a n = A014076 (n + 1)

end A014076

/-! ## A014076.P13733172199263027677

`filter[2*n+1, A005171(#)]`
-/

namespace A014076.P13733172199263027677
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j) = 1) n)

end

end A014076.P13733172199263027677

namespace A014076

/-- `filter[2*n+1, A005171(#)]` -/
def P13733172199263027677.Spec : Prop :=
  ∀ n, (P13733172199263027677.a n : ℤ) = A014076 (n + 1)

end A014076

/-! ## A014076.P8466019745841572990

`filter[2*n+1, A292438(#)]`
-/

namespace A014076.P8466019745841572990
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A292438 (f1 j) = 1) n)

end

end A014076.P8466019745841572990

namespace A014076

/-- `filter[2*n+1, A292438(#)]` -/
def P8466019745841572990.Spec : Prop :=
  ∀ n, (P8466019745841572990.a n : ℤ) = A014076 (n + 1)

end A014076

/-! ## A014076.P6244927503499343188

`A163506(n+1)/Δ[n²]`
-/

namespace A014076.P6244927503499343188
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A163506 (n + 1) : ℚ) / ((f1 (n + 1) : ℤ) - (f1 n : ℤ) : ℚ)

end

end A014076.P6244927503499343188

namespace A014076

/-- `A163506(n+1)/Δ[n²]` -/
def P6244927503499343188.Spec : Prop :=
  ∀ n, P6244927503499343188.a n = (A014076 (n + 1) : ℚ)

end A014076

/-! ## A014076.P7895552545231485362

`2*comp[A005097(n+1)]+1`
-/

namespace A014076.P7895552545231485362
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005097 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A014076.P7895552545231485362

namespace A014076

/-- `2*comp[A005097(n+1)]+1` -/
def P7895552545231485362.Spec : Prop :=
  ∀ n, (P7895552545231485362.a n : ℤ) = A014076 (n + 1)

end A014076

/-! ## A014076.P4006561968334734147

`a(n-1)+2*A196274(n)` with `a(0)=1`
-/

namespace A014076.P4006561968334734147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + 2 * A196274 n

end

end A014076.P4006561968334734147

namespace A014076

/-- `a(n-1)+2*A196274(n)` -/
def P4006561968334734147.Spec : Prop :=
  ∀ n, P4006561968334734147.a n = A014076 (n + 1)

end A014076

/-! ## A014076.P15155550523601256494

`2*lt[A010051(2*n+1), 1]+1`
-/

namespace A014076.P15155550523601256494
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (2 * n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A014076.P15155550523601256494

namespace A014076

/-- `2*lt[A010051(2*n+1), 1]+1` -/
def P15155550523601256494.Spec : Prop :=
  ∀ n, (P15155550523601256494.a n : ℤ) = A014076 (n + 1)

end A014076

/-! ## A014076.P11583411640249653476

`2*lt[A006530(2*n+1), n+2]+1`
-/

namespace A014076.P11583411640249653476
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (2 * n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A014076.P11583411640249653476

namespace A014076

/-- `2*lt[A006530(2*n+1), n+2]+1` -/
def P11583411640249653476.Spec : Prop :=
  ∀ n, (P11583411640249653476.a n : ℤ) = A014076 (n + 1)

end A014076

/-! ## A014076.P5091211206644643096

`2*lt[A020639(2*n+1), n+2]+1`
-/

namespace A014076.P5091211206644643096
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (2 * n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A014076.P5091211206644643096

namespace A014076

/-- `2*lt[A020639(2*n+1), n+2]+1` -/
def P5091211206644643096.Spec : Prop :=
  ∀ n, (P5091211206644643096.a n : ℤ) = A014076 (n + 1)

end A014076

/-! ## A014076.P9296197206392285988

`sqrt(record[(2*n+1)^(2%A000005(2*n+1))])`
-/

namespace A014076.P9296197206392285988
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * n + 1 : ℚ) ^ (Int.tmod 2 (A000005 (2 * n + 1)) : ℤ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℝ)

end

end A014076.P9296197206392285988

namespace A014076

/-- `sqrt(record[(2*n+1)^(2%A000005(2*n+1))])` -/
def P9296197206392285988.Spec : Prop :=
  ∀ n, P9296197206392285988.a n = (A014076 (n + 1) : ℝ)

end A014076

/-! ## A014076.P16770741135362814103

`eq[A292438(n), A328578(n)]`
-/

namespace A014076.P16770741135362814103
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292438 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328578 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A014076.P16770741135362814103

namespace A014076

/-- `eq[A292438(n), A328578(n)]` -/
def P16770741135362814103.Spec : Prop :=
  ∀ n, (P16770741135362814103.a n : ℤ) = A014076 (n + 1)

end A014076

/-! ## A014076.P15314568039806732915

`∪[A005904(n), A071904(n+1)]`
-/

namespace A014076.P15314568039806732915
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005904 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071904 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A014076.P15314568039806732915

namespace A014076

/-- `∪[A005904(n), A071904(n+1)]` -/
def P15314568039806732915.Spec : Prop :=
  ∀ n, (P15314568039806732915.a n : ℤ) = A014076 (n + 1)

end A014076

/-!
# A014077: Norm of fundamental unit of real quadratic field with discriminant A003658(n), n >= 2.

The programs for A014077, there is no canonical definition to state claims against.
-/

/-! ## A014077.P2794406157372019815

`A068717(A306300(2+n))`
-/

namespace A014077.P2794406157372019815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068717 (A306300 (2 + n)).toNat

end

end A014077.P2794406157372019815

/-! ## A014077.P15453327562865281636

`A009102(A003646(n+2)/A003652(n+2))`
-/

namespace A014077.P15453327562865281636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009102 (SequenceMachineLib.roundAway ((A003646 (n + 2) : ℚ) / (A003652 (n + 2) : ℚ))).toNat

end

end A014077.P15453327562865281636

/-! ## A014077.P584973799168213770

`A014607(A003646(n+2)/A003652(n+2))`
-/

namespace A014077.P584973799168213770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014607 (SequenceMachineLib.roundAway ((A003646 (n + 2) : ℚ) / (A003652 (n + 2) : ℚ))).toNat

end

end A014077.P584973799168213770

/-! ## A014077.P12482071653130514616

`A015643(A003646(n+2)/A003652(n+2))`
-/

namespace A014077.P12482071653130514616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015643 (SequenceMachineLib.roundAway ((A003646 (n + 2) : ℚ) / (A003652 (n + 2) : ℚ))).toNat

end

end A014077.P12482071653130514616

/-! ## A014077.P8748357091063117198

`A021010(A003646(n+2)/A003652(n+2))`
-/

namespace A014077.P8748357091063117198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021010 (SequenceMachineLib.roundAway ((A003646 (n + 2) : ℚ) / (A003652 (n + 2) : ℚ))).toNat

end

end A014077.P8748357091063117198

/-! ## A014077.P10390333418700341412

`A033999(A003646(n+2)/A003652(n+2))`
-/

namespace A014077.P10390333418700341412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 (SequenceMachineLib.roundAway ((A003646 (n + 2) : ℚ) / (A003652 (n + 2) : ℚ))).toNat

end

end A014077.P10390333418700341412

/-! ## A014077.P6611692253589127409

`A051951(A003646(n+2)/A003652(n+2))`
-/

namespace A014077.P6611692253589127409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051951 (SequenceMachineLib.roundAway ((A003646 (n + 2) : ℚ) / (A003652 (n + 2) : ℚ))).toNat

end

end A014077.P6611692253589127409

/-! ## A014077.P4306671547704234287

`A097807(A003646(n+2)/A003652(n+2))`
-/

namespace A014077.P4306671547704234287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097807 (SequenceMachineLib.roundAway ((A003646 (n + 2) : ℚ) / (A003652 (n + 2) : ℚ))).toNat

end

end A014077.P4306671547704234287

/-! ## A014077.P7658881930468622598

`A103452(A003646(n+2)/A003652(n+2))`
-/

namespace A014077.P7658881930468622598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103452 (SequenceMachineLib.roundAway ((A003646 (n + 2) : ℚ) / (A003652 (n + 2) : ℚ))).toNat

end

end A014077.P7658881930468622598

/-! ## A014077.P5857301137774857831

`-A008683(A003646(n+2)/A003652(n+2))`
-/

namespace A014077.P5857301137774857831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A008683 (SequenceMachineLib.roundAway ((A003646 (n + 2) : ℚ) / (A003652 (n + 2) : ℚ))).toNat

end

end A014077.P5857301137774857831

/-! ## A014077.P3599556647378392218

`A008683(2/A003646(n+2)*A003652(n+2))`
-/

namespace A014077.P3599556647378392218
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (SequenceMachineLib.roundAway (2 / (A003646 (n + 2) : ℚ) * (A003652 (n + 2) : ℚ))).toNat

end

end A014077.P3599556647378392218

/-!
# A014078: Inverse of 69th cyclotomic polynomial.

The programs for A014078, there is no canonical definition to state claims against.
-/

/-! ## A014078.P178053672891787977

`A014147(n)*A033999(n)`
-/

namespace A014078.P178053672891787977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014147 n * A033999 n

end

end A014078.P178053672891787977

/-!
# A014079: Inverse of 70th cyclotomic polynomial.

The programs for A014079, the canonical program `A014079.P11224232476884473301` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014079 has offset 0).

The definition of A014079 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A014079.P11224232476884473301

`A014044(n)*A033999(n)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A014079

/-- `A014044(n)*A033999(n)` -/
def P11224232476884473301.Spec : Prop :=
  ∀ n, P11224232476884473301.a n = A014079 n

theorem P11224232476884473301.correct : P11224232476884473301.Spec := by
  intro n
  simp only [A014079]

end A014079

/-!
# A014081: a(n) is the number of occurrences of '11' in the binary expansion of n.

The programs for A014081, the canonical program `A014081.P14878370479040452879` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014081 has offset 0).

The definition of A014081 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A014081.P14878370479040452879

`A000120(n)-A069010(n)`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A014081

/-- `A000120(n)-A069010(n)` -/
def P14878370479040452879.Spec : Prop :=
  ∀ n, P14878370479040452879.a n = A014081 n

theorem P14878370479040452879.correct : P14878370479040452879.Spec := by
  intro n
  simp only [A014081]

end A014081

/-! ## A014081.P4285005536628252741

`char[xor(7, 4*n)]+a(floor(n/2))` with `a(0)=0`
-/

namespace A014081.P4285005536628252741
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 7 (4 * n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  (if ∃ j, f1 j = n then 1 else 0) + a ⌊(n : ℚ) / 2⌋.toNat

end

end A014081.P4285005536628252741

namespace A014081

/-- `char[xor(7, 4*n)]+a(floor(n/2))` -/
def P4285005536628252741.Spec : Prop :=
  ∀ n, (P4285005536628252741.a n : ℤ) = A014081 n

end A014081

/-! ## A014081.P7052431494281410728

`log2(A245195(n))`
-/

namespace A014081.P7052431494281410728
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A245195 n : ℝ)

end

end A014081.P7052431494281410728

namespace A014081

/-- `log2(A245195(n))` -/
def P7052431494281410728.Spec : Prop :=
  ∀ n, P7052431494281410728.a n = (A014081 n : ℝ)

end A014081

/-! ## A014081.P17893383786518376548

`∑[A245194(n)]`
-/

namespace A014081.P17893383786518376548
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245194 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014081.P17893383786518376548

namespace A014081

/-- `∑[A245194(n)]` -/
def P17893383786518376548.Spec : Prop :=
  ∀ n, P17893383786518376548.a n = A014081 n

end A014081

/-! ## A014081.P5808157562040651807

`val(A400869(n), 2)`
-/

namespace A014081.P5808157562040651807
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A400869 n).toNat 2

end

end A014081.P5808157562040651807

namespace A014081

/-- `val(A400869(n), 2)` -/
def P5808157562040651807.Spec : Prop :=
  ∀ n, (P5808157562040651807.a n : ℤ) = A014081 n

end A014081

/-! ## A014081.P12657384753310436276

`val(A078828(n), 3)`
-/

namespace A014081.P12657384753310436276
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A078828 n).toNat 3

end

end A014081.P12657384753310436276

namespace A014081

/-- `val(A078828(n), 3)` -/
def P12657384753310436276.Spec : Prop :=
  ∀ n, (P12657384753310436276.a n : ℤ) = A014081 n

end A014081

/-! ## A014081.P6057462287232351152

`A000120(and(n, 2*n))`
-/

namespace A014081.P6057462287232351152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (Nat.land n (2 * n))

end

end A014081.P6057462287232351152

namespace A014081

/-- `A000120(and(n, 2*n))` -/
def P6057462287232351152.Spec : Prop :=
  ∀ n, P6057462287232351152.a n = A014081 n

end A014081

/-! ## A014081.P12790118021685669519

`A048881(and(n, 2*n))`
-/

namespace A014081.P12790118021685669519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048881 (Nat.land n (2 * n))

end

end A014081.P12790118021685669519

namespace A014081

/-- `A048881(and(n, 2*n))` -/
def P12790118021685669519.Spec : Prop :=
  ∀ n, P12790118021685669519.a n = A014081 n

end A014081

/-! ## A014081.P62736599027067947

`∑{e}[A278222(n), #-1]`
-/

namespace A014081.P62736599027067947
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278222 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, ((Nat.factorization (f1 n).natAbs p : ℤ) - 1)

end

end A014081.P62736599027067947

namespace A014081

/-- `∑{e}[A278222(n), #-1]` -/
def P62736599027067947.Spec : Prop :=
  ∀ n, P62736599027067947.a n = A014081 n

end A014081

/-! ## A014081.P2774054198240231484

`log2(A001316(and(n, 2*n)))`
-/

namespace A014081.P2774054198240231484
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A001316 (Nat.land n (2 * n)) : ℝ)

end

end A014081.P2774054198240231484

namespace A014081

/-- `log2(A001316(and(n, 2*n)))` -/
def P2774054198240231484.Spec : Prop :=
  ∀ n, P2774054198240231484.a n = (A014081 n : ℝ)

end A014081

/-! ## A014081.P11578836837473588441

`A092339(A090078(n))`
-/

namespace A014081.P11578836837473588441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092339 (A090078 n).toNat

end

end A014081.P11578836837473588441

namespace A014081

/-- `A092339(A090078(n))` -/
def P11578836837473588441.Spec : Prop :=
  ∀ n, P11578836837473588441.a n = A014081 n

end A014081

/-! ## A014081.P1346723394488076765

`A004718(A245195(n)-1)`
-/

namespace A014081.P1346723394488076765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004718 (A245195 n - 1).toNat

end

end A014081.P1346723394488076765

namespace A014081

/-- `A004718(A245195(n)-1)` -/
def P1346723394488076765.Spec : Prop :=
  ∀ n, P1346723394488076765.a n = A014081 n

end A014081

/-! ## A014081.P13131921769035041154

`A046660(2*A245195(n))`
-/

namespace A014081.P13131921769035041154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046660 (2 * A245195 n).toNat

end

end A014081.P13131921769035041154

namespace A014081

/-- `A046660(2*A245195(n))` -/
def P13131921769035041154.Spec : Prop :=
  ∀ n, P13131921769035041154.a n = A014081 n

end A014081

/-! ## A014081.P6375799286544919361

`A056973(2*A245195(n))`
-/

namespace A014081.P6375799286544919361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056973 (2 * A245195 n).toNat

end

end A014081.P6375799286544919361

namespace A014081

/-- `A056973(2*A245195(n))` -/
def P6375799286544919361.Spec : Prop :=
  ∀ n, P6375799286544919361.a n = A014081 n

end A014081

/-! ## A014081.P11424800989305719050

`A092339(n)-A107782(n)`
-/

namespace A014081.P11424800989305719050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092339 n - A107782 n

end

end A014081.P11424800989305719050

namespace A014081

/-- `A092339(n)-A107782(n)` -/
def P11424800989305719050.Spec : Prop :=
  ∀ n, P11424800989305719050.a n = A014081 n

end A014081

/-! ## A014081.P12252124280421385630

`A239904(n)-A011371(n)`
-/

namespace A014081.P12252124280421385630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239904 n - A011371 n

end

end A014081.P12252124280421385630

namespace A014081

/-- `A239904(n)-A011371(n)` -/
def P12252124280421385630.Spec : Prop :=
  ∀ n, P12252124280421385630.a n = A014081 n

/-- Found by the tactic `unfold_references`. -/
theorem P12252124280421385630.correct : P12252124280421385630.Spec := by
  intro n
  simp only [A014081, Nat.add_sub_cancel, A014081.P12252124280421385630.a, A014081.P14878370479040452879.a, A000120, A000120.P2816527436160941581.a, A011371, A011371.P12398255777927387864.a, A069010, A069010.P14932719103722593844.a, A239904, A239904.P1769615034918524656.a, A005187, A005187.P3874015513960485494.a, A005811, A005811.P8696411420205566785.a, A003188, A003188.P10544524695508875182.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A014081

/-! ## A014081.P16775412681133013042

`val(A333219(2*n+1), 2)`
-/

namespace A014081.P16775412681133013042
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A333219 (2 * n + 1)).toNat 2

end

end A014081.P16775412681133013042

namespace A014081

/-- `val(A333219(2*n+1), 2)` -/
def P16775412681133013042.Spec : Prop :=
  ∀ n, (P16775412681133013042.a n : ℤ) = A014081 n

end A014081

/-! ## A014081.P5711809390012290486

`val(A358506(2*n+1), 2)`
-/

namespace A014081.P5711809390012290486
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A358506 (2 * n + 1)).toNat 2

end

end A014081.P5711809390012290486

namespace A014081

/-- `val(A358506(2*n+1), 2)` -/
def P5711809390012290486.Spec : Prop :=
  ∀ n, (P5711809390012290486.a n : ℤ) = A014081 n

end A014081

/-! ## A014081.P4124111453088602244

`val(A245195(2*n), 2)`
-/

namespace A014081.P4124111453088602244
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A245195 (2 * n)).toNat 2

end

end A014081.P4124111453088602244

namespace A014081

/-- `val(A245195(2*n), 2)` -/
def P4124111453088602244.Spec : Prop :=
  ∀ n, (P4124111453088602244.a n : ℤ) = A014081 n

end A014081

/-! ## A014081.P9588876161244260602

`A000120(n)-A033264(2*n)`
-/

namespace A014081.P9588876161244260602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 n - A033264 (2 * n)

end

end A014081.P9588876161244260602

namespace A014081

/-- `A000120(n)-A033264(2*n)` -/
def P9588876161244260602.Spec : Prop :=
  ∀ n, P9588876161244260602.a n = A014081 n

end A014081

/-!
# A014082: Number of occurrences of '111' in binary expansion of n.

The programs for A014082, the canonical program `A014082.P16446960074050354385` is in `Seq.B005.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014082 has offset 0).

The definition of A014082 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A014082.P446312536631086442

`val(A078828(n), 7)`
-/

namespace A014082.P446312536631086442
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A078828 n).toNat 7

end

end A014082.P446312536631086442

namespace A014082

/-- `val(A078828(n), 7)` -/
def P446312536631086442.Spec : Prop :=
  ∀ n, (P446312536631086442.a n : ℤ) = A014082 n

end A014082

/-! ## A014082.P16446960074050354385

`A014081(and(n, 2*n))`

The canonical program, it is in `Seq.B005.C000`.
-/

namespace A014082

/-- `A014081(and(n, 2*n))` -/
def P16446960074050354385.Spec : Prop :=
  ∀ n, P16446960074050354385.a n = A014082 n

theorem P16446960074050354385.correct : P16446960074050354385.Spec := by
  intro n
  simp only [A014082]

end A014082

/-! ## A014082.P2341876057570020730

`A000120(and(n, 2*and(n, 2*n)))`
-/

namespace A014082.P2341876057570020730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (Nat.land n (2 * Nat.land n (2 * n)))

end

end A014082.P2341876057570020730

namespace A014082

/-- `A000120(and(n, 2*and(n, 2*n)))` -/
def P2341876057570020730.Spec : Prop :=
  ∀ n, P2341876057570020730.a n = A014082 n

end A014082

/-! ## A014082.P5683273315574086115

`A107782(A385887(n))`
-/

namespace A014082.P5683273315574086115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107782 (A385887 n).toNat

end

end A014082.P5683273315574086115

namespace A014082

/-- `A107782(A385887(n))` -/
def P5683273315574086115.Spec : Prop :=
  ∀ n, P5683273315574086115.a n = A014082 n

end A014082

/-! ## A014082.P422703862633591464

`A056974(A010078(n+1))`
-/

namespace A014082.P422703862633591464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056974 (A010078 (n + 1)).toNat

end

end A014082.P422703862633591464

namespace A014082

/-- `A056974(A010078(n+1))` -/
def P422703862633591464.Spec : Prop :=
  ∀ n, P422703862633591464.a n = A014082 n

end A014082

/-! ## A014082.P1743670835582075442

`A239904(n)-A239906(n)`
-/

namespace A014082.P1743670835582075442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239904 n - A239906 n

end

end A014082.P1743670835582075442

namespace A014082

/-- `A239904(n)-A239906(n)` -/
def P1743670835582075442.Spec : Prop :=
  ∀ n, P1743670835582075442.a n = A014082 n

/-- Found by the tactic `unfold_references`. -/
theorem P1743670835582075442.correct : P1743670835582075442.Spec := by
  intro n
  simp only [A014082, Nat.add_sub_cancel, A014082.P1743670835582075442.a, A014082.P16446960074050354385.a, A014081, A014081.P14878370479040452879.a, A239904, A239904.P1769615034918524656.a, A239906, A239906.P4184436720645207913.a, A000120, A000120.P2816527436160941581.a, A069010, A069010.P14932719103722593844.a, A005187, A005187.P3874015513960485494.a, A005811, A005811.P8696411420205566785.a, A003188, A003188.P10544524695508875182.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A014082

/-! ## A014082.P8073643849383065863

`A037846(A255458(n))`
-/

namespace A014082.P8073643849383065863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037846 (A255458 n).toNat

end

end A014082.P8073643849383065863

namespace A014082

/-- `A037846(A255458(n))` -/
def P8073643849383065863.Spec : Prop :=
  ∀ n, P8073643849383065863.a n = A014082 n

end A014082

/-! ## A014082.P5560327942183383787

`A106799(A278159(n))`
-/

namespace A014082.P5560327942183383787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106799 (A278159 n).toNat

end

end A014082.P5560327942183383787

namespace A014082

/-- `A106799(A278159(n))` -/
def P5560327942183383787.Spec : Prop :=
  ∀ n, P5560327942183383787.a n = A014082 n

end A014082

/-! ## A014082.P18129778711826247475

`A248639(A246660(n))`
-/

namespace A014082.P18129778711826247475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248639 (A246660 n).toNat

end

end A014082.P18129778711826247475

namespace A014082

/-- `A248639(A246660(n))` -/
def P18129778711826247475.Spec : Prop :=
  ∀ n, P18129778711826247475.a n = A014082 n

end A014082

/-! ## A014082.P16955692578911780958

`A002223(n+1)%A329720(n)`
-/

namespace A014082.P16955692578911780958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A002223 (n + 1)) (A329720 n)

end

end A014082.P16955692578911780958

namespace A014082

/-- `A002223(n+1)%A329720(n)` -/
def P16955692578911780958.Spec : Prop :=
  ∀ n, P16955692578911780958.a n = A014082 n

end A014082

/-!
# A014083: Occurrences of '1111' in binary expansion of n.

The programs for A014083, the canonical program `A014083.P14491156369592575533` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014083 has offset 0).

The definition of A014083 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A014083.P14491156369592575533

`A014082(and(n, 2*n))`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A014083

/-- `A014082(and(n, 2*n))` -/
def P14491156369592575533.Spec : Prop :=
  ∀ n, P14491156369592575533.a n = A014083 n

theorem P14491156369592575533.correct : P14491156369592575533.Spec := by
  intro n
  simp only [A014083]

end A014083

/-! ## A014083.P14166182410520261259

`A014081(and(n, 4*n))`
-/

namespace A014083.P14166182410520261259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014081 (Nat.land n (4 * n))

end

end A014083.P14166182410520261259

namespace A014083

/-- `A014081(and(n, 4*n))` -/
def P14166182410520261259.Spec : Prop :=
  ∀ n, P14166182410520261259.a n = A014083 n

end A014083

/-! ## A014083.P11784786030401212600

`log2(A245195(and(n, 4*n)))`
-/

namespace A014083.P11784786030401212600
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A245195 (Nat.land n (4 * n)) : ℝ)

end

end A014083.P11784786030401212600

namespace A014083

/-- `log2(A245195(and(n, 4*n)))` -/
def P11784786030401212600.Spec : Prop :=
  ∀ n, P11784786030401212600.a n = (A014083 n : ℝ)

end A014083

/-! ## A014083.P12746112079880923768

`A342001(A003557(A003557(A003557(A005940(n+1)))))`
-/

namespace A014083.P12746112079880923768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342001 (A003557 (A003557 (A003557 (A005940 (n + 1)).toNat).toNat).toNat).toNat

end

end A014083.P12746112079880923768

namespace A014083

/-- `A342001(A003557(A003557(A003557(A005940(n+1)))))` -/
def P12746112079880923768.Spec : Prop :=
  ∀ n, P12746112079880923768.a n = A014083 n

end A014083

/-! ## A014083.P17146062433381692002

`A375358(n+1)%A329720(n)`
-/

namespace A014083.P17146062433381692002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A375358 (n + 1)) (A329720 n)

end

end A014083.P17146062433381692002

namespace A014083

/-- `A375358(n+1)%A329720(n)` -/
def P17146062433381692002.Spec : Prop :=
  ∀ n, P17146062433381692002.a n = A014083 n

end A014083

/-!
# A014084: Inverse of 75th cyclotomic polynomial.

The programs for A014084, there is no canonical definition to state claims against.
-/

/-! ## A014084.P8141228590586472432

`A014019(n)*A014159(n)`
-/

namespace A014084.P8141228590586472432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014019 n * A014159 n

end

end A014084.P8141228590586472432

/-!
# A014085: Number of primes between n^2 and (n+1)^2.

The programs for A014085, there is no canonical definition to state claims against.
-/

/-! ## A014085.P4755993435954851404

`Δ[n²]-A161182(n+1)`
-/

namespace A014085.P4755993435954851404
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - A161182 (n + 1)

end

end A014085.P4755993435954851404

/-! ## A014085.P10111421921993666873

`A000290(n+1)-(A161182(n+1)+A000290(n))`
-/

namespace A014085.P10111421921993666873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 (n + 1) - (A161182 (n + 1) + A000290 n)

end

end A014085.P10111421921993666873

/-! ## A014085.P15645782694205187125

`A263325(n+1)/A000203(n+1)-A038107(n)`
-/

namespace A014085.P15645782694205187125
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A263325 (n + 1) : ℚ) / (A000203 (n + 1) : ℚ) - (A038107 n : ℚ)

end

end A014085.P15645782694205187125

/-! ## A014085.P16548057841874159956

`Δ[A038107(n)]`
-/

namespace A014085.P16548057841874159956
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038107 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A014085.P16548057841874159956

/-! ## A014085.P14485511417447747265

`A038107(n+1)-A038107(n)`
-/

namespace A014085.P14485511417447747265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038107 (n + 1) - A038107 n

end

end A014085.P14485511417447747265

/-! ## A014085.P17675949923147909716

`Δ[A220506(A004277(n))]`
-/

namespace A014085.P17675949923147909716
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220506 (A004277 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A014085.P17675949923147909716

/-! ## A014085.P3218797499380179399

`Δ[A220506(A004275(n+1))]`
-/

namespace A014085.P3218797499380179399
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220506 (A004275 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A014085.P3218797499380179399

/-! ## A014085.P10065044885422413031

`A220492(2*n+1)+A220492(2*n)`
-/

namespace A014085.P10065044885422413031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220492 (2 * n + 1) + A220492 (2 * n)

end

end A014085.P10065044885422413031

/-! ## A014085.P11043656207710003024

`A220506(2*(n+1))-A220506(A004275(n+1))`
-/

namespace A014085.P11043656207710003024
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220506 (2 * (n + 1)) - A220506 (A004275 (n + 1)).toNat

end

end A014085.P11043656207710003024

/-! ## A014085.P15653233047972593981

`Δ[fp[A104103(n+1)]]`
-/

namespace A014085.P15653233047972593981
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104103 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A014085.P15653233047972593981

/-! ## A014085.P40387308702184069

`Δ[A289207(A132635(n))]`
-/

namespace A014085.P40387308702184069
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289207 (A132635 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A014085.P40387308702184069

/-! ## A014085.P7131178362785441865

`Δ[A000720(floor(sqrt(n^4+1)))]`
-/

namespace A014085.P7131178362785441865
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (Nat.sqrt (n ^ 4 + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A014085.P7131178362785441865

/-! ## A014085.P12751782918924608973

`Δ[A084360(A187873(n))]`
-/

namespace A014085.P12751782918924608973
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084360 (A187873 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A014085.P12751782918924608973

/-! ## A014085.P14838454858106038912

`A189025((n+1)²)`
-/

namespace A014085.P14838454858106038912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189025 ((n + 1) ^ 2)

end

end A014085.P14838454858106038912

/-! ## A014085.P16281840659188319162

`Δ[A036234((A000007(n)+n)²)]`
-/

namespace A014085.P16281840659188319162
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036234 ((A000007 n + (n : ℤ)) ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A014085.P16281840659188319162

/-! ## A014085.P221353771353787896

`Δ[A036234(A015689(n)+n²)]`
-/

namespace A014085.P221353771353787896
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036234 (A015689 n + (n ^ 2 : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A014085.P221353771353787896

/-!
# A014086: Inverse of 77th cyclotomic polynomial.

The programs for A014086, there is no canonical definition to state claims against.
-/

/-! ## A014086.P7614445302771462561

`A014163(n)*A033999(n)`
-/

namespace A014086.P7614445302771462561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014163 n * A033999 n

end

end A014086.P7614445302771462561

/-!
# A014087: Inverse of 78th cyclotomic polynomial.

The programs for A014087, there is no canonical definition to state claims against.
-/

/-! ## A014087.P9245953133978735955

`A014048(n)*A033999(n)`
-/

namespace A014087.P9245953133978735955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014048 n * A033999 n

end

end A014087.P9245953133978735955

/-!
# A014088: Minimal number of people to give a 50% probability of having at least n coincident birthdays in one year.

The programs for A014088, there is no canonical definition to state claims against.
-/

/-! ## A014088.P14563417715932668844

`A050255(n+1)+A037833(A005506(n))`
-/

namespace A014088.P14563417715932668844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050255 (n + 1) + A037833 (A005506 n).toNat

end

end A014088.P14563417715932668844

/-! ## A014088.P4947779322439907686

`A112765(A000142(n))+A050255(n+1)`
-/

namespace A014088.P4947779322439907686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112765 (A000142 n).toNat + A050255 (n + 1)

end

end A014088.P4947779322439907686

/-! ## A014088.P14857794502678079275

`A050255(n+1)+A046080(A290279(n))`
-/

namespace A014088.P14857794502678079275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050255 (n + 1) + A046080 (A290279 n).toNat

end

end A014088.P14857794502678079275

/-! ## A014088.P4847668582679109724

`A354820(A203576(n))+A050255(n+1)`
-/

namespace A014088.P4847668582679109724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354820 (A203576 n).toNat + A050255 (n + 1)

end

end A014088.P4847668582679109724

/-!
# A014089: Sum of a square and a prime.

The programs for A014089, there is no canonical definition to state claims against.
-/

/-! ## A014089.P10236712527069761921

`comp[A014090(n+1)-1]+1`
-/

namespace A014089.P10236712527069761921
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014090 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A014089.P10236712527069761921

/-! ## A014089.P6811314332141945830

`∪[A000040(n+1), A058654(n+1)]`
-/

namespace A014089.P6811314332141945830
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058654 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A014089.P6811314332141945830

/-! ## A014089.P10528964324883763643

`∪[A038618(n+1), A058654(n+1)]`
-/

namespace A014089.P10528964324883763643
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038618 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058654 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A014089.P10528964324883763643

/-! ## A014089.P5723384801480886913

`∪[A058654(n+1), A053813(n+1)]`
-/

namespace A014089.P5723384801480886913
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058654 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053813 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A014089.P5723384801480886913

/-! ## A014089.P6169733078392167218

`∪[A073770(n+1), A058654(n+1)]`
-/

namespace A014089.P6169733078392167218
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073770 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058654 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A014089.P6169733078392167218

/-! ## A014089.P8675637303217173478

`lt[0, A002471(n+1)]+1`
-/

namespace A014089.P8675637303217173478
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002471 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A014089.P8675637303217173478

/-! ## A014089.P3986196511697523226

`lt[0, A283183(1+n)]+1`
-/

namespace A014089.P3986196511697523226
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283183 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A014089.P3986196511697523226

/-! ## A014089.P11493177838145600735

`lt[1, A002471(A028310(n))+1]`
-/

namespace A014089.P11493177838145600735
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002471 (A028310 n).toNat + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A014089.P11493177838145600735

/-! ## A014089.P6868391511967578801

`record[2*A178334(A002471(n+2))+n]`
-/

namespace A014089.P6868391511967578801
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A178334 (A002471 (n + 2)).toNat + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A014089.P6868391511967578801

/-! ## A014089.P7682455735298616623

`eq[char[A014090(n+1)], A000007(n)]`
-/

namespace A014089.P7682455735298616623
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014090 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A014089.P7682455735298616623

/-! ## A014089.P14847577522774732751

`eq[char[A014090(n+1)], A000038(n)]`
-/

namespace A014089.P14847577522774732751
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014090 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A014089.P14847577522774732751

/-! ## A014089.P11083956087463301410

`eq[char[A014090(n+1)], A169585(n)]`
-/

namespace A014089.P11083956087463301410
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014090 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169585 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A014089.P11083956087463301410

/-! ## A014089.P11270660040268737722

`∪[A058654(n+1), A061303(n)]`
-/

namespace A014089.P11270660040268737722
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058654 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061303 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A014089.P11270660040268737722

/-! ## A014089.P15420600978362375427

`eq[char[A014090(n+1)], A266591(2*n+1)]`
-/

namespace A014089.P15420600978362375427
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014090 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266591 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A014089.P15420600978362375427

/-! ## A014089.P14135109867972362641

`∪[A058654(n+1), A100546(n)]`
-/

namespace A014089.P14135109867972362641
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058654 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100546 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A014089.P14135109867972362641

/-!
# A014090: Numbers that are not the sum of a square and a prime.

The programs for A014090, there is no canonical definition to state claims against.
-/

/-! ## A014090.P12518969488532157119

`filter[A064233(n+1), A005171(#)]`
-/

namespace A014090.P12518969488532157119
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064233 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A014090.P12518969488532157119

/-! ## A014090.P6432315873605871623

`filter[A064233(1+n), A292438(#)]`
-/

namespace A014090.P6432315873605871623
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064233 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A292438 (f1 j).toNat = 1) n)

end

end A014090.P6432315873605871623

/-! ## A014090.P13188167401617213783

`∩[A018252(n+1), A064233(n+1)]`
-/

namespace A014090.P13188167401617213783
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064233 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A014090.P13188167401617213783

/-! ## A014090.P16090316827522370800

`∩[A064233(n+1), A141468(n+1)]`
-/

namespace A014090.P16090316827522370800
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064233 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141468 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A014090.P16090316827522370800

/-! ## A014090.P16199338997540001330

`∩[A064233(n+1), A164276(n+1)]`
-/

namespace A014090.P16199338997540001330
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064233 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164276 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A014090.P16199338997540001330

/-! ## A014090.P1839122586989835878

`∩[A056653(n+1), A064233(n+1)]`
-/

namespace A014090.P1839122586989835878
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056653 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064233 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A014090.P1839122586989835878

/-! ## A014090.P16849402817239075194

`lt[A283183(n+1), 1]+1`
-/

namespace A014090.P16849402817239075194
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283183 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A014090.P16849402817239075194

/-! ## A014090.P4667973321657940447

`record[A191558(A064233(n+1))]`
-/

namespace A014090.P4667973321657940447
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191558 (A064233 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A014090.P4667973321657940447

/-! ## A014090.P16590062011388184210

`lt[n*A283183(A028310(n)), n]`
-/

namespace A014090.P16590062011388184210
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A283183 (A028310 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A014090.P16590062011388184210

/-! ## A014090.P10468618744323002866

`record[(n+1)*A000007(A002471(n+1))]`
-/

namespace A014090.P10468618744323002866
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A000007 (A002471 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A014090.P10468618744323002866

/-!
# A014091: Numbers that are the sum of 2 primes.

The programs for A014091, the canonical program `A014091.P3690439242101086948` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014091 has offset 1).

The definition of A014091 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A014091.P3690439242101086948

`A106092(1+n)+2`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A014091

/-- `A106092(1+n)+2` -/
def P3690439242101086948.Spec : Prop :=
  ∀ n, P3690439242101086948.a n = A014091 (n + 1)

theorem P3690439242101086948.correct : P3690439242101086948.Spec := by
  intro n
  simp only [A014091, Nat.add_sub_cancel]

end A014091

/-! ## A014091.P3976382262072880302

`comp[A007921(1+n)]+4`
-/

namespace A014091.P3976382262072880302
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007921 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 4

end

end A014091.P3976382262072880302

namespace A014091

/-- `comp[A007921(1+n)]+4` -/
def P3976382262072880302.Spec : Prop :=
  ∀ n, (P3976382262072880302.a n : ℤ) = A014091 (n + 1)

end A014091

/-! ## A014091.P13012152049140876536

`lt[xor(2, A107393(n)), 1]+2`
-/

namespace A014091.P13012152049140876536
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 2 (A107393 n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 2

end

end A014091.P13012152049140876536

namespace A014091

/-- `lt[xor(2, A107393(n)), 1]+2` -/
def P13012152049140876536.Spec : Prop :=
  ∀ n, (P13012152049140876536.a n : ℤ) = A014091 (n + 1)

end A014091

/-! ## A014091.P18201581049416066485

`∑[runs[A322809(1+n)]]+3`
-/

namespace A014091.P18201581049416066485
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322809 (1 + n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 3

end

end A014091.P18201581049416066485

namespace A014091

/-- `∑[runs[A322809(1+n)]]+3` -/
def P18201581049416066485.Spec : Prop :=
  ∀ n, (P18201581049416066485.a n : ℤ) = A014091 (n + 1)

end A014091

/-! ## A014091.P6428174595970621065

`comp[A014092(1+n)-1]+1`
-/

namespace A014091.P6428174595970621065
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014092 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A014091.P6428174595970621065

namespace A014091

/-- `comp[A014092(1+n)-1]+1` -/
def P6428174595970621065.Spec : Prop :=
  ∀ n, (P6428174595970621065.a n : ℤ) = A014091 (n + 1)

end A014091

/-! ## A014091.P10027300465791705543

`comp[A014076(1+n)-1]+3`
-/

namespace A014091.P10027300465791705543
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014076 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 3

end

end A014091.P10027300465791705543

namespace A014091

/-- `comp[A014076(1+n)-1]+3` -/
def P10027300465791705543.Spec : Prop :=
  ∀ n, (P10027300465791705543.a n : ℤ) = A014091 (n + 1)

end A014091

/-! ## A014091.P15015980602747856088

`∪[2*(n+3), A067187(n+1)]`
-/

namespace A014091.P15015980602747856088
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067187 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A014091.P15015980602747856088

namespace A014091

/-- `∪[2*(n+3), A067187(n+1)]` -/
def P15015980602747856088.Spec : Prop :=
  ∀ n, (P15015980602747856088.a n : ℤ) = A014091 (n + 1)

end A014091

/-! ## A014091.P4709460072186832922

`comp[2*comp[A005097(n+1)]]+3`
-/

namespace A014091.P4709460072186832922
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005097 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + 3

end

end A014091.P4709460072186832922

namespace A014091

/-- `comp[2*comp[A005097(n+1)]]+3` -/
def P4709460072186832922.Spec : Prop :=
  ∀ n, (P4709460072186832922.a n : ℤ) = A014091 (n + 1)

end A014091

/-! ## A014091.P7057172398338069641

`∪[2*(n+1), A000040(n+1)]+2`
-/

namespace A014091.P7057172398338069641
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f2 j = (x : ℤ)) n + 2

end

end A014091.P7057172398338069641

namespace A014091

/-- `∪[2*(n+1), A000040(n+1)]+2` -/
def P7057172398338069641.Spec : Prop :=
  ∀ n, (P7057172398338069641.a n : ℤ) = A014091 (n + 1)

end A014091

/-! ## A014091.P6785542380638560816

`∪[A000040(n+2), n+2+n]+2`
-/

namespace A014091.P6785542380638560816
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2 + n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = x) n + 2

end

end A014091.P6785542380638560816

namespace A014091

/-- `∪[A000040(n+2), n+2+n]+2` -/
def P6785542380638560816.Spec : Prop :=
  ∀ n, (P6785542380638560816.a n : ℤ) = A014091 (n + 1)

end A014091

/-! ## A014091.P4628611658563682036

`∪[A038609(n+1), A027689(n)]`
-/

namespace A014091.P4628611658563682036
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038609 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027689 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A014091.P4628611658563682036

namespace A014091

/-- `∪[A038609(n+1), A027689(n)]` -/
def P4628611658563682036.Spec : Prop :=
  ∀ n, (P4628611658563682036.a n : ℤ) = A014091 (n + 1)

end A014091

/-! ## A014091.P2194593558342697013

`∪[A052147(n+1), A020739(n)]`
-/

namespace A014091.P2194593558342697013
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052147 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020739 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A014091.P2194593558342697013

namespace A014091

/-- `∪[A052147(n+1), A020739(n)]` -/
def P2194593558342697013.Spec : Prop :=
  ∀ n, (P2194593558342697013.a n : ℤ) = A014091 (n + 1)

end A014091

/-! ## A014091.P6449346479447427348

`∪[A067187(n+1), A020739(n)]`
-/

namespace A014091.P6449346479447427348
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067187 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020739 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A014091.P6449346479447427348

namespace A014091

/-- `∪[A067187(n+1), A020739(n)]` -/
def P6449346479447427348.Spec : Prop :=
  ∀ n, (P6449346479447427348.a n : ℤ) = A014091 (n + 1)

end A014091

/-! ## A014091.P15905794337089135473

`∪[A067187(n+1), A020744(n)]`
-/

namespace A014091.P15905794337089135473
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067187 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020744 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A014091.P15905794337089135473

namespace A014091

/-- `∪[A067187(n+1), A020744(n)]` -/
def P15905794337089135473.Spec : Prop :=
  ∀ n, (P15905794337089135473.a n : ℤ) = A014091 (n + 1)

end A014091

/-! ## A014091.P9554197970945322909

`∪[A038609(n+1), A136254(n)]`
-/

namespace A014091.P9554197970945322909
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038609 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136254 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A014091.P9554197970945322909

namespace A014091

/-- `∪[A038609(n+1), A136254(n)]` -/
def P9554197970945322909.Spec : Prop :=
  ∀ n, (P9554197970945322909.a n : ℤ) = A014091 (n + 1)

end A014091

/-! ## A014091.P15351964948913526736

`∪[A038609(n+1), A146528(n)]`
-/

namespace A014091.P15351964948913526736
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038609 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146528 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A014091.P15351964948913526736

namespace A014091

/-- `∪[A038609(n+1), A146528(n)]` -/
def P15351964948913526736.Spec : Prop :=
  ∀ n, (P15351964948913526736.a n : ℤ) = A014091 (n + 1)

end A014091

/-! ## A014091.P1428721691247690551

`∪[A038609(n+1), A178674(n)]`
-/

namespace A014091.P1428721691247690551
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038609 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178674 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A014091.P1428721691247690551

namespace A014091

/-- `∪[A038609(n+1), A178674(n)]` -/
def P1428721691247690551.Spec : Prop :=
  ∀ n, (P1428721691247690551.a n : ℤ) = A014091 (n + 1)

end A014091

/-! ## A014091.P17836910132896082544

`∪[A038609(n+1), A255843(n)]`
-/

namespace A014091.P17836910132896082544
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038609 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255843 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A014091.P17836910132896082544

namespace A014091

/-- `∪[A038609(n+1), A255843(n)]` -/
def P17836910132896082544.Spec : Prop :=
  ∀ n, (P17836910132896082544.a n : ℤ) = A014091 (n + 1)

end A014091

/-! ## A014091.P13377724736921683

`∪[A038609(n+1), A374259(n)]`
-/

namespace A014091.P13377724736921683
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038609 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374259 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A014091.P13377724736921683

namespace A014091

/-- `∪[A038609(n+1), A374259(n)]` -/
def P13377724736921683.Spec : Prop :=
  ∀ n, (P13377724736921683.a n : ℤ) = A014091 (n + 1)

end A014091

/-! ## A014091.P8507548597854447748

`∪[A014574(n+1), A038609(n+1)]`
-/

namespace A014091.P8507548597854447748
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014574 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038609 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A014091.P8507548597854447748

namespace A014091

/-- `∪[A014574(n+1), A038609(n+1)]` -/
def P8507548597854447748.Spec : Prop :=
  ∀ n, (P8507548597854447748.a n : ℤ) = A014091 (n + 1)

end A014091

/-!
# A014092: Numbers that are not the sum of 2 primes.

The programs for A014092, the canonical program `A014092.P13846988349257398157` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014092 has offset 1).

The definition of A014092 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7740 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A014092.P14388530926209629522

`A152482(1+n)/2`
-/

namespace A014092.P14388530926209629522
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A152482 (1 + n) : ℚ) / 2

end

end A014092.P14388530926209629522

namespace A014092

/-- `A152482(1+n)/2` -/
def P14388530926209629522.Spec : Prop :=
  ∀ n, P14388530926209629522.a n = (A014092 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14388530926209629522.correct : P14388530926209629522.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014092] [A014092.P14388530926209629522.a, A014092.P13846988349257398157.f1, A014092.P13846988349257398157.f2, A014092.P13846988349257398157.a] [A004280, A004280.P18251991264162813989.a, A152482, A152482.P17086307322900116879.a, A166081, A166081.P16529706341157500108.f1, A166081.P16529706341157500108.a, A038609, A038609.P14408777948439082881.f1, A038609.P14408777948439082881.f2, A038609.P14408777948439082881.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a]

end A014092

/-! ## A014092.P8823595314952600727

`record[A171435(n+3)+A107393(n)]`
-/

namespace A014092.P8823595314952600727
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171435 (n + 3) + A107393 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A014092.P8823595314952600727

namespace A014092

/-- `record[A171435(n+3)+A107393(n)]` -/
def P8823595314952600727.Spec : Prop :=
  ∀ n, P8823595314952600727.a n = A014092 (n + 1)

end A014092

/-! ## A014092.P9828641698001673152

`∪[A025583(n+1), A100962(n+1)]`
-/

namespace A014092.P9828641698001673152
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025583 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100962 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A014092.P9828641698001673152

namespace A014092

/-- `∪[A025583(n+1), A100962(n+1)]` -/
def P9828641698001673152.Spec : Prop :=
  ∀ n, (P9828641698001673152.a n : ℤ) = A014092 (n + 1)

end A014092

/-! ## A014092.P1935309133485611318

`∪[A089268(n+1), A100962(n+1)]`
-/

namespace A014092.P1935309133485611318
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089268 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100962 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A014092.P1935309133485611318

namespace A014092

/-- `∪[A089268(n+1), A100962(n+1)]` -/
def P1935309133485611318.Spec : Prop :=
  ∀ n, (P1935309133485611318.a n : ℤ) = A014092 (n + 1)

end A014092

/-! ## A014092.P13846988349257398157

`∩[A004280(n+1), A166081(n+1)]`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A014092

/-- `∩[A004280(n+1), A166081(n+1)]` -/
def P13846988349257398157.Spec : Prop :=
  ∀ n, (P13846988349257398157.a n : ℤ) = A014092 (n + 1)

theorem P13846988349257398157.correct : P13846988349257398157.Spec := by
  intro n
  simp only [A014092, Nat.add_sub_cancel]

end A014092

/-! ## A014092.P14801321599963216148

`∩[A166081(n+1), A004274(n)]`
-/

namespace A014092.P14801321599963216148
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166081 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004274 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A014092.P14801321599963216148

namespace A014092

/-- `∩[A166081(n+1), A004274(n)]` -/
def P14801321599963216148.Spec : Prop :=
  ∀ n, (P14801321599963216148.a n : ℤ) = A014092 (n + 1)

end A014092

/-! ## A014092.P196469436688248445

`∩[A042996(n+1), A166081(n+1)]`
-/

namespace A014092.P196469436688248445
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042996 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166081 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A014092.P196469436688248445

namespace A014092

/-- `∩[A042996(n+1), A166081(n+1)]` -/
def P196469436688248445.Spec : Prop :=
  ∀ n, (P196469436688248445.a n : ℤ) = A014092 (n + 1)

end A014092

/-! ## A014092.P8358603987057218095

`∩[A166081(n+1), A196499(n+1)]`
-/

namespace A014092.P8358603987057218095
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166081 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196499 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A014092.P8358603987057218095

namespace A014092

/-- `∩[A166081(n+1), A196499(n+1)]` -/
def P8358603987057218095.Spec : Prop :=
  ∀ n, (P8358603987057218095.a n : ℤ) = A014092 (n + 1)

end A014092

/-! ## A014092.P16118758566547761942

`comp[A014091(1+n)-1]+1`
-/

namespace A014092.P16118758566547761942
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014091 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A014092.P16118758566547761942

namespace A014092

/-- `comp[A014091(1+n)-1]+1` -/
def P16118758566547761942.Spec : Prop :=
  ∀ n, (P16118758566547761942.a n : ℤ) = A014092 (n + 1)

end A014092

/-! ## A014092.P7122879590407714001

`∩[A047489(n+1), A166081(n+1)]`
-/

namespace A014092.P7122879590407714001
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047489 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166081 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A014092.P7122879590407714001

namespace A014092

/-- `∩[A047489(n+1), A166081(n+1)]` -/
def P7122879590407714001.Spec : Prop :=
  ∀ n, (P7122879590407714001.a n : ℤ) = A014092 (n + 1)

end A014092

/-! ## A014092.P13729956765702050348

`∩[A047255(n+1), A166081(n+1)]`
-/

namespace A014092.P13729956765702050348
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047255 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166081 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A014092.P13729956765702050348

namespace A014092

/-- `∩[A047255(n+1), A166081(n+1)]` -/
def P13729956765702050348.Spec : Prop :=
  ∀ n, (P13729956765702050348.a n : ℤ) = A014092 (n + 1)

end A014092

/-! ## A014092.P15636072827117056426

`∩[A053661(n+1), A166081(n+1)]`
-/

namespace A014092.P15636072827117056426
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053661 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166081 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A014092.P15636072827117056426

namespace A014092

/-- `∩[A053661(n+1), A166081(n+1)]` -/
def P15636072827117056426.Spec : Prop :=
  ∀ n, (P15636072827117056426.a n : ℤ) = A014092 (n + 1)

end A014092

/-! ## A014092.P3892286487016768486

`∩[A166081(n+1), A080587(n)]`
-/

namespace A014092.P3892286487016768486
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166081 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080587 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A014092.P3892286487016768486

namespace A014092

/-- `∩[A166081(n+1), A080587(n)]` -/
def P3892286487016768486.Spec : Prop :=
  ∀ n, (P3892286487016768486.a n : ℤ) = A014092 (n + 1)

end A014092

/-! ## A014092.P12776152349696087913

`∩[A166081(n+1), A186042(n+1)]`
-/

namespace A014092.P12776152349696087913
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166081 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186042 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A014092.P12776152349696087913

namespace A014092

/-- `∩[A166081(n+1), A186042(n+1)]` -/
def P12776152349696087913.Spec : Prop :=
  ∀ n, (P12776152349696087913.a n : ℤ) = A014092 (n + 1)

end A014092

/-! ## A014092.P17223640626742360464

`∩[A047490(n+1), A166081(n+1)]`
-/

namespace A014092.P17223640626742360464
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047490 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166081 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A014092.P17223640626742360464

namespace A014092

/-- `∩[A047490(n+1), A166081(n+1)]` -/
def P17223640626742360464.Spec : Prop :=
  ∀ n, (P17223640626742360464.a n : ℤ) = A014092 (n + 1)

end A014092

/-! ## A014092.P14314402784933540413

`∩[A166081(n+1), A329780(n+1)]`
-/

namespace A014092.P14314402784933540413
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166081 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329780 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A014092.P14314402784933540413

namespace A014092

/-- `∩[A166081(n+1), A329780(n+1)]` -/
def P14314402784933540413.Spec : Prop :=
  ∀ n, (P14314402784933540413.a n : ℤ) = A014092 (n + 1)

end A014092

/-! ## A014092.P12989914463975722648

`∩[A166081(n+1), A360126(n+1)]`
-/

namespace A014092.P12989914463975722648
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166081 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360126 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A014092.P12989914463975722648

namespace A014092

/-- `∩[A166081(n+1), A360126(n+1)]` -/
def P12989914463975722648.Spec : Prop :=
  ∀ n, (P12989914463975722648.a n : ℤ) = A014092 (n + 1)

end A014092

/-! ## A014092.P9209467965614359266

`∩[A166081(n+1), A379721(n+1)]`
-/

namespace A014092.P9209467965614359266
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166081 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379721 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A014092.P9209467965614359266

namespace A014092

/-- `∩[A166081(n+1), A379721(n+1)]` -/
def P9209467965614359266.Spec : Prop :=
  ∀ n, (P9209467965614359266.a n : ℤ) = A014092 (n + 1)

end A014092

/-! ## A014092.P6616866206401368329

`∩[A166081(n+1), A228373(n+1)]`
-/

namespace A014092.P6616866206401368329
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166081 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228373 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A014092.P6616866206401368329

namespace A014092

/-- `∩[A166081(n+1), A228373(n+1)]` -/
def P6616866206401368329.Spec : Prop :=
  ∀ n, (P6616866206401368329.a n : ℤ) = A014092 (n + 1)

end A014092

/-! ## A014092.P2379017133535093054

`∩[A069149(n+1), A166081(n+1)]`
-/

namespace A014092.P2379017133535093054
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069149 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166081 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A014092.P2379017133535093054

namespace A014092

/-- `∩[A069149(n+1), A166081(n+1)]` -/
def P2379017133535093054.Spec : Prop :=
  ∀ n, (P2379017133535093054.a n : ℤ) = A014092 (n + 1)

end A014092

/-!
# A014093: Inverse of 84th cyclotomic polynomial.

The programs for A014093, there is no canonical definition to state claims against.
-/

/-! ## A014093.P15650504585617469002

`A014135(A006368(n))`
-/

namespace A014093.P15650504585617469002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014135 (A006368 n).toNat

end

end A014093.P15650504585617469002

/-!
# A014094: Inverse of 85th cyclotomic polynomial.

The programs for A014094, there is no canonical definition to state claims against.
-/

/-! ## A014094.P8885833342280782604

`A014179(n)*A033999(n)`
-/

namespace A014094.P8885833342280782604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014179 n * A033999 n

end

end A014094.P8885833342280782604

/-!
# A014095: Molien series for real extraspecial group 2^{1+2*3} of degree 8 and order 128 formed from tensor products of Pauli matrices (0,1, 1,0) and (1,0, 0,-1).

The programs for A014095, the canonical program `A014095.P11516845389439743348` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014095 has offset 0).

The definition of A014095 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A014095.P11516845389439743348

`ogf((1-3x+13x^2-17x^3+44x^4-17x^5+13x^6-3x^7+x^8)/(1-4x+2x^2+12x^3-17x^4-8x^5+28x^6-8x^7-17x^8+12x^9+2x^10-4x^11+x^12))`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A014095

/-- `ogf((1-3x+13x^2-17x^3+44x^4-17x^5+13x^6-3x^7+x^8)/(1-4x+2x^2+12x^3-17x^4-8x^5+28x^6-8x^7-17x^8+12x^9+2x^10-4x^11+x^12))` -/
def P11516845389439743348.Spec : Prop :=
  ∀ n, P11516845389439743348.a n = A014095 n

theorem P11516845389439743348.correct : P11516845389439743348.Spec := by
  intro n
  simp only [A014095]

end A014095

/-! ## A014095.P16685099871152274121

`A130446(A178145(n+1))-n`
-/

namespace A014095.P16685099871152274121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130446 (A178145 (n + 1)).toNat - (n : ℤ)

end

end A014095.P16685099871152274121

namespace A014095

/-- `A130446(A178145(n+1))-n` -/
def P16685099871152274121.Spec : Prop :=
  ∀ n, P16685099871152274121.a n = A014095 n

end A014095

/-!
# A014096: Inverse of 87th cyclotomic polynomial.

The programs for A014096, there is no canonical definition to state claims against.
-/

/-! ## A014096.P17068349797865931144

`(-1)^n*A014183(n)`
-/

namespace A014096.P17068349797865931144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A014183 n

end

end A014096.P17068349797865931144

/-!
# A014097: a(n) = a(n-1)+a(n-4).

The programs for A014097, the canonical program `A014097.P8545385940688531700` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014097 has offset 1).

The definition of A014097 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+a(n-4)` (program `A014097.P8545385940688531700`, by `A014097.P8545385940688531700.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014097.P275485386465944287

`ogf((1+4x^3)/(1-x-x^4))`
-/

namespace A014097.P275485386465944287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 0, 4] [1, -1, 0, 0, -1] n

end

end A014097.P275485386465944287

namespace A014097

/-- `ogf((1+4x^3)/(1-x-x^4))` -/
def P275485386465944287.Spec : Prop :=
  ∀ n, P275485386465944287.a n = A014097 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P275485386465944287.correct : P275485386465944287.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A014097, Nat.add_sub_cancel, A014097.P275485386465944287.a, A014097.P8545385940688531700.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A014097

/-! ## A014097.P8545385940688531700

`a(n-1)+a(n-4)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=5`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A014097

/-- `a(n-1)+a(n-4)` -/
def P8545385940688531700.Spec : Prop :=
  ∀ n, (P8545385940688531700.a n : ℤ) = A014097 (n + 1)

theorem P8545385940688531700.correct : P8545385940688531700.Spec := by
  intro n
  simp only [A014097, Nat.add_sub_cancel]

end A014097

/-! ## A014097.P13613673179814382946

`∑{d}[n+1, #*A020999(#-1)]`
-/

namespace A014097.P13613673179814382946
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d : ℤ) * A020999 (d - 1)

end

end A014097.P13613673179814382946

namespace A014097

/-- `∑{d}[n+1, #*A020999(#-1)]` -/
def P13613673179814382946.Spec : Prop :=
  ∀ n, P13613673179814382946.a n = A014097 (n + 1)

end A014097

/-! ## A014097.P14567363272727646723

`∑[A017898(n)]+4*A017898(n+1)`
-/

namespace A014097.P14567363272727646723
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017898 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 4 * A017898 (n + 1)

end

end A014097.P14567363272727646723

namespace A014097

/-- `∑[A017898(n)]+4*A017898(n+1)` -/
def P14567363272727646723.Spec : Prop :=
  ∀ n, P14567363272727646723.a n = A014097 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14567363272727646723.correct : P14567363272727646723.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014097] [A014097.P14567363272727646723.f1, A014097.P14567363272727646723.a, A014097.P8545385940688531700.a] [A017898, A017898.P10310695555956368774.a]

end A014097

/-! ## A014097.P3641410282522997726

`A017898(n+5)+3*A017898(n+1)`
-/

namespace A014097.P3641410282522997726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017898 (n + 5) + 3 * A017898 (n + 1)

end

end A014097.P3641410282522997726

namespace A014097

/-- `A017898(n+5)+3*A017898(n+1)` -/
def P3641410282522997726.Spec : Prop :=
  ∀ n, P3641410282522997726.a n = A014097 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3641410282522997726.correct : P3641410282522997726.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014097] [A014097.P3641410282522997726.a, A014097.P8545385940688531700.a] [A017898, A017898.P10310695555956368774.a]

end A014097

/-! ## A014097.P16275380778054791104

`A003269(n+1)+4*Δ[A003269(n+1)]`
-/

namespace A014097.P16275380778054791104
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003269 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003269 (n + 1) + 4 * (f1 (n + 1) - f1 n)

end

end A014097.P16275380778054791104

namespace A014097

/-- `A003269(n+1)+4*Δ[A003269(n+1)]` -/
def P16275380778054791104.Spec : Prop :=
  ∀ n, P16275380778054791104.a n = A014097 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16275380778054791104.correct : P16275380778054791104.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014097] [A014097.P16275380778054791104.f1, A014097.P16275380778054791104.a, A014097.P8545385940688531700.a] [A003269, A003269.P4495864576817426483.a]

end A014097

/-! ## A014097.P12833617740579113966

`A014101(n)+A014101(n)-A003269(n+1)`
-/

namespace A014097.P12833617740579113966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014101 n + (A014101 n - A003269 (n + 1))

end

end A014097.P12833617740579113966

namespace A014097

/-- `A014101(n)+A014101(n)-A003269(n+1)` -/
def P12833617740579113966.Spec : Prop :=
  ∀ n, P12833617740579113966.a n = A014097 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12833617740579113966.correct : P12833617740579113966.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014097] [A014097.P12833617740579113966.a, A014097.P8545385940688531700.a] [A003269, A003269.P4495864576817426483.a, A014101, A014101.P7112038547370088569.a]

end A014097

/-! ## A014097.P14097896033423597609

`2*A014101(n)-Δ[A098578(n)]`
-/

namespace A014097.P14097896033423597609
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098578 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A014101 n - (f1 (n + 1) - f1 n)

end

end A014097.P14097896033423597609

namespace A014097

/-- `2*A014101(n)-Δ[A098578(n)]` -/
def P14097896033423597609.Spec : Prop :=
  ∀ n, P14097896033423597609.a n = A014097 (n + 1)

end A014097

/-! ## A014097.P9299107715821032534

`2*A014101(n)-A003269(n+1)`
-/

namespace A014097.P9299107715821032534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A014101 n - A003269 (n + 1)

end

end A014097.P9299107715821032534

namespace A014097

/-- `2*A014101(n)-A003269(n+1)` -/
def P9299107715821032534.Spec : Prop :=
  ∀ n, P9299107715821032534.a n = A014097 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9299107715821032534.correct : P9299107715821032534.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014097] [A014097.P9299107715821032534.a, A014097.P8545385940688531700.a] [A003269, A003269.P4495864576817426483.a, A014101, A014101.P7112038547370088569.a]

end A014097

/-! ## A014097.P6177931395395826890

`Δ[Δ[record[A306351(n)]]]`
-/

namespace A014097.P6177931395395826890
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306351 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A014097.P6177931395395826890

namespace A014097

/-- `Δ[Δ[record[A306351(n)]]]` -/
def P6177931395395826890.Spec : Prop :=
  ∀ n, P6177931395395826890.a n = A014097 (n + 1)

end A014097

/-!
# A014098: a(n) = a(n-1) + a(n-4).

The programs for A014098, the canonical program `A014098.P13321700169002361588` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014098 has offset 0).

The definition of A014098 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+a(n-4)` (program `A014098.P13321700169002361588`, by `A014098.P13321700169002361588.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014098.P14964111597771022201

`ogf((1+3x^3)/(1-x-x^4))`
-/

namespace A014098.P14964111597771022201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 0, 3] [1, -1, 0, 0, -1] n

end

end A014098.P14964111597771022201

namespace A014098

/-- `ogf((1+3x^3)/(1-x-x^4))` -/
def P14964111597771022201.Spec : Prop :=
  ∀ n, P14964111597771022201.a n = A014098 n

/-- Found by the tactic `generating_function`. -/
theorem P14964111597771022201.correct : P14964111597771022201.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A014098, Nat.add_sub_cancel, A014098.P14964111597771022201.a, A014098.P13321700169002361588.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A014098

/-! ## A014098.P13321700169002361588

`a(n-1)+a(n-4)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=4`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A014098

/-- `a(n-1)+a(n-4)` -/
def P13321700169002361588.Spec : Prop :=
  ∀ n, (P13321700169002361588.a n : ℤ) = A014098 n

theorem P13321700169002361588.correct : P13321700169002361588.Spec := by
  intro n
  simp only [A014098]

end A014098

/-! ## A014098.P459265773453169807

`A017898(1+n)+A014101(n)`
-/

namespace A014098.P459265773453169807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017898 (1 + n) + A014101 n

end

end A014098.P459265773453169807

namespace A014098

/-- `A017898(1+n)+A014101(n)` -/
def P459265773453169807.Spec : Prop :=
  ∀ n, P459265773453169807.a n = A014098 n

end A014098

/-! ## A014098.P11591336709514209029

`A014101(n)+Δ[A003269(n+1)]`
-/

namespace A014098.P11591336709514209029
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003269 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014101 n + (f1 (n + 1) - f1 n)

end

end A014098.P11591336709514209029

namespace A014098

/-- `A014101(n)+Δ[A003269(n+1)]` -/
def P11591336709514209029.Spec : Prop :=
  ∀ n, P11591336709514209029.a n = A014098 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11591336709514209029.correct : P11591336709514209029.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014098] [A014098.P11591336709514209029.f1, A014098.P11591336709514209029.a, A014098.P13321700169002361588.a] [A003269, A003269.P4495864576817426483.a, A014101, A014101.P7112038547370088569.a]

end A014098

/-! ## A014098.P9694758370875099960

`A014097(n+1)-A017898(n+1)`
-/

namespace A014098.P9694758370875099960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014097 (n + 1) - A017898 (n + 1)

end

end A014098.P9694758370875099960

namespace A014098

/-- `A014097(n+1)-A017898(n+1)` -/
def P9694758370875099960.Spec : Prop :=
  ∀ n, P9694758370875099960.a n = A014098 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9694758370875099960.correct : P9694758370875099960.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014098] [A014098.P9694758370875099960.a, A014098.P13321700169002361588.a] [A014097, A014097.P8545385940688531700.a, A017898, A017898.P10310695555956368774.a]

end A014098

/-! ## A014098.P8033589956106582434

`A014097(n+1)+A098578(n)-A168639(n)`
-/

namespace A014098.P8033589956106582434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014097 (n + 1) + (A098578 n - A168639 n)

end

end A014098.P8033589956106582434

namespace A014098

/-- `A014097(n+1)+A098578(n)-A168639(n)` -/
def P8033589956106582434.Spec : Prop :=
  ∀ n, P8033589956106582434.a n = A014098 n

end A014098

/-! ## A014098.P15852223168267243801

`A014101(n)+Δ[Δ[A098578(n)]]`
-/

namespace A014098.P15852223168267243801
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098578 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014101 n + (f1 (n + 1) - f1 n)

end

end A014098.P15852223168267243801

namespace A014098

/-- `A014101(n)+Δ[Δ[A098578(n)]]` -/
def P15852223168267243801.Spec : Prop :=
  ∀ n, P15852223168267243801.a n = A014098 n

end A014098

/-! ## A014098.P697462606389252153

`(A014101(n)+A014097(n+1))/2`
-/

namespace A014098.P697462606389252153
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A014101 n + A014097 (n + 1) : ℚ) / 2

end

end A014098.P697462606389252153

namespace A014098

/-- `(A014101(n)+A014097(n+1))/2` -/
def P697462606389252153.Spec : Prop :=
  ∀ n, P697462606389252153.a n = (A014098 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P697462606389252153.correct : P697462606389252153.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014098] [A014098.P697462606389252153.a, A014098.P13321700169002361588.a] [A014097, A014097.P8545385940688531700.a, A014101, A014101.P7112038547370088569.a]

end A014098

/-!
# A014099: Inverse of 90th cyclotomic polynomial.

The programs for A014099, there is no canonical definition to state claims against.
-/

/-! ## A014099.P6381422534556039759

`A014069(A004396(n))`
-/

namespace A014099.P6381422534556039759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014069 (A004396 n).toNat

end

end A014099.P6381422534556039759

