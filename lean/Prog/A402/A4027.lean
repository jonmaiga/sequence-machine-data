import SequenceMachineLib.Basic
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C005
import Seq.B000.C008
import Seq.B000.C011
import Seq.B000.C026
import Seq.B000.C028
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C046
import Seq.B000.C050
import Seq.B000.C053
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C003
import Seq.B001.C007
import Seq.B001.C011
import Seq.B001.C013
import Seq.B001.C015
import Seq.B002.C000
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C006
import Seq.B003.C000
import Seq.B003.C002
import Seq.B003.C006
import Seq.B004.C000
import Seq.B004.C001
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
import Seq.B008.C001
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
import Tactics.Generated.keepers_merged_references
import Tactics.generating_function
import Tactics.unfold_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A402702: Numbers k such that there is a unit group (Z[w]/I)* of order k in every quadratic integer ring Z[w], where I is a nonzero ideal which is not necessarily principal.

The programs for A402702, there is no canonical definition to state claims against.
-/

/-! ## A402702.P11781424237027585417

`A001615(A001615(A304412(A003959(A000302(n)))))`
-/

namespace A402702.P11781424237027585417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001615 (A001615 (A304412 (A003959 (A000302 n).toNat).toNat).toNat).toNat

end

end A402702.P11781424237027585417

/-!
# A402703: Least positive integer k such that 1 cannot be written as a sum of distinct unit fractions with smallest denominator k and largest denominator at most n.

The programs for A402703, there is no canonical definition to state claims against.
-/

/-! ## A402703.P4379906235541140839

`fp[A294651(n+1)-1]+1`
-/

namespace A402703.P4379906235541140839
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294651 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A402703.P4379906235541140839

/-! ## A402703.P11039097063168302701

`A371355(A317591(n+1))`
-/

namespace A402703.P11039097063168302701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371355 (A317591 (n + 1)).toNat

end

end A402703.P11039097063168302701

/-!
# A402704: Number of numbers k < n not dividing n such that gcd(k,n) is squarefree.

The programs for A402704, the canonical program `A402704.P17239209912016344706` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A402704 has offset 1).

The definition of A402704 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A402704.P17239209912016344706

`A063659(n+1)-A034444(n+1)`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A402704

/-- `A063659(n+1)-A034444(n+1)` -/
def P17239209912016344706.Spec : Prop :=
  ∀ n, P17239209912016344706.a n = A402704 (n + 1)

theorem P17239209912016344706.correct : P17239209912016344706.Spec := by
  intro n
  simp only [A402704, Nat.add_sub_cancel]

end A402704

/-! ## A402704.P14698148480485193587

`∑{d}[n+1, (A000010(#)-1)*A008683((n+1)/#)²]`
-/

namespace A402704.P14698148480485193587
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (A000010 d - 1) * A008683 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat ^ 2

end

end A402704.P14698148480485193587

namespace A402704

/-- `∑{d}[n+1, (A000010(#)-1)*A008683((n+1)/#)²]` -/
def P14698148480485193587.Spec : Prop :=
  ∀ n, P14698148480485193587.a n = A402704 (n + 1)

end A402704

/-! ## A402704.P15970895843462423550

`∑{#}[n, A008683(gcd(n+1, #+1))²*(ceil((n+1)/(#+1))-floor((n+1)/(#+1)))]`
-/

namespace A402704.P15970895843462423550
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A008683 (Nat.gcd (n + 1) (k + 1)) ^ 2 * (⌈(n + 1 : ℚ) / (k + 1 : ℚ)⌉ - ⌊(n + 1 : ℚ) / (k + 1 : ℚ)⌋)

end

end A402704.P15970895843462423550

namespace A402704

/-- `∑{#}[n, A008683(gcd(n+1, #+1))²*(ceil((n+1)/(#+1))-floor((n+1)/(#+1)))]` -/
def P15970895843462423550.Spec : Prop :=
  ∀ n, P15970895843462423550.a n = A402704 (n + 1)

end A402704

/-! ## A402704.P15967889320741110049

`A049820(n+1)-A400373(n+1)`
-/

namespace A402704.P15967889320741110049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049820 (n + 1) - A400373 (n + 1)

end

end A402704.P15967889320741110049

namespace A402704

/-- `A049820(n+1)-A400373(n+1)` -/
def P15967889320741110049.Spec : Prop :=
  ∀ n, P15967889320741110049.a n = A402704 (n + 1)

end A402704

/-! ## A402704.P7364345879192347460

`∑{d}[n+1, A008966(#)*A109606((n+1)/#)]`
-/

namespace A402704.P7364345879192347460
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008966 d * A109606 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A402704.P7364345879192347460

namespace A402704

/-- `∑{d}[n+1, A008966(#)*A109606((n+1)/#)]` -/
def P7364345879192347460.Spec : Prop :=
  ∀ n, P7364345879192347460.a n = A402704 (n + 1)

end A402704

/-! ## A402704.P11212121663806876102

`∑{d}[n+1, A049820(#)*A271102((n+1)/#)]`
-/

namespace A402704.P11212121663806876102
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A049820 d * A271102 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A402704.P11212121663806876102

namespace A402704

/-- `∑{d}[n+1, A049820(#)*A271102((n+1)/#)]` -/
def P11212121663806876102.Spec : Prop :=
  ∀ n, P11212121663806876102.a n = A402704 (n + 1)

end A402704

/-! ## A402704.P13369238075462643767

`∑{d}[n+1, A307445(#)*A369337((n+1)/#)]`
-/

namespace A402704.P13369238075462643767
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A307445 d * A369337 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A402704.P13369238075462643767

namespace A402704

/-- `∑{d}[n+1, A307445(#)*A369337((n+1)/#)]` -/
def P13369238075462643767.Spec : Prop :=
  ∀ n, P13369238075462643767.a n = A402704 (n + 1)

end A402704

/-! ## A402704.P2477995431328293369

`∑{d}[n+1, A328729(#)*A396514((n+1)/#)]`
-/

namespace A402704.P2477995431328293369
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A328729 d * A396514 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A402704.P2477995431328293369

namespace A402704

/-- `∑{d}[n+1, A328729(#)*A396514((n+1)/#)]` -/
def P2477995431328293369.Spec : Prop :=
  ∀ n, P2477995431328293369.a n = A402704 (n + 1)

end A402704

/-!
# A402706: Sum of the numbers k < n not dividing n such that gcd(k,n) is squarefree.

The programs for A402706, the canonical program `A402706.P5104593141550327270` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A402706 has offset 1).

The definition of A402706 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A402706.P5104593141550327270

`A390806(n+1)-A048250(n+1)`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A402706

/-- `A390806(n+1)-A048250(n+1)` -/
def P5104593141550327270.Spec : Prop :=
  ∀ n, P5104593141550327270.a n = A402706 (n + 1)

theorem P5104593141550327270.correct : P5104593141550327270.Spec := by
  intro n
  simp only [A402706, Nat.add_sub_cancel]

end A402706

/-! ## A402706.P18248035544187712641

`∑{d}[n+1, (A000010(#)*(n+1+A008683(n+1)²)/2-(n+1)/#)*A008683((n+1)/#)²]`
-/

namespace A402706.P18248035544187712641
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), ((A000010 d * ((n + 1 : ℤ) + A008683 (n + 1) ^ 2) : ℚ) / 2 - (n + 1 : ℚ) / (d : ℚ)) * (A008683 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat ^ 2 : ℚ)

end

end A402706.P18248035544187712641

namespace A402706

/-- `∑{d}[n+1, (A000010(#)*(n+1+A008683(n+1)²)/2-(n+1)/#)*A008683((n+1)/#)²]` -/
def P18248035544187712641.Spec : Prop :=
  ∀ n, P18248035544187712641.a n = (A402706 (n + 1) : ℚ)

end A402706

/-! ## A402706.P6506981359999725258

`∑{#}[n, (#+1)*A008683(gcd(n+1, #+1))²*(ceil((n+1)/(#+1))-floor((n+1)/(#+1)))]`
-/

namespace A402706.P6506981359999725258
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (k + 1 : ℤ) * A008683 (Nat.gcd (n + 1) (k + 1)) ^ 2 * (⌈(n + 1 : ℚ) / (k + 1 : ℚ)⌉ - ⌊(n + 1 : ℚ) / (k + 1 : ℚ)⌋)

end

end A402706.P6506981359999725258

namespace A402706

/-- `∑{#}[n, (#+1)*A008683(gcd(n+1, #+1))²*(ceil((n+1)/(#+1))-floor((n+1)/(#+1)))]` -/
def P6506981359999725258.Spec : Prop :=
  ∀ n, P6506981359999725258.a n = A402706 (n + 1)

end A402706

/-! ## A402706.P3987918546806419769

`A024816(n+1)-A402766(n+1)`
-/

namespace A402706.P3987918546806419769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024816 (n + 1) - A402766 (n + 1)

end

end A402706.P3987918546806419769

namespace A402706

/-- `A024816(n+1)-A402766(n+1)` -/
def P3987918546806419769.Spec : Prop :=
  ∀ n, P3987918546806419769.a n = A402706 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3987918546806419769.correct : P3987918546806419769.Spec := by
  sequence_tactic Tactics.unfold_references [A402706] [A402706.P3987918546806419769.a, A402706.P5104593141550327270.a] [A024816, A024816.P7425508905437877161.f1, A024816.P7425508905437877161.f2, A024816.P7425508905437877161.a, A048250, A048250.P17960441032552816313.f1, A048250.P17960441032552816313.a, A390806, A390806.P17797365199190271958.a, A402766, A402766.P12420765556334879267.a, A008966, A008966.P18444031257857153223.f1, A008966.P18444031257857153223.a, A063659, A063659.P17976112420004081821.a, A063658, A063658.P2835377320300210005.f1, A063658.P2835377320300210005.a, A000010, A000010.P4673923239450215316.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a] {features := ["choose"]}

end A402706

/-! ## A402706.P6076130936713091233

`A162296(n+1)+A024816(n+1)-A402768(n+1)`
-/

namespace A402706.P6076130936713091233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162296 (n + 1) + A024816 (n + 1) - A402768 (n + 1)

end

end A402706.P6076130936713091233

namespace A402706

/-- `A162296(n+1)+A024816(n+1)-A402768(n+1)` -/
def P6076130936713091233.Spec : Prop :=
  ∀ n, P6076130936713091233.a n = A402706 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6076130936713091233.correct : P6076130936713091233.Spec := by
  sequence_tactic Tactics.unfold_references [A402706] [A402706.P6076130936713091233.a, A402706.P5104593141550327270.a] [A024816, A024816.P7425508905437877161.f1, A024816.P7425508905437877161.f2, A024816.P7425508905437877161.a, A048250, A048250.P17960441032552816313.f1, A048250.P17960441032552816313.a, A162296, A162296.P12828981685556826858.f1, A162296.P12828981685556826858.f2, A162296.P12828981685556826858.a, A390806, A390806.P17797365199190271958.a, A402768, A402768.P7689329672576552421.a, A008966, A008966.P18444031257857153223.f1, A008966.P18444031257857153223.a, A063659, A063659.P17976112420004081821.a, A402766, A402766.P12420765556334879267.a, A063658, A063658.P2835377320300210005.f1, A063658.P2835377320300210005.a, A000010, A000010.P4673923239450215316.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a] {features := ["choose"]}

end A402706

/-!
# A402708: a(n) = 4*a(n-1) + 3*a(n-2) - 2*a(n-3) for n >= 3, starting with a(0) = 1, a(1) = 1, and a(2) = 7.

The programs for A402708, the canonical program `A402708.P11570567149483632241` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A402708 has offset 0).

The definition of A402708 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `4*a(n-1)+3*a(n-2)-2*a(n-3)` (program `A402708.P11570567149483632241`, by `A402708.P11570567149483632241.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A402708.P11570567149483632241

`4*a(n-1)+3*a(n-2)-2*a(n-3)` with `a(0)=1, a(1)=1, a(2)=7`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A402708

/-- `4*a(n-1)+3*a(n-2)-2*a(n-3)` -/
def P11570567149483632241.Spec : Prop :=
  ∀ n, P11570567149483632241.a n = A402708 n

theorem P11570567149483632241.correct : P11570567149483632241.Spec := by
  intro n
  simp only [A402708]

end A402708

/-! ## A402708.P3678886205318132720

`ogf((1-3x)/(1-4x-3x^2+2x^3))`
-/

namespace A402708.P3678886205318132720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3] [1, -4, -3, 2] n

end

end A402708.P3678886205318132720

namespace A402708

/-- `ogf((1-3x)/(1-4x-3x^2+2x^3))` -/
def P3678886205318132720.Spec : Prop :=
  ∀ n, P3678886205318132720.a n = A402708 n

/-- Found by the tactic `generating_function`. -/
theorem P3678886205318132720.correct : P3678886205318132720.Spec := by
  sequence_tactic Tactics.generating_function [A402708] [A402708.P3678886205318132720.a, A402708.P11570567149483632241.a] [] {numerator := [1, -3], denominator := [1, -4, -3, 2], expansion := "program", seeds := 3, shifts := [1, 2, 3], features := []}

end A402708

/-! ## A402708.P3263260927513381761

`A147722(n)-a(n-1)` with `a(0)=1`
-/

namespace A402708.P3263260927513381761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A147722 n - a (n - 1)

end

end A402708.P3263260927513381761

namespace A402708

/-- `A147722(n)-a(n-1)` -/
def P3263260927513381761.Spec : Prop :=
  ∀ n, P3263260927513381761.a n = A402708 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3263260927513381761.correct : P3263260927513381761.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A402708] [A402708.P3263260927513381761.a, A402708.P11570567149483632241.a] [A147722, A147722.P12009439855329277847.a]

end A402708

/-!
# A402712: Number of ways to distribute n identical items into a row of n boxes so that adjacent boxes differ by at most 1 item.

The programs for A402712, there is no canonical definition to state claims against.
-/

/-! ## A402712.P17445029031661253659

`A334228(A030032(n+1))`
-/

namespace A402712.P17445029031661253659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334228 (A030032 (n + 1)).toNat

end

end A402712.P17445029031661253659

/-!
# A402724: a(1) = 1; if a(n) = x has occurred c times in a(1), ..., a(n), then a(n+1) = x+1 if a(c) is the largest term so far, and min(a(c), x+1) otherwise.

The programs for A402724, there is no canonical definition to state claims against.
-/

/-! ## A402724.P8059792525358715842

`and(A086827(n+1), A402725(n+1))`
-/

namespace A402724.P8059792525358715842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A086827 (n + 1)) (A402725 (n + 1))

end

end A402724.P8059792525358715842

/-! ## A402724.P7080827071861340907

`and(A151142(n), A402725(n+1))`
-/

namespace A402724.P7080827071861340907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A151142 n) (A402725 (n + 1))

end

end A402724.P7080827071861340907

/-! ## A402724.P4959711849821700129

`A402725(A000194((n+1)²))`
-/

namespace A402724.P4959711849821700129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402725 (A000194 ((n + 1) ^ 2)).toNat

end

end A402724.P4959711849821700129

/-! ## A402724.P12252857860029948559

`and(A137029(n+1), A402725(n+1))`
-/

namespace A402724.P12252857860029948559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A137029 (n + 1)) (A402725 (n + 1))

end

end A402724.P12252857860029948559

/-! ## A402724.P2069325040608423433

`and(A240677(n), A402725(n+1))`
-/

namespace A402724.P2069325040608423433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A240677 n) (A402725 (n + 1))

end

end A402724.P2069325040608423433

/-! ## A402724.P14399292181969175323

`and(A058000(n+1), A402725(n+1))`
-/

namespace A402724.P14399292181969175323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A058000 (n + 1)) (A402725 (n + 1))

end

end A402724.P14399292181969175323

/-! ## A402724.P12107197325267926457

`and(A151090(n), A402725(n+1))`
-/

namespace A402724.P12107197325267926457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A151090 n) (A402725 (n + 1))

end

end A402724.P12107197325267926457

/-! ## A402724.P942960712957591412

`and(A151095(n), A402725(n+1))`
-/

namespace A402724.P942960712957591412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A151095 n) (A402725 (n + 1))

end

end A402724.P942960712957591412

/-! ## A402724.P11780535707279204576

`and(A137050(n+1), A402725(n+1))`
-/

namespace A402724.P11780535707279204576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A137050 (n + 1)) (A402725 (n + 1))

end

end A402724.P11780535707279204576

/-! ## A402724.P8194882738300895257

`and(A335980(n), A402725(n+1))`
-/

namespace A402724.P8194882738300895257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A335980 n) (A402725 (n + 1))

end

end A402724.P8194882738300895257

/-!
# A402726: a(1) = 1; if a(n) = x has occurred c times in a(1), ..., a(n), then a(n+1) = x+1 if a(c) > x or a(c) is the largest term so far, and 1 otherwise.

The programs for A402726, there is no canonical definition to state claims against.
-/

/-! ## A402726.P4287603355178110456

`A368900(A364611(A364628(A365390(A364628(n+1)))))`
-/

namespace A402726.P4287603355178110456
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368900 (A364611 (A364628 (A365390 (A364628 (n + 1)).toNat).toNat).toNat).toNat

end

end A402726.P4287603355178110456

/-! ## A402726.P9825452801112354712

`A105083(A058385(n))`
-/

namespace A402726.P9825452801112354712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105083 (A058385 n).toNat

end

end A402726.P9825452801112354712

/-! ## A402726.P6890086461967782630

`A078734(A162985(n+1))`
-/

namespace A402726.P6890086461967782630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078734 (A162985 (n + 1)).toNat

end

end A402726.P6890086461967782630

/-! ## A402726.P423676565475756459

`A376267(A084288(n+1))`
-/

namespace A402726.P423676565475756459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376267 (A084288 (n + 1)).toNat

end

end A402726.P423676565475756459

/-! ## A402726.P9884679340040377767

`A325532(A153010(n+1))`
-/

namespace A402726.P9884679340040377767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325532 (A153010 (n + 1)).toNat

end

end A402726.P9884679340040377767

/-!
# A402729: Expansion of g.f. Phi^6*F^2, where Phi = g.f. for A028930 and F = g.f. for A028959.

The programs for A402729, there is no canonical definition to state claims against.
-/

/-! ## A402729.P1670427508471266338

`A163823(A096585(n))`
-/

namespace A402729.P1670427508471266338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163823 (A096585 n).toNat

end

end A402729.P1670427508471266338

/-!
# A402730: Expansion of g.f. Phi^5*F^3, where Phi = g.f. for A028930 and F = g.f. for A028959.

The programs for A402730, there is no canonical definition to state claims against.
-/

/-! ## A402730.P3504055081112930629

`A175678(A148420(n+1))`
-/

namespace A402730.P3504055081112930629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175678 (A148420 (n + 1)).toNat

end

end A402730.P3504055081112930629

/-!
# A402733: Triangle read by rows: T(n,k) is the number of equivalence classes of directed acyclic graphs on n labeled nodes, where two graphs are equivalent if they have the same d-separation statements with conditioning sets of size at most k; n >= 2, 0 <= k <= n-2.

The programs for A402733, there is no canonical definition to state claims against.
-/

/-! ## A402733.P784430466829169390

`A243186(A231480(n+2))`
-/

namespace A402733.P784430466829169390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243186 (A231480 (n + 2)).toNat

end

end A402733.P784430466829169390

/-!
# A402735: Number of Markov equivalence classes of directed acyclic graphs on n unlabeled nodes.

The programs for A402735, there is no canonical definition to state claims against.
-/

/-! ## A402735.P8990249099541174225

`A134561(A055503(n))`
-/

namespace A402735.P8990249099541174225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134561 (A055503 n).toNat

end

end A402735.P8990249099541174225

/-! ## A402735.P325990705203426021

`A237194(A085489(2*n+1)+n+1)`
-/

namespace A402735.P325990705203426021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237194 (A085489 (2 * n + 1) + (n + 1 : ℤ)).toNat

end

end A402735.P325990705203426021

/-!
# A402737: Odd composite numbers k such that V_k(1) == 1 (mod k) and V_k(2) == 2 (mod k), where V_n(m) is the Lucas sequence defined by V_0(m) = 2, V_1(m) = m, and V_n(m) = m*V_{n-1}(m) + V_{n-2}(m).

The programs for A402737, there is no canonical definition to state claims against.
-/

/-! ## A402737.P16480440400213316722

`∩[A005845(n+1), A330276(n+1)]`
-/

namespace A402737.P16480440400213316722
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005845 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330276 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402737.P16480440400213316722

/-!
# A402739: Number of numbers k < n not dividing n such that gcd(n,k) is prime.

The programs for A402739, the canonical program `A402739.P13670968097894472525` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A402739 has offset 1).

The definition of A402739 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A402739.P13670968097894472525

`A117494(n+1)-A001221(n+1)`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A402739

/-- `A117494(n+1)-A001221(n+1)` -/
def P13670968097894472525.Spec : Prop :=
  ∀ n, P13670968097894472525.a n = A402739 (n + 1)

theorem P13670968097894472525.correct : P13670968097894472525.Spec := by
  intro n
  simp only [A402739, Nat.add_sub_cancel]

end A402739

/-! ## A402739.P14719120560017038884

`A087625(n+1)-A087624(n+1)`
-/

namespace A402739.P14719120560017038884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087625 (n + 1) - A087624 (n + 1)

end

end A402739.P14719120560017038884

namespace A402739

/-- `A087625(n+1)-A087624(n+1)` -/
def P14719120560017038884.Spec : Prop :=
  ∀ n, P14719120560017038884.a n = A402739 (n + 1)

end A402739

/-! ## A402739.P9567570650107456298

`A349338(n+1)-A057859(n+1)`
-/

namespace A402739.P9567570650107456298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349338 (n + 1) - A057859 (n + 1)

end

end A402739.P9567570650107456298

namespace A402739

/-- `A349338(n+1)-A057859(n+1)` -/
def P9567570650107456298.Spec : Prop :=
  ∀ n, P9567570650107456298.a n = A402739 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9567570650107456298.correct : P9567570650107456298.Spec := by
  sequence_tactic Tactics.unfold_references [A402739] [A402739.P9567570650107456298.a, A402739.P13670968097894472525.a] [A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A057859, A057859.P5441024818850006693.a, A117494, A117494.P1126005537575162480.f1, A117494.P1126005537575162480.a, A349338, A349338.P1568544451792940700.a, A000010, A000010.P4673923239450215316.a, A010051, A010051.P2964579406648181973.f1, A010051.P2964579406648181973.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a] {features := ["choose"]}

end A402739

/-! ## A402739.P15772027390927376743

`∑{d}[n+1, A010051(#)*A109606((n+1)/#)]`
-/

namespace A402739.P15772027390927376743
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A010051 d * A109606 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A402739.P15772027390927376743

namespace A402739

/-- `∑{d}[n+1, A010051(#)*A109606((n+1)/#)]` -/
def P15772027390927376743.Spec : Prop :=
  ∀ n, P15772027390927376743.a n = A402739 (n + 1)

end A402739

/-! ## A402739.P9677884359017659672

`∑{d}[n+1, A049820(#)*A143519((n+1)/#)]`
-/

namespace A402739.P9677884359017659672
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A049820 d * A143519 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A402739.P9677884359017659672

namespace A402739

/-- `∑{d}[n+1, A049820(#)*A143519((n+1)/#)]` -/
def P9677884359017659672.Spec : Prop :=
  ∀ n, P9677884359017659672.a n = A402739 (n + 1)

end A402739

/-! ## A402739.P152440900012831583

`∑{d}[n+1, A392285(#)*A402704((n+1)/#)]`
-/

namespace A402739.P152440900012831583
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A392285 d * A402704 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A402739.P152440900012831583

namespace A402739

/-- `∑{d}[n+1, A392285(#)*A402704((n+1)/#)]` -/
def P152440900012831583.Spec : Prop :=
  ∀ n, P152440900012831583.a n = A402739 (n + 1)

end A402739

/-! ## A402739.P15786000457613564624

`A087625(n+1)-A001221(n+1)*A005171(n+1)`
-/

namespace A402739.P15786000457613564624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087625 (n + 1) - A001221 (n + 1) * A005171 (n + 1)

end

end A402739.P15786000457613564624

namespace A402739

/-- `A087625(n+1)-A001221(n+1)*A005171(n+1)` -/
def P15786000457613564624.Spec : Prop :=
  ∀ n, P15786000457613564624.a n = A402739 (n + 1)

end A402739

/-!
# A402740: Minimum value of (number of 1's) - (number of multiplication signs) over all expressions for n built from 1's using + and *.

The programs for A402740, there is no canonical definition to state claims against.
-/

/-! ## A402740.P14499772396988312811

`A117498(n+1)+1`
-/

namespace A402740.P14499772396988312811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117498 (n + 1) + 1

end

end A402740.P14499772396988312811

/-! ## A402740.P16027846310940596036

`A117498(A005843(n+1))`
-/

namespace A402740.P16027846310940596036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117498 (A005843 (n + 1)).toNat

end

end A402740.P16027846310940596036

/-!
# A402741: Sum of the numbers k < n not dividing n such that gcd(n,k) is prime.

The programs for A402741, the canonical program `A402741.P8249573663647659977` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A402741 has offset 1).

The definition of A402741 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A402741.P8249573663647659977

`A390801(n+1)-A008472(n+1)`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A402741

/-- `A390801(n+1)-A008472(n+1)` -/
def P8249573663647659977.Spec : Prop :=
  ∀ n, P8249573663647659977.a n = A402741 (n + 1)

theorem P8249573663647659977.correct : P8249573663647659977.Spec := by
  intro n
  simp only [A402741, Nat.add_sub_cancel]

end A402741

/-!
# A402748: Smallest k such that the Jacobsthal function (A048669) of the k-th primorial (A002110) exceeds 2n.

The programs for A402748, there is no canonical definition to state claims against.
-/

/-! ## A402748.P15476238446903548201

`fp[A072752(n+2)]+2`
-/

namespace A402748.P15476238446903548201
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072752 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 2

end

end A402748.P15476238446903548201

/-! ## A402748.P16674852738939646177

`A130239(A025084(n+1))`
-/

namespace A402748.P16674852738939646177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130239 (A025084 (n + 1)).toNat

end

end A402748.P16674852738939646177

/-! ## A402748.P13578239292029383566

`A329195(A100391(n+2))`
-/

namespace A402748.P13578239292029383566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329195 (A100391 (n + 2)).toNat

end

end A402748.P13578239292029383566

/-!
# A402755: Continued fraction expansion of Sum_{k>=0} 1/2^Fibonacci(2*k) (A403130).

The programs for A402755, there is no canonical definition to state claims against.
-/

/-! ## A402755.P12975717788447496746

`A339696(A347589(n))`
-/

namespace A402755.P12975717788447496746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339696 (A347589 n).toNat

end

end A402755.P12975717788447496746

/-! ## A402755.P6271089779530280695

`A329129(A387398(n))`
-/

namespace A402755.P6271089779530280695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329129 (A387398 n).toNat

end

end A402755.P6271089779530280695

/-! ## A402755.P9092306722252033693

`A331024(A106361(n+2))`
-/

namespace A402755.P9092306722252033693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331024 (A106361 (n + 2)).toNat

end

end A402755.P9092306722252033693

/-!
# A402758: Expansion of g.f. F^8, where F = g.f. for A028959.

The programs for A402758, there is no canonical definition to state claims against.
-/

/-! ## A402758.P18207503115591513210

`∑{#}[n, A028660(#)*A028660(n-#)]`
-/

namespace A402758.P18207503115591513210
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A028660 k * A028660 (n - k)

end

end A402758.P18207503115591513210

/-!
# A402759: Number of maximal runs of consecutive nonzero entries in row n of Pascal's triangle read modulo 3.

The programs for A402759, there is no canonical definition to state claims against.
-/

/-! ## A402759.P1884227791053449630

`A333145(A101278(n+1))`
-/

namespace A402759.P1884227791053449630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333145 (A101278 (n + 1)).toNat

end

end A402759.P1884227791053449630

/-!
# A402763: Pythagorean primes p for which the legs u and v of the primitive Pythagorean triangle with hypotenuse p give another Pythagorean prime q = u^4 - u^2*v^2 + v^4.

The programs for A402763, there is no canonical definition to state claims against.
-/

/-! ## A402763.P2573076898166586757

`A098085(A138938(n+1))`
-/

namespace A402763.P2573076898166586757
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098085 (A138938 (n + 1)).toNat

end

end A402763.P2573076898166586757

/-!
# A402764: Sum of the fourth powers of the legs minus the square of their product: a(n) = u^4 - u^2*v^2 + v^4, where u and v are the legs of the primitive Pythagorean triangle with hypotenuse A002144(n).

The programs for A402764, there is no canonical definition to state claims against.
-/

/-! ## A402764.P15791909981028938660

`(3*A400364(n+1)-A002144(n+1)^4)/2`
-/

namespace A402764.P15791909981028938660
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 * A400364 (n + 1) - A002144 (n + 1) ^ 4 : ℚ) / 2

end

end A402764.P15791909981028938660

/-! ## A402764.P18407257115469133542

`A002365(n+1)^4-A002365(n+1)²*A002366(n+1)²+A002366(n+1)^4`
-/

namespace A402764.P18407257115469133542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002365 (n + 1) ^ 4 - A002365 (n + 1) ^ 2 * A002366 (n + 1) ^ 2 + A002366 (n + 1) ^ 4

end

end A402764.P18407257115469133542

/-! ## A402764.P1416572557834029826

`A402765(n+1)/A002144(n+1)`
-/

namespace A402764.P1416572557834029826
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A402765 (n + 1) : ℚ) / (A002144 (n + 1) : ℚ)

end

end A402764.P1416572557834029826

/-! ## A402764.P10336281483098455167

`A400364(n+1)*A402765(n+1)/A400365(n+1)`
-/

namespace A402764.P10336281483098455167
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A400364 (n + 1) * A402765 (n + 1) : ℚ) / (A400365 (n + 1) : ℚ)

end

end A402764.P10336281483098455167

/-!
# A402765: Square roots of the central entries in a six-square 3 X 3 magic-square construction from Pythagorean primes using the sum of the fourth powers of the legs minus the square of their product.

The programs for A402765, there is no canonical definition to state claims against.
-/

/-! ## A402765.P15325607298302413647

`A002144(n+1)*A402764(n+1)`
-/

namespace A402765.P15325607298302413647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002144 (n + 1) * A402764 (n + 1)

end

end A402765.P15325607298302413647

/-! ## A402765.P11134466826378949571

`(3*A400365(n+1)-A002144(n+1)^5)/2`
-/

namespace A402765.P11134466826378949571
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 * A400365 (n + 1) - A002144 (n + 1) ^ 5 : ℚ) / 2

end

end A402765.P11134466826378949571

/-! ## A402765.P14728324975530178719

`A400365(n+1)*A402764(n+1)/A400364(n+1)`
-/

namespace A402765.P14728324975530178719
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A400365 (n + 1) * A402764 (n + 1) : ℚ) / (A400364 (n + 1) : ℚ)

end

end A402765.P14728324975530178719

/-! ## A402765.P5664438947315294395

`A402008(n+1)*A402764(n+1)/A402007(n+1)`
-/

namespace A402765.P5664438947315294395
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A402008 (n + 1) * A402764 (n + 1) : ℚ) / (A402007 (n + 1) : ℚ)

end

end A402765.P5664438947315294395

/-! ## A402765.P1148741264865267877

`A002313(n+2)*A402764(n+1)`
-/

namespace A402765.P1148741264865267877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002313 (n + 2) * A402764 (n + 1)

end

end A402765.P1148741264865267877

/-!
# A402766: Sum of the numbers k < n not dividing n such that gcd(n,k) is divisible by a square > 1.

The programs for A402766, the canonical program `A402766.P12420765556334879267` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A402766 has offset 1).

The definition of A402766 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A402766.P12420765556334879267

`A024816(n+1)-A402706(n+1)`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A402766

/-- `A024816(n+1)-A402706(n+1)` -/
def P12420765556334879267.Spec : Prop :=
  ∀ n, P12420765556334879267.a n = A402766 (n + 1)

theorem P12420765556334879267.correct : P12420765556334879267.Spec := by
  intro n
  simp only [A402766, Nat.add_sub_cancel]

end A402766

/-! ## A402766.P9020504464514498750

`A402768(n+1)-A162296(n+1)`
-/

namespace A402766.P9020504464514498750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402768 (n + 1) - A162296 (n + 1)

end

end A402766.P9020504464514498750

namespace A402766

/-- `A402768(n+1)-A162296(n+1)` -/
def P9020504464514498750.Spec : Prop :=
  ∀ n, P9020504464514498750.a n = A402766 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9020504464514498750.correct : P9020504464514498750.Spec := by
  sequence_tactic Tactics.unfold_references [A402766] [A402766.P9020504464514498750.a, A402766.P12420765556334879267.a] [A024816, A024816.P7425508905437877161.f1, A024816.P7425508905437877161.f2, A024816.P7425508905437877161.a, A162296, A162296.P12828981685556826858.f1, A162296.P12828981685556826858.f2, A162296.P12828981685556826858.a, A402706, A402706.P5104593141550327270.a, A402768, A402768.P7689329672576552421.a, A048250, A048250.P17960441032552816313.f1, A048250.P17960441032552816313.a, A390806, A390806.P17797365199190271958.a, A008966, A008966.P18444031257857153223.f1, A008966.P18444031257857153223.a, A063659, A063659.P17976112420004081821.a, A063658, A063658.P2835377320300210005.f1, A063658.P2835377320300210005.a] {features := ["choose"]}

end A402766

/-! ## A402766.P1452410406924156596

`∑{#}[n, (#+1)*(1-A008683(gcd(n+1, #+1))²)*(ceil((n+1)/(#+1))-floor((n+1)/(#+1)))]`
-/

namespace A402766.P1452410406924156596
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (k + 1 : ℤ) * (1 - A008683 (Nat.gcd (n + 1) (k + 1)) ^ 2) * (⌈(n + 1 : ℚ) / (k + 1 : ℚ)⌉ - ⌊(n + 1 : ℚ) / (k + 1 : ℚ)⌋)

end

end A402766.P1452410406924156596

namespace A402766

/-- `∑{#}[n, (#+1)*(1-A008683(gcd(n+1, #+1))²)*(ceil((n+1)/(#+1))-floor((n+1)/(#+1)))]` -/
def P1452410406924156596.Spec : Prop :=
  ∀ n, P1452410406924156596.a n = A402766 (n + 1)

end A402766

/-! ## A402766.P17554602997736776414

`A000217(n+1)-(A390806(n+1)+A162296(n+1))`
-/

namespace A402766.P17554602997736776414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (n + 1) - (A390806 (n + 1) + A162296 (n + 1))

end

end A402766.P17554602997736776414

namespace A402766

/-- `A000217(n+1)-(A390806(n+1)+A162296(n+1))` -/
def P17554602997736776414.Spec : Prop :=
  ∀ n, P17554602997736776414.a n = A402766 (n + 1)

end A402766

/-! ## A402766.P6323208119500591214

`and(A250324(n+1), A403583(n+1))`
-/

namespace A402766.P6323208119500591214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A250324 (n + 1)) (A403583 (n + 1))

end

end A402766.P6323208119500591214

namespace A402766

/-- `and(A250324(n+1), A403583(n+1))` -/
def P6323208119500591214.Spec : Prop :=
  ∀ n, P6323208119500591214.a n = A402766 (n + 1)

end A402766

/-!
# A402768: Sum of the numbers k in [1..n] such that gcd(n,k) is divisible by a square > 1.

The programs for A402768, the canonical program `A402768.P7689329672576552421` is in `Seq.B008.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A402768 has offset 1).

The definition of A402768 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A402768.P7689329672576552421

`A162296(n+1)+A402766(n+1)`

The canonical program, it is in `Seq.B008.C001`.
-/

namespace A402768

/-- `A162296(n+1)+A402766(n+1)` -/
def P7689329672576552421.Spec : Prop :=
  ∀ n, P7689329672576552421.a n = A402768 (n + 1)

theorem P7689329672576552421.correct : P7689329672576552421.Spec := by
  intro n
  simp only [A402768, Nat.add_sub_cancel]

end A402768

/-! ## A402768.P12350612005763288526

`A000217(n+1)-A390806(n+1)`
-/

namespace A402768.P12350612005763288526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (n + 1) - A390806 (n + 1)

end

end A402768.P12350612005763288526

namespace A402768

/-- `A000217(n+1)-A390806(n+1)` -/
def P12350612005763288526.Spec : Prop :=
  ∀ n, P12350612005763288526.a n = A402768 (n + 1)

end A402768

/-! ## A402768.P9296990565115673873

`1/2*∑{d}[n+1, A000010(#)*(n+2-(n+1+A008683(n+1)²)*A008683((n+1)/#)²)]`
-/

namespace A402768.P9296990565115673873
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 2 * ((∑ d ∈ Nat.divisors (f1 n), A000010 d * ((n + 2 : ℤ) - ((n + 1 : ℤ) + A008683 (n + 1) ^ 2) * A008683 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat ^ 2) : ℤ) : ℚ)

end

end A402768.P9296990565115673873

namespace A402768

/-- `1/2*∑{d}[n+1, A000010(#)*(n+2-(n+1+A008683(n+1)²)*A008683((n+1)/#)²)]` -/
def P9296990565115673873.Spec : Prop :=
  ∀ n, P9296990565115673873.a n = (A402768 (n + 1) : ℚ)

end A402768

/-! ## A402768.P1254215963903620063

`∑{#}[n, (#+1)*(1-A008683(gcd(n+1, #+1))²)]`
-/

namespace A402768.P1254215963903620063
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (k + 1 : ℤ) * (1 - A008683 (Nat.gcd (n + 1) (k + 1)) ^ 2)

end

end A402768.P1254215963903620063

namespace A402768

/-- `∑{#}[n, (#+1)*(1-A008683(gcd(n+1, #+1))²)]` -/
def P1254215963903620063.Spec : Prop :=
  ∀ n, P1254215963903620063.a n = A402768 (n + 1)

end A402768

/-! ## A402768.P17306348964189026225

`∑[n+1]-A390806(n+1)`
-/

namespace A402768.P17306348964189026225
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A390806 (n + 1)

end

end A402768.P17306348964189026225

namespace A402768

/-- `∑[n+1]-A390806(n+1)` -/
def P17306348964189026225.Spec : Prop :=
  ∀ n, P17306348964189026225.a n = A402768 (n + 1)

end A402768

/-! ## A402768.P17853629897690672338

`A253145(n)%A390806(n+1)`
-/

namespace A402768.P17853629897690672338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A253145 n) (A390806 (n + 1))

end

end A402768.P17853629897690672338

namespace A402768

/-- `A253145(n)%A390806(n+1)` -/
def P17853629897690672338.Spec : Prop :=
  ∀ n, P17853629897690672338.a n = A402768 (n + 1)

end A402768

/-! ## A402768.P6450676877639724256

`A162296(n+1)+A024816(n+1)-A402706(n+1)`
-/

namespace A402768.P6450676877639724256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162296 (n + 1) + A024816 (n + 1) - A402706 (n + 1)

end

end A402768.P6450676877639724256

namespace A402768

/-- `A162296(n+1)+A024816(n+1)-A402706(n+1)` -/
def P6450676877639724256.Spec : Prop :=
  ∀ n, P6450676877639724256.a n = A402768 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6450676877639724256.correct : P6450676877639724256.Spec := by
  sequence_tactic Tactics.unfold_references [A402768] [A402768.P6450676877639724256.a, A402768.P7689329672576552421.a] [A024816, A024816.P7425508905437877161.f1, A024816.P7425508905437877161.f2, A024816.P7425508905437877161.a, A162296, A162296.P12828981685556826858.f1, A162296.P12828981685556826858.f2, A162296.P12828981685556826858.a, A402706, A402706.P5104593141550327270.a, A402766, A402766.P12420765556334879267.a, A048250, A048250.P17960441032552816313.f1, A048250.P17960441032552816313.a, A390806, A390806.P17797365199190271958.a, A008966, A008966.P18444031257857153223.f1, A008966.P18444031257857153223.a, A063659, A063659.P17976112420004081821.a, A063658, A063658.P2835377320300210005.f1, A063658.P2835377320300210005.a] {features := ["choose"]}

end A402768

/-!
# A402769: Powerful numbers that are not products of primorials.

The programs for A402769, there is no canonical definition to state claims against.
-/

/-! ## A402769.P3561414825875201105

`∪[A319165(n+1), A369636(n+1)]`
-/

namespace A402769.P3561414825875201105
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319165 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369636 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A402769.P3561414825875201105

/-! ## A402769.P9888406766228668603

`∪[A319152(n+1), A369636(n+1)]`
-/

namespace A402769.P9888406766228668603
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319152 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369636 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A402769.P9888406766228668603

/-! ## A402769.P14474832276272421309

`filter[A369361(n+1), A112526(#)]`
-/

namespace A402769.P14474832276272421309
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369361 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A112526 (f1 j).toNat = 1) n)

end

end A402769.P14474832276272421309

/-! ## A402769.P16380331630559797402

`∩[A001694(n+1), A369361(n+1)]`
-/

namespace A402769.P16380331630559797402
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001694 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369361 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402769.P16380331630559797402

/-! ## A402769.P3290005728884192953

`∩[A111706(n+1), A325359(n+1)]`
-/

namespace A402769.P3290005728884192953
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111706 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325359 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402769.P3290005728884192953

/-!
# A402770: Numbers k = p * q^m, where q = prime(i), i >= 1, m >= 0, for either p = 1 or p = prime(i-1) if i > 1.

The programs for A402770, there is no canonical definition to state claims against.
-/

/-! ## A402770.P6581904980120541012

`∪[A000961(n+1), A402080(n+1)]`
-/

namespace A402770.P6581904980120541012
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000961 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402080 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A402770.P6581904980120541012

/-! ## A402770.P5958825357183423268

`∪[A225657(n+1), A402080(n+1)]`
-/

namespace A402770.P5958825357183423268
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225657 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402080 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A402770.P5958825357183423268

/-! ## A402770.P1762579179072471704

`filter[A361232(n+1), A137794(#)]`
-/

namespace A402770.P1762579179072471704
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361232 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A137794 (f1 j).toNat = 1) n)

end

end A402770.P1762579179072471704

/-! ## A402770.P9687032445865156078

`∩[A073491(n+1), A361232(n+1)]`
-/

namespace A402770.P9687032445865156078
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073491 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361232 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402770.P9687032445865156078

/-! ## A402770.P7193030554387321690

`∩[A133810(n+1), A361232(n+1)]`
-/

namespace A402770.P7193030554387321690
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133810 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361232 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402770.P7193030554387321690

/-!
# A402771: Rightmost entry in the n-th row of A032531, read as a triangle.

The programs for A402771, there is no canonical definition to state claims against.
-/

/-! ## A402771.P6827494509500611963

`A032531(∑[n]+n)`
-/

namespace A402771.P6827494509500611963
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032531 (∑ j ∈ Finset.range (n + 1), f1 j + n)

end

end A402771.P6827494509500611963

/-! ## A402771.P1021766697539057602

`A093955(A223480(n+1))`
-/

namespace A402771.P1021766697539057602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093955 (A223480 (n + 1)).toNat

end

end A402771.P1021766697539057602

/-! ## A402771.P5181995820116463098

`A030353(A259593(n+1))`
-/

namespace A402771.P5181995820116463098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030353 (A259593 (n + 1)).toNat

end

end A402771.P5181995820116463098

/-!
# A402772: Records in A398608.

The programs for A402772, there is no canonical definition to state claims against.
-/

/-! ## A402772.P6476385783816395588

`A398608(A402773(n+1))`
-/

namespace A402772.P6476385783816395588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398608 (A402773 (n + 1)).toNat

end

end A402772.P6476385783816395588

/-!
# A402775: a(n) = gcd(x(n)+1, y(n)+1), where (x(n), y(n)) is the n-th point (n >= 0) of the Peano space-filling curve on the nonnegative integer lattice.

The programs for A402775, there is no canonical definition to state claims against.
-/

/-! ## A402775.P3537314909047983317

`gcd(A163528(n)+1, A163529(n)+1)`
-/

namespace A402775.P3537314909047983317
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A163528 n + 1) (A163529 n + 1)

end

end A402775.P3537314909047983317

/-! ## A402775.P2425079628060768030

`A003989(A163339(n+1))`
-/

namespace A402775.P2425079628060768030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003989 (A163339 (n + 1)).toNat

end

end A402775.P2425079628060768030

/-! ## A402775.P6409709598074004674

`A322482(A163341(n+1))`
-/

namespace A402775.P6409709598074004674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322482 (A163341 (n + 1)).toNat

end

end A402775.P6409709598074004674

/-! ## A402775.P14408649477032488486

`A280801(A009870(n+1))`
-/

namespace A402775.P14408649477032488486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280801 (A009870 (n + 1)).toNat

end

end A402775.P14408649477032488486

/-! ## A402775.P3464711544201327041

`A328050(A292915(n))`
-/

namespace A402775.P3464711544201327041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328050 (A292915 n).toNat

end

end A402775.P3464711544201327041

/-!
# A402777: a(n) is the smallest k such that A384128(k) = n.

The programs for A402777, there is no canonical definition to state claims against.
-/

/-! ## A402777.P10192636396805677446

`fo[A384128(n+1)]+1`
-/

namespace A402777.P10192636396805677446
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384128 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A402777.P10192636396805677446

/-!
# A402778: Sum of the integers k from 1 to n such that gcd(n, k) is a cube.

The programs for A402778, the canonical program `A402778.P17255926788590829495` is in `Seq.B001.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A402778 has offset 1).

The definition of A402778 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A402778.P2286380540392776271

`(n+1)*(A010057(n+1)+A078429(n+1))/2`
-/

namespace A402778.P2286380540392776271
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℤ) * (A010057 (n + 1) + A078429 (n + 1)) : ℚ) / 2

end

end A402778.P2286380540392776271

namespace A402778

/-- `(n+1)*(A010057(n+1)+A078429(n+1))/2` -/
def P2286380540392776271.Spec : Prop :=
  ∀ n, P2286380540392776271.a n = (A402778 (n + 1) : ℚ)

end A402778

/-! ## A402778.P17255926788590829495

`∑{#}[n, A010057(gcd(n+1, #+1))*(#+1)]`

The canonical program, it is in `Seq.B001.C015`.
-/

namespace A402778

/-- `∑{#}[n, A010057(gcd(n+1, #+1))*(#+1)]` -/
def P17255926788590829495.Spec : Prop :=
  ∀ n, P17255926788590829495.a n = A402778 (n + 1)

theorem P17255926788590829495.correct : P17255926788590829495.Spec := by
  intro n
  simp only [A402778, Nat.add_sub_cancel]

end A402778

/-! ## A402778.P4013016823856821830

`A402780(A187829(n+1))`
-/

namespace A402778.P4013016823856821830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402780 (A187829 (n + 1)).toNat

end

end A402778.P4013016823856821830

namespace A402778

/-- `A402780(A187829(n+1))` -/
def P4013016823856821830.Spec : Prop :=
  ∀ n, P4013016823856821830.a n = A402778 (n + 1)

end A402778

/-! ## A402778.P5096186138875017206

`A402780(A077168(n))`
-/

namespace A402778.P5096186138875017206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402780 (A077168 n).toNat

end

end A402778.P5096186138875017206

namespace A402778

/-- `A402780(A077168(n))` -/
def P5096186138875017206.Spec : Prop :=
  ∀ n, P5096186138875017206.a n = A402778 (n + 1)

end A402778

/-! ## A402778.P2697853573139525783

`A350656(A402780(n+1))`
-/

namespace A402778.P2697853573139525783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350656 (A402780 (n + 1)).toNat

end

end A402778.P2697853573139525783

namespace A402778

/-- `A350656(A402780(n+1))` -/
def P2697853573139525783.Spec : Prop :=
  ∀ n, P2697853573139525783.a n = A402778 (n + 1)

end A402778

/-!
# A402779: Sum of the integers k from 1 to n such that gcd(n, k) is a powerful number.

The programs for A402779, the canonical program `A402779.P13375219445489660330` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A402779 has offset 1).

The definition of A402779 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A402779.P191028708108914914

`(n+1)*(A112526(n+1)+A384039(n+1))/2`
-/

namespace A402779.P191028708108914914
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℤ) * (A112526 (n + 1) + A384039 (n + 1)) : ℚ) / 2

end

end A402779.P191028708108914914

namespace A402779

/-- `(n+1)*(A112526(n+1)+A384039(n+1))/2` -/
def P191028708108914914.Spec : Prop :=
  ∀ n, P191028708108914914.a n = (A402779 (n + 1) : ℚ)

end A402779

/-! ## A402779.P13375219445489660330

`∑{#}[n, A112526(gcd(n+1, #+1))*(#+1)]`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A402779

/-- `∑{#}[n, A112526(gcd(n+1, #+1))*(#+1)]` -/
def P13375219445489660330.Spec : Prop :=
  ∀ n, P13375219445489660330.a n = A402779 (n + 1)

theorem P13375219445489660330.correct : P13375219445489660330.Spec := by
  intro n
  simp only [A402779, Nat.add_sub_cancel]

end A402779

/-!
# A402781: Sum of the integers k from 1 to n such that gcd(n, k) is an exponentially odd number.

The programs for A402781, the canonical program `A402781.P10085990712618087072` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A402781 has offset 1).

The definition of A402781 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A402781.P1771895185228730699

`(n+1)*(A295316(n+1)+A384041(n+1))/2`
-/

namespace A402781.P1771895185228730699
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℤ) * (A295316 (n + 1) + A384041 (n + 1)) : ℚ) / 2

end

end A402781.P1771895185228730699

namespace A402781

/-- `(n+1)*(A295316(n+1)+A384041(n+1))/2` -/
def P1771895185228730699.Spec : Prop :=
  ∀ n, P1771895185228730699.a n = (A402781 (n + 1) : ℚ)

end A402781

/-! ## A402781.P10085990712618087072

`∑{#}[n, A295316(gcd(n+1, #+1))*(#+1)]`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A402781

/-- `∑{#}[n, A295316(gcd(n+1, #+1))*(#+1)]` -/
def P10085990712618087072.Spec : Prop :=
  ∀ n, P10085990712618087072.a n = A402781 (n + 1)

theorem P10085990712618087072.correct : P10085990712618087072.Spec := by
  intro n
  simp only [A402781, Nat.add_sub_cancel]

end A402781

/-!
# A402786: Records in A402487.

The programs for A402786, there is no canonical definition to state claims against.
-/

/-! ## A402786.P4818312331900822762

`A402487(A402787(n+1))`
-/

namespace A402786.P4818312331900822762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402487 (A402787 (n + 1)).toNat

end

end A402786.P4818312331900822762

/-! ## A402786.P14956785288854809842

`record[A402487(n+2)]`
-/

namespace A402786.P14956785288854809842
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402487 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A402786.P14956785288854809842

/-!
# A402787: Positions of records in A402487.

The programs for A402787, there is no canonical definition to state claims against.
-/

/-! ## A402787.P14651903025301436120

`filter[A114391(n+2), A342025(#)]`
-/

namespace A402787.P14651903025301436120
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114391 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A342025 (f1 j).toNat = 1) n)

end

end A402787.P14651903025301436120

/-! ## A402787.P11892020586752595820

`filter[A166935(n+2), A354188(#)]`
-/

namespace A402787.P11892020586752595820
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166935 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354188 (f1 j).toNat = 1) n)

end

end A402787.P11892020586752595820

/-! ## A402787.P1511883428596415260

`filter[A166935(n+2), A354193(#)]`
-/

namespace A402787.P1511883428596415260
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166935 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354193 (f1 j).toNat = 1) n)

end

end A402787.P1511883428596415260

/-! ## A402787.P7194045946776726543

`filter[A291719(n+2), A342025(#)]`
-/

namespace A402787.P7194045946776726543
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291719 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A342025 (f1 j).toNat = 1) n)

end

end A402787.P7194045946776726543

/-! ## A402787.P3654680211241334857

`filter[A291719(n+2), A354188(#)]`
-/

namespace A402787.P3654680211241334857
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291719 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354188 (f1 j).toNat = 1) n)

end

end A402787.P3654680211241334857

/-!
# A402788: Triangle read by rows: row n is the lexicographically earliest n-building skyline such that each building of height h sees exactly h other buildings in total to its left and right.

The programs for A402788, there is no canonical definition to state claims against.
-/

/-! ## A402788.P8168554922965678387

`A072273(A038229(n))`
-/

namespace A402788.P8168554922965678387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072273 (A038229 n).toNat

end

end A402788.P8168554922965678387

/-! ## A402788.P10807934898572745978

`A130635(A115292(n))`
-/

namespace A402788.P10807934898572745978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130635 (A115292 n).toNat

end

end A402788.P10807934898572745978

/-! ## A402788.P17080627342350221949

`A037870(A257610(n))`
-/

namespace A402788.P17080627342350221949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037870 (A257610 n).toNat

end

end A402788.P17080627342350221949

/-! ## A402788.P8562097322252329905

`A072086(A257612(n))`
-/

namespace A402788.P8562097322252329905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072086 (A257612 n).toNat

end

end A402788.P8562097322252329905

/-! ## A402788.P400275198190283558

`A078349(A257606(n))`
-/

namespace A402788.P400275198190283558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078349 (A257606 n).toNat

end

end A402788.P400275198190283558

/-!
# A402789: Row sums of triangle A402788.

The programs for A402789, there is no canonical definition to state claims against.
-/

/-! ## A402789.P8260057324306449032

`∑{#}[n, A402788(C(n+1, 2)+#+1)]`
-/

namespace A402789.P8260057324306449032
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A402788 (Nat.choose (n + 1) 2 + (k + 1))

end

end A402789.P8260057324306449032

/-! ## A402789.P2278761397999725305

`2*A402795(n+1)`
-/

namespace A402789.P2278761397999725305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A402795 (n + 1)

end

end A402789.P2278761397999725305

/-! ## A402789.P10414714752075139187

`A005843(A402795(n+1))`
-/

namespace A402789.P10414714752075139187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A402795 (n + 1)).toNat

end

end A402789.P10414714752075139187

/-! ## A402789.P17138649454271031739

`eq[A130461(n), A356948(n+1)]`
-/

namespace A402789.P17138649454271031739
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130461 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356948 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A402789.P17138649454271031739

/-! ## A402789.P12883627002285746467

`eq[A225631(n), A356948(n+1)]`
-/

namespace A402789.P12883627002285746467
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225631 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356948 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A402789.P12883627002285746467

/-!
# A402795: Number of mutually visible pairs of buildings in the lexicographically earliest n-building skyline (row n of A402788) where each building of height h sees exactly h other buildings in total to its left and right.

The programs for A402795, there is no canonical definition to state claims against.
-/

/-! ## A402795.P208778219550998381

`A402789(n+1)/2`
-/

namespace A402795.P208778219550998381
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A402789 (n + 1) : ℚ) / 2

end

end A402795.P208778219550998381

/-! ## A402795.P5179976632460403788

`A001281(A402789(n+1))`
-/

namespace A402795.P5179976632460403788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A402789 (n + 1)).toNat

end

end A402795.P5179976632460403788

/-!
# A402796: a(n) = p(13*n + 6), where p(k) is the number of partitions of k.

The programs for A402796, there is no canonical definition to state claims against.
-/

/-! ## A402796.P17808101958527652046

`A000041(13*n+6)`
-/

namespace A402796.P17808101958527652046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (13 * n + 6)

end

end A402796.P17808101958527652046

/-!
# A402798: a(n) = A276085(n) mod A071773(n), where A276085 is fully additive with a(p) = p#/p, and A071773(n) is the squarefree kernel (rad) of the largest square dividing n.

The programs for A402798, the canonical program `A402798.P6475704141525311238` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A402798 has offset 1).

The definition of A402798 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A276085, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A402798.P6475704141525311238

`A276085(n+1)%A071773(n+1)`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A402798

/-- `A276085(n+1)%A071773(n+1)` -/
def P6475704141525311238.Spec : Prop :=
  ∀ n, P6475704141525311238.a n = A402798 (n + 1)

theorem P6475704141525311238.correct : P6475704141525311238.Spec := by
  intro n
  simp only [A402798, Nat.add_sub_cancel]

end A402798

/-! ## A402798.P4355568506090838334

`and(A259169(n), A309395(n+1))`
-/

namespace A402798.P4355568506090838334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A259169 n) (A309395 (n + 1))

end

end A402798.P4355568506090838334

namespace A402798

/-- `and(A259169(n), A309395(n+1))` -/
def P4355568506090838334.Spec : Prop :=
  ∀ n, P4355568506090838334.a n = A402798 (n + 1)

end A402798

/-! ## A402798.P14726322207195832378

`and(A271822(n+1), A309395(n+1))`
-/

namespace A402798.P14726322207195832378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A271822 (n + 1)) (A309395 (n + 1))

end

end A402798.P14726322207195832378

namespace A402798

/-- `and(A271822(n+1), A309395(n+1))` -/
def P14726322207195832378.Spec : Prop :=
  ∀ n, P14726322207195832378.a n = A402798 (n + 1)

end A402798

/-! ## A402798.P2907316952467071278

`and(A037186(n+1), A309395(n+1))`
-/

namespace A402798.P2907316952467071278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A037186 (n + 1)) (A309395 (n + 1))

end

end A402798.P2907316952467071278

namespace A402798

/-- `and(A037186(n+1), A309395(n+1))` -/
def P2907316952467071278.Spec : Prop :=
  ∀ n, P2907316952467071278.a n = A402798 (n + 1)

end A402798

/-! ## A402798.P4397027682084029864

`and(A291611(n+1), A309395(n+1))`
-/

namespace A402798.P4397027682084029864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A291611 (n + 1)) (A309395 (n + 1))

end

end A402798.P4397027682084029864

namespace A402798

/-- `and(A291611(n+1), A309395(n+1))` -/
def P4397027682084029864.Spec : Prop :=
  ∀ n, P4397027682084029864.a n = A402798 (n + 1)

end A402798

