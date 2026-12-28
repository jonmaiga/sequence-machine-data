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
import Seq.B000.C014
import Seq.B000.C015
import Seq.B000.C016
import Seq.B000.C017
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C023
import Seq.B000.C027
import Seq.B000.C029
import Seq.B000.C031
import Seq.B000.C033
import Seq.B000.C039
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C050
import Seq.B000.C053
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
import Tactics.Generated.keepers_merged_references
import Tactics.Generated.unfold_grind_references
import Tactics.Generated.unfold_ring
import Tactics.recursion_induction_references
import Tactics.unfold_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A340700: Lower of a pair of adjacent perfect powers, both with exponents > 2.

The programs for A340700, there is no canonical definition to state claims against.
-/

/-! ## A340700.P1638203472225855907

`A340701(n+1)-A340706(n+1)`
-/

namespace A340700.P1638203472225855907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340701 (n + 1) - A340706 (n + 1)

end

end A340700.P1638203472225855907

/-! ## A340700.P17842042131839733922

`A340702(n+1)^A340704(n+1)`
-/

namespace A340700.P17842042131839733922
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A340702 (n + 1) : ℚ) ^ (A340704 (n + 1) : ℤ)

end

end A340700.P17842042131839733922

/-! ## A340700.P1252832686131203264

`A340703(n+1)^A340705(n+1)-A340706(n+1)`
-/

namespace A340700.P1252832686131203264
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A340703 (n + 1) : ℚ) ^ (A340705 (n + 1) : ℤ) - (A340706 (n + 1) : ℚ)

end

end A340700.P1252832686131203264

/-!
# A340701: Upper of a pair of adjacent perfect powers, both with exponents > 2.

The programs for A340701, there is no canonical definition to state claims against.
-/

/-! ## A340701.P9765888890494758738

`A340700(n+1)+A340706(n+1)`
-/

namespace A340701.P9765888890494758738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340700 (n + 1) + A340706 (n + 1)

end

end A340701.P9765888890494758738

/-! ## A340701.P8700041370433152903

`A340703(n+1)^A340705(n+1)`
-/

namespace A340701.P8700041370433152903
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A340703 (n + 1) : ℚ) ^ (A340705 (n + 1) : ℤ)

end

end A340701.P8700041370433152903

/-! ## A340701.P17416663286925662768

`A340706(n+1)+A340702(n+1)^A340704(n+1)`
-/

namespace A340701.P17416663286925662768
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A340706 (n + 1) : ℚ) + (A340702 (n + 1) : ℚ) ^ (A340704 (n + 1) : ℤ)

end

end A340701.P17416663286925662768

/-!
# A340702: Root of the lower member A340700 of a pair of adjacent perfect powers, both with exponents > 2.

The programs for A340702, there is no canonical definition to state claims against.
-/

/-! ## A340702.P2096715731623106547

`root(A340700(n+1), A340704(n+1))`
-/

namespace A340702.P2096715731623106547
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A340700 (n + 1) : ℝ) ^ (1 / (A340704 (n + 1) : ℝ))

end

end A340702.P2096715731623106547

/-! ## A340702.P8602562429548859896

`floor(root(A340701(n+1), A340704(n+1)))`
-/

namespace A340702.P8602562429548859896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A340701 (n + 1) : ℝ) ^ (1 / (A340704 (n + 1) : ℝ))⌋

end

end A340702.P8602562429548859896

/-! ## A340702.P13897662287882463891

`root(A340701(n+1)-A340706(n+1), A340704(n+1))`
-/

namespace A340702.P13897662287882463891
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A340701 (n + 1) - A340706 (n + 1) : ℝ) ^ (1 / (A340704 (n + 1) : ℝ))

end

end A340702.P13897662287882463891

/-! ## A340702.P14714504792708846815

`∏{p}[A340700(n+1), #]`
-/

namespace A340702.P14714504792708846815
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340700 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A340702.P14714504792708846815

/-! ## A340702.P16707115284538094859

`∏{p}[record[A340700(A137735(n))], #]`
-/

namespace A340702.P16707115284538094859
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340700 (A137735 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A340702.P16707115284538094859

/-!
# A340703: Root of the upper member A340701 of a pair of adjacent perfect powers, both with exponents > 2.

The programs for A340703, there is no canonical definition to state claims against.
-/

/-! ## A340703.P1282501580711980092

`root(A340701(1+n), A340705(n+1))`
-/

namespace A340703.P1282501580711980092
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A340701 (1 + n) : ℝ) ^ (1 / (A340705 (n + 1) : ℝ))

end

end A340703.P1282501580711980092

/-! ## A340703.P18326154549105041157

`ceil(root(A340700(n+1), A340705(n+1)))`
-/

namespace A340703.P18326154549105041157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A340700 (n + 1) : ℝ) ^ (1 / (A340705 (n + 1) : ℝ))⌉

end

end A340703.P18326154549105041157

/-! ## A340703.P15452929517401172533

`root(A340706(n+1)+A340700(n+1), A340705(n+1))`
-/

namespace A340703.P15452929517401172533
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A340706 (n + 1) + A340700 (n + 1) : ℝ) ^ (1 / (A340705 (n + 1) : ℝ))

end

end A340703.P15452929517401172533

/-! ## A340703.P2977700049001490215

`∏{p}[A000027(A340701(n+1)), #]`
-/

namespace A340703.P2977700049001490215
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (A340701 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A340703.P2977700049001490215

/-! ## A340703.P7665246648194270287

`∏{p}[A340701(A309151(n+1)), #]`
-/

namespace A340703.P7665246648194270287
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340701 (A309151 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A340703.P7665246648194270287

/-!
# A340704: Exponent of the lower member A340700 of a pair of adjacent perfect powers, both with exponents > 2.

The programs for A340704, there is no canonical definition to state claims against.
-/

/-! ## A340704.P2085980689267477822

`val(A340700(n+1), A340702(n+1))`
-/

namespace A340704.P2085980689267477822
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A340700 (n + 1)).toNat (A340702 (n + 1)).toNat

end

end A340704.P2085980689267477822

/-! ## A340704.P3209935188381336652

`val(A340701(n+1)-A340706(n+1), A340702(n+1))`
-/

namespace A340704.P3209935188381336652
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A340701 (n + 1) - A340706 (n + 1)).toNat (A340702 (n + 1)).toNat

end

end A340704.P3209935188381336652

/-! ## A340704.P8408297769996950905

`val(A340703(n+1)^A340705(n+1)-A340706(n+1), ∏{p}[A340700(n+1), #])`
-/

namespace A340704.P8408297769996950905
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340700 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (SequenceMachineLib.roundAway ((A340703 (n + 1) : ℚ) ^ (A340705 (n + 1) : ℤ) - (A340706 (n + 1) : ℚ))).toNat (∏ p ∈ Nat.primeFactors (f1 n).natAbs, p)

end

end A340704.P8408297769996950905

/-!
# A340705: Exponent of the upper member A340701 of a pair of adjacent perfect powers, both with exponents > 2.

The programs for A340705, there is no canonical definition to state claims against.
-/

/-! ## A340705.P7997094272100756335

`val(A340701(n+1), A340703(n+1))`
-/

namespace A340705.P7997094272100756335
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A340701 (n + 1)).toNat (A340703 (n + 1)).toNat

end

end A340705.P7997094272100756335

/-! ## A340705.P13980378190174642384

`val(A340706(n+1)+A340700(n+1), A340703(n+1))`
-/

namespace A340705.P13980378190174642384
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A340706 (n + 1) + A340700 (n + 1)).toNat (A340703 (n + 1)).toNat

end

end A340705.P13980378190174642384

/-!
# A340706: Difference between upper and lower member of a pair of adjacent perfect powers A340700 and A340701, both with exponents > 2.

The programs for A340706, there is no canonical definition to state claims against.
-/

/-! ## A340706.P10138100691381421072

`A340701(n+1)-A340700(n+1)`
-/

namespace A340706.P10138100691381421072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340701 (n + 1) - A340700 (n + 1)

end

end A340706.P10138100691381421072

/-! ## A340706.P12288286422511255761

`A340701(n+1)-A340702(n+1)^A340704(n+1)`
-/

namespace A340706.P12288286422511255761
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A340701 (n + 1) : ℚ) - (A340702 (n + 1) : ℚ) ^ (A340704 (n + 1) : ℤ)

end

end A340706.P12288286422511255761

/-! ## A340706.P3900261604164898043

`A340703(n+1)^A340705(n+1)-A340700(n+1)`
-/

namespace A340706.P3900261604164898043
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A340703 (n + 1) : ℚ) ^ (A340705 (n + 1) : ℤ) - (A340700 (n + 1) : ℚ)

end

end A340706.P3900261604164898043

/-! ## A340706.P11291976142894541761

`A340701(n+1)%(A340700(n+1)/A340702(n+1))`
-/

namespace A340706.P11291976142894541761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A340701 (n + 1)) (SequenceMachineLib.roundAway ((A340700 (n + 1) : ℚ) / (A340702 (n + 1) : ℚ)))

end

end A340706.P11291976142894541761

/-! ## A340706.P14172958487203161011

`lcm(A340701(n+1), A340703(n+1))%A340700(n+1)`
-/

namespace A340706.P14172958487203161011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Int.lcm (A340701 (n + 1)) (A340703 (n + 1)) : ℤ) (A340700 (n + 1))

end

end A340706.P14172958487203161011

/-!
# A340707: a(n) = (prevprime(2^n) + nextprime(2^n))/2 - 2^n where prevprime(n) = A151799(n) and nextprime(n) = A151800(n).

The programs for A340707, the canonical program `A340707.P5153468553302078979` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A340707 has offset 2).

The definition of A340707 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A013597, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A340707.P5153468553302078979

`(A013597(n+2)-A013603(n+2))/2`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A340707

/-- `(A013597(n+2)-A013603(n+2))/2` -/
def P5153468553302078979.Spec : Prop :=
  ∀ n, P5153468553302078979.a n = (A340707 (n + 2) : ℚ)

end A340707

/-! ## A340707.P980587091795293600

`A013597(n+2)-A058249(n+2)/2`
-/

namespace A340707.P980587091795293600
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A013597 (n + 2) : ℚ) - (A058249 (n + 2) : ℚ) / 2

end

end A340707.P980587091795293600

namespace A340707

/-- `A013597(n+2)-A058249(n+2)/2` -/
def P980587091795293600.Spec : Prop :=
  ∀ n, P980587091795293600.a n = (A340707 (n + 2) : ℚ)

end A340707

/-! ## A340707.P5086550876590176331

`A058249(n+2)/2-A013603(n+2)`
-/

namespace A340707.P5086550876590176331
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A058249 (n + 2) : ℚ) / 2 - (A013603 (n + 2) : ℚ)

end

end A340707.P5086550876590176331

namespace A340707

/-- `A058249(n+2)/2-A013603(n+2)` -/
def P5086550876590176331.Spec : Prop :=
  ∀ n, P5086550876590176331.a n = (A340707 (n + 2) : ℚ)

end A340707

/-! ## A340707.P13804118725018970411

`(A092131(n+2)-A013603(n+2))/2`
-/

namespace A340707.P13804118725018970411
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A092131 (n + 2) - A013603 (n + 2) : ℚ) / 2

end

end A340707.P13804118725018970411

namespace A340707

/-- `(A092131(n+2)-A013603(n+2))/2` -/
def P13804118725018970411.Spec : Prop :=
  ∀ n, P13804118725018970411.a n = (A340707 (n + 2) : ℚ)

end A340707

/-! ## A340707.P7398273162047903550

`A092131(n+2)-A058249(n+2)/2`
-/

namespace A340707.P7398273162047903550
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A092131 (n + 2) : ℚ) - (A058249 (n + 2) : ℚ) / 2

end

end A340707.P7398273162047903550

namespace A340707

/-- `A092131(n+2)-A058249(n+2)/2` -/
def P7398273162047903550.Spec : Prop :=
  ∀ n, P7398273162047903550.a n = (A340707 (n + 2) : ℚ)

end A340707

/-! ## A340707.P2587393129718685764

`A013597(n+2)-A014682(A058249(n+2))`
-/

namespace A340707.P2587393129718685764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013597 (n + 2) - A014682 (A058249 (n + 2)).toNat

end

end A340707.P2587393129718685764

namespace A340707

/-- `A013597(n+2)-A014682(A058249(n+2))` -/
def P2587393129718685764.Spec : Prop :=
  ∀ n, P2587393129718685764.a n = A340707 (n + 2)

end A340707

/-!
# A340708: Maximum denominator of resistances obtained by an electrical network with n unit resistors.

The programs for A340708, there is no canonical definition to state claims against.
-/

/-! ## A340708.P11406360705792961874

`A176845(A018146(n))`
-/

namespace A340708.P11406360705792961874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176845 (A018146 n).toNat

end

end A340708.P11406360705792961874

/-! ## A340708.P9779274635573863222

`A387584(A018175(n))`
-/

namespace A340708.P9779274635573863222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387584 (A018175 n).toNat

end

end A340708.P9779274635573863222

/-! ## A340708.P17109492946354561454

`A389680(A018067(n))`
-/

namespace A340708.P17109492946354561454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389680 (A018067 n).toNat

end

end A340708.P17109492946354561454

/-! ## A340708.P13887639653515220098

`A365737(A060816(n)+n)`
-/

namespace A340708.P13887639653515220098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365737 (A060816 n + (n : ℤ)).toNat

end

end A340708.P13887639653515220098

/-!
# A340709: Let k = n/2 + floor(n/4) if n is even, otherwise (3n+1)/2; then a(n) = A093545(k).

The programs for A340709, the canonical program `A340709.P15672028804283203266` is in `Seq.B001.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A340709 has offset 0).

The definition of A340709 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A340709.P9745238268569823458

`ogf((x+2x^2+3x^3+5x^4+3x^5+5x^6+2x^7+3x^8+x^9)/(1-x^4-x^6+x^10))`
-/

namespace A340709.P9745238268569823458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 2, 3, 5, 3, 5, 2, 3, 1] [1, 0, 0, 0, -1, 0, -1, 0, 0, 0, 1] n

end

end A340709.P9745238268569823458

namespace A340709

/-- `ogf((x+2x^2+3x^3+5x^4+3x^5+5x^6+2x^7+3x^8+x^9)/(1-x^4-x^6+x^10))` -/
def P9745238268569823458.Spec : Prop :=
  ∀ n, P9745238268569823458.a n = A340709 n

end A340709

/-! ## A340709.P15672028804283203266

`A093545(A342131(n))`

The canonical program, it is in `Seq.B001.C013`.
-/

namespace A340709

/-- `A093545(A342131(n))` -/
def P15672028804283203266.Spec : Prop :=
  ∀ n, P15672028804283203266.a n = A340709 n

theorem P15672028804283203266.correct : P15672028804283203266.Spec := by
  intro n
  simp only [A340709]

end A340709

/-! ## A340709.P12324351989365091054

`floor(A047208(n+1)/(3-∑[(-1)^n]))`
-/

namespace A340709.P12324351989365091054
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A047208 (n + 1) : ℚ) / ((3 - ∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ)⌋

end

end A340709.P12324351989365091054

namespace A340709

/-- `floor(A047208(n+1)/(3-∑[(-1)^n]))` -/
def P12324351989365091054.Spec : Prop :=
  ∀ n, P12324351989365091054.a n = A340709 n

end A340709

/-! ## A340709.P16625057066705818514

`round(A036666(n+1)/A080512(n+1))`
-/

namespace A340709.P16625057066705818514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A036666 (n + 1) : ℚ) / (A080512 (n + 1) : ℚ))

end

end A340709.P16625057066705818514

namespace A340709

/-- `round(A036666(n+1)/A080512(n+1))` -/
def P16625057066705818514.Spec : Prop :=
  ∀ n, P16625057066705818514.a n = A340709 n

end A340709

/-! ## A340709.P7004344033285972762

`ceil(A273368(n)/(2*A195013(n+1)))`
-/

namespace A340709.P7004344033285972762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A273368 n : ℚ) / (2 * A195013 (n + 1) : ℚ)⌉

end

end A340709.P7004344033285972762

namespace A340709

/-- `ceil(A273368(n)/(2*A195013(n+1)))` -/
def P7004344033285972762.Spec : Prop :=
  ∀ n, P7004344033285972762.a n = A340709 n

end A340709

/-! ## A340709.P7315267543423987411

`fo[A265734(n)-1]-1`
-/

namespace A340709.P7315267543423987411
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265734 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 : ℤ) - 1

end

end A340709.P7315267543423987411

namespace A340709

/-- `fo[A265734(n)-1]-1` -/
def P7315267543423987411.Spec : Prop :=
  ∀ n, P7315267543423987411.a n = A340709 n

end A340709

/-! ## A340709.P14291820613002795496

`ceil(A273368(n)/A005843(A195013(n+1)))`
-/

namespace A340709.P14291820613002795496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A273368 n : ℚ) / (A005843 (A195013 (n + 1)).toNat : ℚ)⌉

end

end A340709.P14291820613002795496

namespace A340709

/-- `ceil(A273368(n)/A005843(A195013(n+1)))` -/
def P14291820613002795496.Spec : Prop :=
  ∀ n, P14291820613002795496.a n = A340709 n

end A340709

/-! ## A340709.P3586975086339162146

`A008615(8*n-A006370(n))`
-/

namespace A340709.P3586975086339162146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008615 ((8 * n : ℤ) - A006370 n).toNat

end

end A340709.P3586975086339162146

namespace A340709

/-- `A008615(8*n-A006370(n))` -/
def P3586975086339162146.Spec : Prop :=
  ∀ n, P3586975086339162146.a n = A340709 n

end A340709

/-! ## A340709.P15583707400784831495

`ceil(A005843(A085787(n))/A195013(n+1))`
-/

namespace A340709.P15583707400784831495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A005843 (A085787 n).toNat : ℚ) / (A195013 (n + 1) : ℚ)⌉

end

end A340709.P15583707400784831495

namespace A340709

/-- `ceil(A005843(A085787(n))/A195013(n+1))` -/
def P15583707400784831495.Spec : Prop :=
  ∀ n, P15583707400784831495.a n = A340709 n

end A340709

/-!
# A340714: a(n) is the sum of (n-2*j) for j < n/2 coprime to n.

The programs for A340714, the canonical program `A340714.P17388876287917315460` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A340714 has offset 1).

The definition of A340714 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A340714.P17388876287917315460

`∑{#}[floor(n/2)-1, floor(1/gcd(n+1, n+1-(#+1)))*(n+1-2*(#+1))]`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A340714

/-- `∑{#}[floor(n/2)-1, floor(1/gcd(n+1, n+1-(#+1)))*(n+1-2*(#+1))]` -/
def P17388876287917315460.Spec : Prop :=
  ∀ n, P17388876287917315460.a n = A340714 (n + 1)

theorem P17388876287917315460.correct : P17388876287917315460.Spec := by
  intro n
  simp only [A340714, Nat.add_sub_cancel]

end A340714

/-! ## A340714.P3338404580507295705

`(2*A124440(n+1))%A023896(n+1)`
-/

namespace A340714.P3338404580507295705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (2 * A124440 (n + 1)) (A023896 (n + 1))

end

end A340714.P3338404580507295705

namespace A340714

/-- `(2*A124440(n+1))%A023896(n+1)` -/
def P3338404580507295705.Spec : Prop :=
  ∀ n, P3338404580507295705.a n = A340714 (n + 1)

end A340714

/-! ## A340714.P5712239063157682719

`∑{d}[n+1, A002620(#-1)*A055615((n+1)/#)]`
-/

namespace A340714.P5712239063157682719
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A002620 (d - 1) * A055615 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A340714.P5712239063157682719

namespace A340714

/-- `∑{d}[n+1, A002620(#-1)*A055615((n+1)/#)]` -/
def P5712239063157682719.Spec : Prop :=
  ∀ n, P5712239063157682719.a n = A340714 (n + 1)

end A340714

/-! ## A340714.P13078295333925421389

`(A066840(n+1)-A124440(n+1))*A057428(n)`
-/

namespace A340714.P13078295333925421389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A066840 (n + 1) - A124440 (n + 1)) * A057428 n

end

end A340714.P13078295333925421389

namespace A340714

/-- `(A066840(n+1)-A124440(n+1))*A057428(n)` -/
def P13078295333925421389.Spec : Prop :=
  ∀ n, P13078295333925421389.a n = A340714 (n + 1)

end A340714

/-! ## A340714.P17166772930804591507

`(A124440(n+1)-A066840(n+1))%A008440(n)`
-/

namespace A340714.P17166772930804591507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A124440 (n + 1) - A066840 (n + 1)) (A008440 n)

end

end A340714.P17166772930804591507

namespace A340714

/-- `(A124440(n+1)-A066840(n+1))%A008440(n)` -/
def P17166772930804591507.Spec : Prop :=
  ∀ n, P17166772930804591507.a n = A340714 (n + 1)

end A340714

/-! ## A340714.P960739218282416489

`A124440(n+1)%A008453(n)-A066840(n+1)`
-/

namespace A340714.P960739218282416489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A124440 (n + 1)) (A008453 n) - A066840 (n + 1)

end

end A340714.P960739218282416489

namespace A340714

/-- `A124440(n+1)%A008453(n)-A066840(n+1)` -/
def P960739218282416489.Spec : Prop :=
  ∀ n, P960739218282416489.a n = A340714 (n + 1)

end A340714

/-! ## A340714.P17742589264930356279

`A005843(A124440(n+1))%A023896(n+1)`
-/

namespace A340714.P17742589264930356279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A005843 (A124440 (n + 1)).toNat) (A023896 (n + 1))

end

end A340714.P17742589264930356279

namespace A340714

/-- `A005843(A124440(n+1))%A023896(n+1)` -/
def P17742589264930356279.Spec : Prop :=
  ∀ n, P17742589264930356279.a n = A340714 (n + 1)

end A340714

/-!
# A340716: Lexicographically earliest sequence of positive integers with as many distinct values as possible such that for any n > 0, a(n + pi(n)) = a(n) (where pi(n) = A000720(n) corresponds to the number of prime numbers <= n).

The programs for A340716, there is no canonical definition to state claims against.
-/

/-! ## A340716.P10382243568858982673

`∑{e}[A005010(n), A194976(#)]`
-/

namespace A340716.P10382243568858982673
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005010 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A194976 (Nat.factorization (f1 n).natAbs p)

end

end A340716.P10382243568858982673

/-! ## A340716.P14929337003214780117

`∑{e}[A005015(n), A194976(#)]`
-/

namespace A340716.P14929337003214780117
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005015 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A194976 (Nat.factorization (f1 n).natAbs p)

end

end A340716.P14929337003214780117

/-! ## A340716.P9908893364084510519

`∑{e}[A005010(n), A195082(#)]`
-/

namespace A340716.P9908893364084510519
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005010 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A195082 (Nat.factorization (f1 n).natAbs p)

end

end A340716.P9908893364084510519

/-!
# A340717: Lexicographically earliest sequence of nonnegative integers with as many distinct values as possible such that for any n >= 0, a(rev(n)) = a(n) (where rev(n) = A030101(n) corresponds to the binary reversal of n).

The programs for A340717, there is no canonical definition to state claims against.
-/

/-! ## A340717.P16170278180008793070

`A057918(A323889(n)²)`
-/

namespace A340717.P16170278180008793070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057918 (A323889 n ^ 2).toNat

end

end A340717.P16170278180008793070

/-! ## A340717.P3371716084657104588

`A259361(A323889(n)²)`
-/

namespace A340717.P3371716084657104588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259361 (A323889 n ^ 2).toNat

end

end A340717.P3371716084657104588

/-! ## A340717.P1794761836967988076

`A070198(n)%A323889(n)`
-/

namespace A340717.P1794761836967988076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A070198 n) (A323889 n)

end

end A340717.P1794761836967988076

/-! ## A340717.P898669993128780888

`A079782(n+1)%A323889(n)`
-/

namespace A340717.P898669993128780888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A079782 (n + 1)) (A323889 n)

end

end A340717.P898669993128780888

/-! ## A340717.P13608183519239358525

`A083685(n+1)%A323889(n)`
-/

namespace A340717.P13608183519239358525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A083685 (n + 1)) (A323889 n)

end

end A340717.P13608183519239358525

/-! ## A340717.P12309446414251430527

`A121934(n+1)%A323889(n)`
-/

namespace A340717.P12309446414251430527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A121934 (n + 1)) (A323889 n)

end

end A340717.P12309446414251430527

/-! ## A340717.P7630284159110308250

`A030494(n+1)%A323889(n)`
-/

namespace A340717.P7630284159110308250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A030494 (n + 1)) (A323889 n)

end

end A340717.P7630284159110308250

/-! ## A340717.P2343225904623707655

`A072828(n+1)%A323889(n)`
-/

namespace A340717.P2343225904623707655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A072828 (n + 1)) (A323889 n)

end

end A340717.P2343225904623707655

/-!
# A340718: a(n) is the least k such that A340717(k) = n.

The programs for A340718, the canonical program `A340718.P5164710603548811233` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A340718 has offset 0).

The definition of A340718 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4224 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A340718.P5302832829025609515

`lt[n, A264619(n)%(2*n+1)+1]`
-/

namespace A340718.P5302832829025609515
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A264619 n) (2 * n + 1 : ℤ) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A340718.P5302832829025609515

namespace A340718

/-- `lt[n, A264619(n)%(2*n+1)+1]` -/
def P5302832829025609515.Spec : Prop :=
  ∀ n, (P5302832829025609515.a n : ℤ) = A340718 n

end A340718

/-! ## A340718.P7023382078027471867

`lt[n, A264618(n)%(2^ceil(log2(n+1)))+1]`
-/

namespace A340718.P7023382078027471867
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A264618 n) (SequenceMachineLib.roundAway ((2 : ℚ) ^ (⌈Real.logb 2 (n + 1 : ℝ)⌉ : ℤ))) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A340718.P7023382078027471867

namespace A340718

/-- `lt[n, A264618(n)%(2^ceil(log2(n+1)))+1]` -/
def P7023382078027471867.Spec : Prop :=
  ∀ n, (P7023382078027471867.a n : ℤ) = A340718 n

end A340718

/-! ## A340718.P13366824302666996242

`∪[A006995(n+1), A161601(n+1)]`
-/

namespace A340718.P13366824302666996242
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006995 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161601 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A340718.P13366824302666996242

namespace A340718

/-- `∪[A006995(n+1), A161601(n+1)]` -/
def P13366824302666996242.Spec : Prop :=
  ∀ n, (P13366824302666996242.a n : ℤ) = A340718 n

end A340718

/-! ## A340718.P18200766771795843171

`lt[n, A151800(A264619(n)%(2*n+1))]`
-/

namespace A340718.P18200766771795843171
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151800 (Int.tmod (A264619 n) (2 * n + 1 : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A340718.P18200766771795843171

namespace A340718

/-- `lt[n, A151800(A264619(n)%(2*n+1))]` -/
def P18200766771795843171.Spec : Prop :=
  ∀ n, (P18200766771795843171.a n : ℤ) = A340718 n

end A340718

/-! ## A340718.P14269231662238436709

`record[A325401(n)]`
-/

namespace A340718.P14269231662238436709
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325401 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A340718.P14269231662238436709

namespace A340718

/-- `record[A325401(n)]` -/
def P14269231662238436709.Spec : Prop :=
  ∀ n, P14269231662238436709.a n = A340718 n

end A340718

/-! ## A340718.P5164710603548811233

`lt[A055945(n), 1]`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A340718

/-- `lt[A055945(n), 1]` -/
def P5164710603548811233.Spec : Prop :=
  ∀ n, (P5164710603548811233.a n : ℤ) = A340718 n

theorem P5164710603548811233.correct : P5164710603548811233.Spec := by
  intro n
  simp only [A340718]

end A340718

/-! ## A340718.P7614439217608444505

`record[A331166(lcm(2, n)/2)]`
-/

namespace A340718.P7614439217608444505
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331166 (SequenceMachineLib.roundAway ((Nat.lcm 2 n : ℚ) / 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A340718.P7614439217608444505

namespace A340718

/-- `record[A331166(lcm(2, n)/2)]` -/
def P7614439217608444505.Spec : Prop :=
  ∀ n, P7614439217608444505.a n = A340718 n

end A340718

/-! ## A340718.P1306719057562499443

`lt[n-1, xor(n, A175919(n))]`
-/

namespace A340718.P1306719057562499443
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) (A175919 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A340718.P1306719057562499443

namespace A340718

/-- `lt[n-1, xor(n, A175919(n))]` -/
def P1306719057562499443.Spec : Prop :=
  ∀ n, (P1306719057562499443.a n : ℤ) = A340718 n

end A340718

/-! ## A340718.P1525649241244828570

`eq[n, A331166(A093411(n))]`
-/

namespace A340718.P1525649241244828570
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331166 (A093411 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A340718.P1525649241244828570

namespace A340718

/-- `eq[n, A331166(A093411(n))]` -/
def P1525649241244828570.Spec : Prop :=
  ∀ n, (P1525649241244828570.a n : ℤ) = A340718 n

end A340718

/-! ## A340718.P4169191753940690581

`comp[A161602(1+n)]`
-/

namespace A340718.P4169191753940690581
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161602 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A340718.P4169191753940690581

namespace A340718

/-- `comp[A161602(1+n)]` -/
def P4169191753940690581.Spec : Prop :=
  ∀ n, (P4169191753940690581.a n : ℤ) = A340718 n

end A340718

/-! ## A340718.P4287481532247334666

`lt[n, A030101(n)+1]`
-/

namespace A340718.P4287481532247334666
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030101 n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A340718.P4287481532247334666

namespace A340718

/-- `lt[n, A030101(n)+1]` -/
def P4287481532247334666.Spec : Prop :=
  ∀ n, (P4287481532247334666.a n : ℤ) = A340718 n

/-- Found by the tactic `unfold_grind_references`. -/
theorem P4287481532247334666.correct : P4287481532247334666.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A340718] [A340718.P4287481532247334666.f1, A340718.P4287481532247334666.f2, A340718.P4287481532247334666.a, A340718.P5164710603548811233.f1, A340718.P5164710603548811233.f2, A340718.P5164710603548811233.a] [A030101, A030101.P16184294017372777612.a, A055945, A055945.P5963763732554067333.a, A038572, A038572.P6039021529582153667.a, A000035, A000035.P2023072528413494694.a, A004526, A004526.P10084182425416171735.a, A053644, A053644.P1707366427427647095.a]

end A340718

/-! ## A340718.P12341741888110760742

`record[A331166(A030101(n))]`
-/

namespace A340718.P12341741888110760742
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331166 (A030101 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A340718.P12341741888110760742

namespace A340718

/-- `record[A331166(A030101(n))]` -/
def P12341741888110760742.Spec : Prop :=
  ∀ n, P12341741888110760742.a n = A340718 n

end A340718

/-! ## A340718.P18401114168851677953

`eq[A022998(n), A325401(n)]`
-/

namespace A340718.P18401114168851677953
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022998 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325401 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A340718.P18401114168851677953

namespace A340718

/-- `eq[A022998(n), A325401(n)]` -/
def P18401114168851677953.Spec : Prop :=
  ∀ n, (P18401114168851677953.a n : ℤ) = A340718 n

end A340718

/-! ## A340718.P17002500268419811959

`eq[A022998(n), A331166(n)]`
-/

namespace A340718.P17002500268419811959
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022998 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331166 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A340718.P17002500268419811959

namespace A340718

/-- `eq[A022998(n), A331166(n)]` -/
def P17002500268419811959.Spec : Prop :=
  ∀ n, (P17002500268419811959.a n : ℤ) = A340718 n

end A340718

/-! ## A340718.P6415166163057655498

`eq[A030101(n), A325402(n)]`
-/

namespace A340718.P6415166163057655498
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030101 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325402 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A340718.P6415166163057655498

namespace A340718

/-- `eq[A030101(n), A325402(n)]` -/
def P6415166163057655498.Spec : Prop :=
  ∀ n, (P6415166163057655498.a n : ℤ) = A340718 n

end A340718

/-! ## A340718.P14617128753876223220

`eq[n, A331166(A026741(n))]`
-/

namespace A340718.P14617128753876223220
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331166 (A026741 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A340718.P14617128753876223220

namespace A340718

/-- `eq[n, A331166(A026741(n))]` -/
def P14617128753876223220.Spec : Prop :=
  ∀ n, (P14617128753876223220.a n : ℤ) = A340718 n

end A340718

/-! ## A340718.P17683050008028742897

`eq[A065530(n), A325401(n)]`
-/

namespace A340718.P17683050008028742897
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065530 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325401 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A340718.P17683050008028742897

namespace A340718

/-- `eq[A065530(n), A325401(n)]` -/
def P17683050008028742897.Spec : Prop :=
  ∀ n, (P17683050008028742897.a n : ℤ) = A340718 n

end A340718

/-! ## A340718.P8169180784507756194

`eq[A065679(n), A325401(n)]`
-/

namespace A340718.P8169180784507756194
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065679 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325401 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A340718.P8169180784507756194

namespace A340718

/-- `eq[A065679(n), A325401(n)]` -/
def P8169180784507756194.Spec : Prop :=
  ∀ n, (P8169180784507756194.a n : ℤ) = A340718 n

end A340718

/-! ## A340718.P2748269573157647024

`eq[A065530(n), A331166(n)]`
-/

namespace A340718.P2748269573157647024
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065530 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331166 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A340718.P2748269573157647024

namespace A340718

/-- `eq[A065530(n), A331166(n)]` -/
def P2748269573157647024.Spec : Prop :=
  ∀ n, (P2748269573157647024.a n : ℤ) = A340718 n

end A340718

/-! ## A340718.P9186585758713091692

`eq[A065679(n), A331166(n)]`
-/

namespace A340718.P9186585758713091692
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065679 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331166 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A340718.P9186585758713091692

namespace A340718

/-- `eq[A065679(n), A331166(n)]` -/
def P9186585758713091692.Spec : Prop :=
  ∀ n, (P9186585758713091692.a n : ℤ) = A340718 n

end A340718

/-!
# A340719: Number of partitions of n into 8 distinct and relatively prime parts.

The programs for A340719, there is no canonical definition to state claims against.
-/

/-! ## A340719.P4663887017278090365

`A008637(n)-A014154(5*A054252(n))²`
-/

namespace A340719.P4663887017278090365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008637 n - A014154 (5 * A054252 n).toNat ^ 2

end

end A340719.P4663887017278090365

/-! ## A340719.P12982162366650288012

`A008637(n)-A014154(lcm(5, A054252(n)))²`
-/

namespace A340719.P12982162366650288012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008637 n - A014154 (Int.lcm 5 (A054252 n)) ^ 2

end

end A340719.P12982162366650288012

/-! ## A340719.P6120352937295879248

`A008637(n)-A102683(A253852(n))`
-/

namespace A340719.P6120352937295879248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008637 n - A102683 (A253852 n).toNat

end

end A340719.P6120352937295879248

/-!
# A340727: a(n) is the smallest integer that can be written as a product of n distinct integers > 1 in at least two different ways.

The programs for A340727, there is no canonical definition to state claims against.
-/

/-! ## A340727.P18376077377858277691

`A332559(n+3)*A347188(A000045(n+3))`
-/

namespace A340727.P18376077377858277691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332559 (n + 3) * A347188 (A000045 (n + 3)).toNat

end

end A340727.P18376077377858277691

/-! ## A340727.P15232772184400111619

`2*A109099(A000607(3*n+4))`
-/

namespace A340727.P15232772184400111619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A109099 (A000607 (3 * n + 4)).toNat

end

end A340727.P15232772184400111619

/-!
# A340728: a(n) is the number of divisors d of n such that n/d - d is prime.

The programs for A340728, there is no canonical definition to state claims against.
-/

/-! ## A340728.P1885967330722524237

`A070032(A116699(n+1))%A070032(n+1)`
-/

namespace A340728.P1885967330722524237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A070032 (A116699 (n + 1)).toNat) (A070032 (n + 1))

end

end A340728.P1885967330722524237

/-! ## A340728.P11936232834217061076

`A001221(gcd(A007920(n), A069860(n+1)))`
-/

namespace A340728.P11936232834217061076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (Int.gcd (A007920 n) (A069860 (n + 1)))

end

end A340728.P11936232834217061076

/-! ## A340728.P16020566220359811305

`A343030(A102998(n+1)%(n+2))`
-/

namespace A340728.P16020566220359811305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343030 (Int.tmod (A102998 (n + 1)) (n + 2 : ℤ)).toNat

end

end A340728.P16020566220359811305

/-! ## A340728.P631895781727622519

`A287520(gcd(comp[2*n+3], A112863(3*n+1)))`
-/

namespace A340728.P631895781727622519
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 3

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287520 (Int.gcd (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) (A112863 (3 * n + 1)))

end

end A340728.P631895781727622519

/-! ## A340728.P1049603393071657354

`A032741(A053737(n))%A386234(n+7)`
-/

namespace A340728.P1049603393071657354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A032741 (A053737 n).toNat) (A386234 (n + 7))

end

end A340728.P1049603393071657354

/-!
# A340729: a(n) is the least k such that there are exactly n divisors d of k for which k/d-d is prime.

The programs for A340729, there is no canonical definition to state claims against.
-/

/-! ## A340729.P8430198050640845570

`A392071(A393680(n))`
-/

namespace A340729.P8430198050640845570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392071 (A393680 n).toNat

end

end A340729.P8430198050640845570

/-! ## A340729.P3144809130902675474

`∑[record[A175503(A124926(3*n))]]`
-/

namespace A340729.P3144809130902675474
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175503 (A124926 (3 * n)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A340729.P3144809130902675474

/-!
# A340731: Numbers k such that A067439(k) is prime.

The programs for A340731, there is no canonical definition to state claims against.
-/

/-! ## A340731.P7165579140473938502

`lt[1, A055671(A067439(n+1))]+1`
-/

namespace A340731.P7165579140473938502
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055671 (A067439 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A340731.P7165579140473938502

/-! ## A340731.P12715064888874444875

`lt[A007318(n), A332083(A087980(n+1))]`
-/

namespace A340731.P12715064888874444875
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332083 (A087980 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A340731.P12715064888874444875

/-! ## A340731.P13995013282026390447

`lt[A222266(n+1), A332083(A087980(n+1))]`
-/

namespace A340731.P13995013282026390447
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222266 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332083 (A087980 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A340731.P13995013282026390447

/-! ## A340731.P3330153481962110420

`lt[A332055(n+1), A332083(A087980(n+1))]`
-/

namespace A340731.P3330153481962110420
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332055 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332083 (A087980 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A340731.P3330153481962110420

/-!
# A340732: Number of partitions of n into 4 parts such that the product of the smallest and largest parts is equal to the product of the middle two parts.

The programs for A340732, there is no canonical definition to state claims against.
-/

/-! ## A340732.P9063746008835674485

`A025075(A284464(n))`
-/

namespace A340732.P9063746008835674485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025075 (A284464 n).toNat

end

end A340732.P9063746008835674485

/-! ## A340732.P416870650981311238

`A333805(A005229(n+1)^A082023(n))`
-/

namespace A340732.P416870650981311238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333805 (SequenceMachineLib.roundAway ((A005229 (n + 1) : ℚ) ^ (A082023 n : ℤ))).toNat

end

end A340732.P416870650981311238

/-! ## A340732.P12310129486567465153

`A143773(A028310(n))+A057428(A050266(n+1))`
-/

namespace A340732.P12310129486567465153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143773 (A028310 n).toNat + A057428 (A050266 (n + 1)).toNat

end

end A340732.P12310129486567465153

/-! ## A340732.P17093635878242189353

`A143773(A028310(n))+A057428(A103049(n+1))`
-/

namespace A340732.P17093635878242189353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143773 (A028310 n).toNat + A057428 (A103049 (n + 1)).toNat

end

end A340732.P17093635878242189353

/-! ## A340732.P9283622042907262930

`(A240868(3*(n+1))+A077468(3*n+5))%A144372(A145154(n))`
-/

namespace A340732.P9283622042907262930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A240868 (3 * (n + 1)) + A077468 (3 * n + 5)) (A144372 (A145154 n).toNat)

end

end A340732.P9283622042907262930

/-!
# A340734: Number of partitions of 2n into 4 parts that divide 2n.

The programs for A340734, there is no canonical definition to state claims against.
-/

/-! ## A340734.P13135047746209201786

`A356915(round(1/acot(n))+n)`
-/

namespace A340734.P13135047746209201786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356915 (SequenceMachineLib.roundAway (1 / SequenceMachineLib.acot (n : ℝ)) + (n : ℤ)).toNat

end

end A340734.P13135047746209201786

/-!
# A340735: a(n) is the smallest positive integer that begins a run of exactly 2*n-1 consecutive integers having at least 4 divisors each.

The programs for A340735, there is no canonical definition to state claims against.
-/

/-! ## A340735.P7191348420357836019

`A004016(A026303(n))+8*n²`
-/

namespace A340735.P7191348420357836019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004016 (A026303 n).toNat + (8 * n ^ 2 : ℤ)

end

end A340735.P7191348420357836019

/-!
# A340736: Prime values in A067439, in the order in which they appear.

The programs for A340736, there is no canonical definition to state claims against.
-/

/-! ## A340736.P1965820751775782773

`A067439(A340731(n+1))`
-/

namespace A340736.P1965820751775782773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067439 (A340731 (n + 1)).toNat

end

end A340736.P1965820751775782773

/-! ## A340736.P18222784300426341372

`p?[A067439(n+1)]`
-/

namespace A340736.P18222784300426341372
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067439 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A340736.P18222784300426341372

/-! ## A340736.P4624032539719112902

`p?[Δ[A072481(n)]-A072514(n+1)]`
-/

namespace A340736.P4624032539719112902
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072481 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n - A072514 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A340736.P4624032539719112902

/-! ## A340736.P5477304858069797678

`p?[A004125(n+1)-A072514(n+1)]`
-/

namespace A340736.P5477304858069797678
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004125 (n + 1) - A072514 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A340736.P5477304858069797678

/-! ## A340736.P16295038109148864992

`p?[∑[A235796(n+1)]-A072514(n+1)]`
-/

namespace A340736.P16295038109148864992
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235796 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - A072514 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A340736.P16295038109148864992

/-! ## A340736.P15919558013623975850

`p?[A000217(n)-(A153485(n+1)+A072514(n+1))]`
-/

namespace A340736.P15919558013623975850
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 n - (A153485 (n + 1) + A072514 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A340736.P15919558013623975850

/-! ## A340736.P4318796686149987351

`filter[A067439(n+3), A010051(#)]`
-/

namespace A340736.P4318796686149987351
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067439 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A340736.P4318796686149987351

/-! ## A340736.P18237636693449852840

`p?[A014682(A067436(n+1))-A072514(n+1)]`
-/

namespace A340736.P18237636693449852840
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A067436 (n + 1)).toNat - A072514 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A340736.P18237636693449852840

/-!
# A340737: Numerators of a sequence of fractions converging to e.

The programs for A340737, there is no canonical definition to state claims against.
-/

/-! ## A340737.P14810591644304467759

`round(e*A340738(n+1))`
-/

namespace A340737.P14810591644304467759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.exp 1 * (A340738 (n + 1) : ℝ))

end

end A340737.P14810591644304467759

/-! ## A340737.P5909128897807566848

`A006258(A181385(n+3))`
-/

namespace A340737.P5909128897807566848
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006258 (A181385 (n + 3)).toNat

end

end A340737.P5909128897807566848

/-! ## A340737.P5321845096577102305

`round(e*A006259(A184676(n+1)+2))`
-/

namespace A340737.P5321845096577102305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.exp 1 * (A006259 (A184676 (n + 1) + 2).toNat : ℝ))

end

end A340737.P5321845096577102305

/-!
# A340738: Denominator of a sequence of fractions converging to e.

The programs for A340738, there is no canonical definition to state claims against.
-/

/-! ## A340738.P7286377720178112484

`round(A340737(1+n)/e)`
-/

namespace A340738.P7286377720178112484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A340737 (1 + n) : ℝ) / Real.exp 1)

end

end A340738.P7286377720178112484

/-! ## A340738.P12032166216870529073

`floor((A340737(n+1)+1)/e)`
-/

namespace A340738.P12032166216870529073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A340737 (n + 1) + 1 : ℝ) / Real.exp 1⌋

end

end A340738.P12032166216870529073

/-! ## A340738.P2356521235844854629

`A006259(A181385(n+3))`
-/

namespace A340738.P2356521235844854629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006259 (A181385 (n + 3)).toNat

end

end A340738.P2356521235844854629

/-! ## A340738.P10721062780305260185

`round(A006258(A035106(n+2)+1)/e)`
-/

namespace A340738.P10721062780305260185
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A006258 (A035106 (n + 2) + 1).toNat : ℝ) / Real.exp 1)

end

end A340738.P10721062780305260185

/-! ## A340738.P16878727947691755211

`round(A006258(A184676(n+1)+2)/e)`
-/

namespace A340738.P16878727947691755211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A006258 (A184676 (n + 1) + 2).toNat : ℝ) / Real.exp 1)

end

end A340738.P16878727947691755211

/-!
# A340739: The stopping time sequence for the 3x+1 function, restricted to its range and adjusted. Each term is the number of iterations of the function until it decreases.

The programs for A340739, there is no canonical definition to state claims against.
-/

/-! ## A340739.P6874555843111886444

`A122458(A047270(1+n))`
-/

namespace A340739.P6874555843111886444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122458 (A047270 (1 + n)).toNat

end

end A340739.P6874555843111886444

/-!
# A340742: Primes in A340740, in the order in which they occur.

The programs for A340742, there is no canonical definition to state claims against.
-/

/-! ## A340742.P11623266998504688311

`A340740(A340741(n+1))`
-/

namespace A340742.P11623266998504688311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340740 (A340741 (n + 1)).toNat

end

end A340742.P11623266998504688311

/-! ## A340742.P2837414823716529419

`p?[A340740(n+1)]`
-/

namespace A340742.P2837414823716529419
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340740 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A340742.P2837414823716529419

/-!
# A340744: Primes in A340618, in the order in which they occur.

The programs for A340744, there is no canonical definition to state claims against.
-/

/-! ## A340744.P17575105862077557679

`A316650(A340618(n+1))`
-/

namespace A340744.P17575105862077557679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316650 (A340618 (n + 1)).toNat

end

end A340744.P17575105862077557679

/-! ## A340744.P5976604265544392997

`p?[A316650(n+1)]`
-/

namespace A340744.P5976604265544392997
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316650 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A340744.P5976604265544392997

/-! ## A340744.P18330973780178000937

`filter[A316650(n+1), A010051(#)]`
-/

namespace A340744.P18330973780178000937
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316650 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A340744.P18330973780178000937

/-! ## A340744.P6646316831144461472

`filter[A316650(n+1), A318996(#)]`
-/

namespace A340744.P6646316831144461472
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316650 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A318996 (f1 j).toNat = 1) n)

end

end A340744.P6646316831144461472

/-! ## A340744.P407760367967528055

`filter[A316650(n+1), A304465(#)]`
-/

namespace A340744.P407760367967528055
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316650 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A304465 (f1 j).toNat = 1) n)

end

end A340744.P407760367967528055

/-! ## A340744.P9430998682671588549

`filter[A316650(n+1), A003415(#)]`
-/

namespace A340744.P9430998682671588549
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316650 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A003415 (f1 j).toNat = 1) n)

end

end A340744.P9430998682671588549

/-! ## A340744.P12801149141389016252

`filter[A316650(n+1), A080339(#)]`
-/

namespace A340744.P12801149141389016252
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316650 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A080339 (f1 j).toNat = 1) n)

end

end A340744.P12801149141389016252

/-! ## A340744.P6841470360547001405

`filter[A316650(n+1), A080545(#)]`
-/

namespace A340744.P6841470360547001405
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316650 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A080545 (f1 j).toNat = 1) n)

end

end A340744.P6841470360547001405

/-! ## A340744.P16860811863017252350

`filter[A316650(n+1), A171387(#)]`
-/

namespace A340744.P16860811863017252350
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316650 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A171387 (f1 j).toNat = 1) n)

end

end A340744.P16860811863017252350

/-!
# A340745: a(n) is the number of "add the square" iterations required to reach or exceed 1 starting at 1/n.

The programs for A340745, there is no canonical definition to state claims against.
-/

/-! ## A340745.P1681307627503101567

`comp[3^n+n]`
-/

namespace A340745.P1681307627503101567
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ n + n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A340745.P1681307627503101567

/-! ## A340745.P13741106737289714606

`fp[3^n]+n`
-/

namespace A340745.P13741106737289714606
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0 + n

end

end A340745.P13741106737289714606

/-! ## A340745.P9574827429338475901

`fp[∑[exp(-acot(n))]]`
-/

namespace A340745.P9574827429338475901
noncomputable section

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.exp (-SequenceMachineLib.acot (n : ℝ))

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A340745.P9574827429338475901

/-! ## A340745.P3620120322613330934

`lt[char[3^n+n], 1]`
-/

namespace A340745.P3620120322613330934
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ n + n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f3 j) n

end

end A340745.P3620120322613330934

/-! ## A340745.P10101334903003640379

`dr(∑[char[3^n]])+n`
-/

namespace A340745.P10101334903003640379
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + n

end

end A340745.P10101334903003640379

/-! ## A340745.P6942353280101637872

`∑[char[3^col(n)]]+n`
-/

namespace A340745.P6942353280101637872
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ SequenceMachineLib.triCol n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + n

end

end A340745.P6942353280101637872

/-! ## A340745.P12912413037779451407

`∑[char[3^row(n)]]+n`
-/

namespace A340745.P12912413037779451407
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ SequenceMachineLib.triRow n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + n

end

end A340745.P12912413037779451407

/-! ## A340745.P12885982812927233854

`∑[char[3^n]]%5+n`
-/

namespace A340745.P12885982812927233854
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) % 5 + n

end

end A340745.P12885982812927233854

/-! ## A340745.P567172260276270967

`and(∑[char[3^n]]+n, -1)`
-/

namespace A340745.P567172260276270967
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land ((∑ j ∈ Finset.range (n + 1), f1 j + n : ℕ) : ℤ) (-1)

end

end A340745.P567172260276270967

/-! ## A340745.P17356747135241525365

`∑[∏{p}[n, val(#, 3)]]-1+n`
-/

namespace A340745.P17356747135241525365
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), SequenceMachineLib.valuation p 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 1 + (n : ℤ)

end

end A340745.P17356747135241525365

/-!
# A340746: Numbers in array A322744 that do not have a unique decomposition into numbers of A307002 and are not equal to A322744(n,k), n > 1, k in the sequence.

The programs for A340746, there is no canonical definition to state claims against.
-/

/-! ## A340746.P9552577402183388431

`A340747(∑[∏{e}[A207397(n)+1, #!]])`
-/

namespace A340746.P9552577402183388431
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207397 n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n).natAbs, Nat.factorial (Nat.factorization (f2 n).natAbs p)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340747 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A340746.P9552577402183388431

/-!
# A340749: Fermat weak pseudoprimes k to a base d, where d | k and 1 < d < k.

The programs for A340749, there is no canonical definition to state claims against.
-/

/-! ## A340749.P4028895667560304124

`lt[1, A371883(n+1)]+1`
-/

namespace A340749.P4028895667560304124
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371883 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A340749.P4028895667560304124

/-! ## A340749.P12794105178054627805

`A024619(A253643(n+1)%A319033(n+2))`
-/

namespace A340749.P12794105178054627805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024619 (Int.tmod (A253643 (n + 1)) (A319033 (n + 2))).toNat

end

end A340749.P12794105178054627805

/-! ## A340749.P2299646769959850263

`A324455(lt[A305466(n), A321905(3*n+2)])`
-/

namespace A340749.P2299646769959850263
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305466 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321905 (3 * n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324455 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A340749.P2299646769959850263

/-! ## A340749.P13032514432771935142

`A024619(lt[A347462(n), A376817(n+2)])`
-/

namespace A340749.P13032514432771935142
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347462 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376817 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024619 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A340749.P13032514432771935142

/-! ## A340749.P5004236065038249102

`A390289(A077168(n))`
-/

namespace A340749.P5004236065038249102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390289 (A077168 n).toNat

end

end A340749.P5004236065038249102

/-!
# A340750: Primes p such that the number of primes that divide p-q for at least one prime q < p is prime.

The programs for A340750, there is no canonical definition to state claims against.
-/

/-! ## A340750.P2750856164739016277

`p?[A114802(n+1)-A124449(n+1)]`
-/

namespace A340750.P2750856164739016277
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114802 (n + 1) - A124449 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A340750.P2750856164739016277

/-!
# A340752: a(n) is the least prime p such that there is at least one prime <= p in each congruence class mod prime(n).

The programs for A340752, there is no canonical definition to state claims against.
-/

/-! ## A340752.P14413781745336721545

`A000040(A178215(n+1))`
-/

namespace A340752.P14413781745336721545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A178215 (n + 1)).toNat

end

end A340752.P14413781745336721545

/-! ## A340752.P11609843586856684161

`A038026(Δ[A007504(n)])`
-/

namespace A340752.P11609843586856684161
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038026 (f1 (n + 1) - f1 n).toNat

end

end A340752.P11609843586856684161

/-! ## A340752.P12723507391303442571

`p?[A010051(n+1)*A038026(n+1)]`
-/

namespace A340752.P12723507391303442571
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (n + 1) * A038026 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A340752.P12723507391303442571

/-! ## A340752.P15507360413333611626

`p?[A038026(n+2)*A078899(n+2)]`
-/

namespace A340752.P15507360413333611626
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038026 (n + 2) * A078899 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A340752.P15507360413333611626

/-!
# A340756: Number of partitions of n into 4 semiprime parts.

The programs for A340756, there is no canonical definition to state claims against.
-/

/-! ## A340756.P7420944944170760114

`A025431(A295797(n+3)+2)`
-/

namespace A340756.P7420944944170760114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025431 (A295797 (n + 3) + 2).toNat

end

end A340756.P7420944944170760114

/-! ## A340756.P5844374424459738407

`A384781(A342335(n))+A131576(n+5)`
-/

namespace A340756.P5844374424459738407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384781 (A342335 n).toNat + A131576 (n + 5)

end

end A340756.P5844374424459738407

/-! ## A340756.P16511301941146416552

`A029377(eq[1, A286320(n)])`
-/

namespace A340756.P16511301941146416552
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286320 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029377 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A340756.P16511301941146416552

/-! ## A340756.P972379105299903717

`A115623(3*A317877(n+1))`
-/

namespace A340756.P972379105299903717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115623 (3 * A317877 (n + 1)).toNat

end

end A340756.P972379105299903717

/-! ## A340756.P1729971611290685698

`A001221(A186084(n)+A072479(n+1))`
-/

namespace A340756.P1729971611290685698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A186084 n + A072479 (n + 1)).toNat

end

end A340756.P1729971611290685698

/-!
# A340759: Primes p such that 2*p+3*q is prime, where q is the next prime after p.

The programs for A340759, there is no canonical definition to state claims against.
-/

/-! ## A340759.P2441102933637902199

`eq[A282243(n+1), A323349(n)]`
-/

namespace A340759.P2441102933637902199
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282243 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323349 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A340759.P2441102933637902199

/-! ## A340759.P11651692553601449118

`A301916(n+1)-A186685(A022553(n))`
-/

namespace A340759.P11651692553601449118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A301916 (n + 1) - A186685 (A022553 n).toNat

end

end A340759.P11651692553601449118

/-! ## A340759.P8105010442880151105

`eq[A335405(n), A373833(A055105(n+1))]`
-/

namespace A340759.P8105010442880151105
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335405 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373833 (A055105 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A340759.P8105010442880151105

/-! ## A340759.P9103578603078205402

`eq[A165413(A323050(n+1)), A323774(n)]`
-/

namespace A340759.P9103578603078205402
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165413 (A323050 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323774 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A340759.P9103578603078205402

/-! ## A340759.P5031861708281811242

`A000040(A308197(n+1)%A255739(n+3))`
-/

namespace A340759.P5031861708281811242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (Int.tmod (A308197 (n + 1)) (A255739 (n + 3))).toNat

end

end A340759.P5031861708281811242

/-!
# A340760: Number of partitions of n into 4 parts whose largest 3 parts have the same parity.

The programs for A340760, the canonical program `A340760.P1729854259441065975` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A340760 has offset 0).

The definition of A340760 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A340760.P1729854259441065975

`ogf(x^4/(1-x^2-x^3-2x^4+x^5+2x^6+2x^7+x^8-2x^9-x^10-x^11+x^13))`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A340760

/-- `ogf(x^4/(1-x^2-x^3-2x^4+x^5+2x^6+2x^7+x^8-2x^9-x^10-x^11+x^13))` -/
def P1729854259441065975.Spec : Prop :=
  ∀ n, P1729854259441065975.a n = A340760 n

theorem P1729854259441065975.correct : P1729854259441065975.Spec := by
  intro n
  simp only [A340760]

end A340760

/-! ## A340760.P7898734539021318041

`Δ[A308733(abs(1-n))]`
-/

namespace A340760.P7898734539021318041
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308733 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A340760.P7898734539021318041

namespace A340760

/-- `Δ[A308733(abs(1-n))]` -/
def P7898734539021318041.Spec : Prop :=
  ∀ n, P7898734539021318041.a n = A340760 n

end A340760

/-! ## A340760.P3075537896419555514

`A008763(∑[1-a(n-1)])` with `a(0)=2`
-/

namespace A340760.P3075537896419555514
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f1 =>
  1 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008763 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A340760.P3075537896419555514

namespace A340760

/-- `A008763(∑[1-a(n-1)])` -/
def P3075537896419555514.Spec : Prop :=
  ∀ n, P3075537896419555514.a n = A340760 n

end A340760

/-! ## A340760.P423088677208087856

`A029356(A402293(n))`
-/

namespace A340760.P423088677208087856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029356 (A402293 n).toNat

end

end A340760.P423088677208087856

namespace A340760

/-- `A029356(A402293(n))` -/
def P423088677208087856.Spec : Prop :=
  ∀ n, P423088677208087856.a n = A340760 n

end A340760

/-! ## A340760.P14310277556292705294

`A307966(n+3)-A308096(n+3)`
-/

namespace A340760.P14310277556292705294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307966 (n + 3) - A308096 (n + 3)

end

end A340760.P14310277556292705294

namespace A340760

/-- `A307966(n+3)-A308096(n+3)` -/
def P14310277556292705294.Spec : Prop :=
  ∀ n, P14310277556292705294.a n = A340760 n

end A340760

/-! ## A340760.P3904732440725257778

`2*A308096(n+1)-A336973(n+1)`
-/

namespace A340760.P3904732440725257778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A308096 (n + 1) - A336973 (n + 1)

end

end A340760.P3904732440725257778

namespace A340760

/-- `2*A308096(n+1)-A336973(n+1)` -/
def P3904732440725257778.Spec : Prop :=
  ∀ n, P3904732440725257778.a n = A340760 n

end A340760

/-!
# A340761: Number of partitions of n into 4 parts whose 'middle' two parts have the same parity.

The programs for A340761, the canonical program `A340761.P12690093205737544502` is in `Seq.B001.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A340761 has offset 0).

The definition of A340761 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1482 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A340761.P12690093205737544502

`A026810(n)-a(n-2)` with `a(0)=0, a(1)=0`

The canonical program, it is in `Seq.B001.C013`.
-/

namespace A340761

/-- `A026810(n)-a(n-2)` -/
def P12690093205737544502.Spec : Prop :=
  ∀ n, P12690093205737544502.a n = A340761 n

theorem P12690093205737544502.correct : P12690093205737544502.Spec := by
  intro n
  simp only [A340761]

end A340761

/-! ## A340761.P18121931530306294859

`∑[A005044(abs(1-n))]-a(n-2)` with `a(0)=0, a(1)=0, a(2)=0`
-/

namespace A340761.P18121931530306294859
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005044 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 0] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j - a (n - 2)

end

end A340761.P18121931530306294859

namespace A340761

/-- `∑[A005044(abs(1-n))]-a(n-2)` -/
def P18121931530306294859.Spec : Prop :=
  ∀ n, P18121931530306294859.a n = A340761 n

end A340761

/-! ## A340761.P145423758084608139

`∑[A308068(abs(A097062(n)))]`
-/

namespace A340761.P145423758084608139
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308068 |A097062 n|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A340761.P145423758084608139

namespace A340761

/-- `∑[A308068(abs(A097062(n)))]` -/
def P145423758084608139.Spec : Prop :=
  ∀ n, P145423758084608139.a n = A340761 n

end A340761

/-! ## A340761.P14181038026449728434

`∑[A130518(A110657(n+2))]`
-/

namespace A340761.P14181038026449728434
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130518 (A110657 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A340761.P14181038026449728434

namespace A340761

/-- `∑[A130518(A110657(n+2))]` -/
def P14181038026449728434.Spec : Prop :=
  ∀ n, P14181038026449728434.a n = A340761 n

end A340761

/-! ## A340761.P12046153759297517776

`∑[A062781(A110657(n+6))]`
-/

namespace A340761.P12046153759297517776
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062781 (A110657 (n + 6)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A340761.P12046153759297517776

namespace A340761

/-- `∑[A062781(A110657(n+6))]` -/
def P12046153759297517776.Spec : Prop :=
  ∀ n, P12046153759297517776.a n = A340761 n

end A340761

/-! ## A340761.P10183707214949526643

`A340760(abs(1-n))+A340760(n)`
-/

namespace A340761.P10183707214949526643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340760 |1 - (n : ℤ)|.toNat + A340760 n

end

end A340761.P10183707214949526643

namespace A340761

/-- `A340760(abs(1-n))+A340760(n)` -/
def P10183707214949526643.Spec : Prop :=
  ∀ n, P10183707214949526643.a n = A340761 n

end A340761

/-! ## A340761.P17968143787393141412

`abs(a(n-2)-A288165(A008486(n)))` with `a(0)=0, a(1)=0`
-/

namespace A340761.P17968143787393141412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0] fun n a =>
  |a (n - 2) - A288165 (A008486 n).toNat|

end

end A340761.P17968143787393141412

namespace A340761

/-- `abs(a(n-2)-A288165(A008486(n)))` -/
def P17968143787393141412.Spec : Prop :=
  ∀ n, P17968143787393141412.a n = A340761 n

end A340761

/-! ## A340761.P1152438168051190595

`∑[A130518(A030451(A028242(n)))]`
-/

namespace A340761.P1152438168051190595
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130518 (A030451 (A028242 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A340761.P1152438168051190595

namespace A340761

/-- `∑[A130518(A030451(A028242(n)))]` -/
def P1152438168051190595.Spec : Prop :=
  ∀ n, P1152438168051190595.a n = A340761 n

end A340761

/-! ## A340761.P5512641547828165976

`A029268(A008585(n))-A025767(n)`
-/

namespace A340761.P5512641547828165976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029268 (A008585 n).toNat - A025767 n

end

end A340761.P5512641547828165976

namespace A340761

/-- `A029268(A008585(n))-A025767(n)` -/
def P5512641547828165976.Spec : Prop :=
  ∀ n, P5512641547828165976.a n = A340761 n

end A340761

/-! ## A340761.P5897348886977295457

`∑[A130518(A028242(A028242(n)+1))]`
-/

namespace A340761.P5897348886977295457
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130518 (A028242 (A028242 n + 1).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A340761.P5897348886977295457

namespace A340761

/-- `∑[A130518(A028242(A028242(n)+1))]` -/
def P5897348886977295457.Spec : Prop :=
  ∀ n, P5897348886977295457.a n = A340761 n

end A340761

/-!
# A340762: Numbers k such that iterations of phi(k), phi(phi(k)), ... end in ... 4, 2, 1.

The programs for A340762, the canonical program `A340762.P17623527530836035086` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A340762 has offset 1).

The definition of A340762 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A340762.P16765257307571260635

`eq[2, a(A000010(n))!]` with `a(0)=0, a(1)=0, a(2)=0, a(3)=0, a(4)=2`
-/

namespace A340762.P16765257307571260635
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 0, 0, 2] fun n f2 =>
  Nat.factorial (f2 (A000010 n).toNat)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A340762.P16765257307571260635

namespace A340762

/-- `eq[2, a(A000010(n))!]` -/
def P16765257307571260635.Spec : Prop :=
  ∀ n, (P16765257307571260635.a n : ℤ) = A340762 (n + 1)

end A340762

/-! ## A340762.P17623527530836035086

`eq[2, A000005(a(A000010(n)))]` with `a(0)=1, a(1)=0, a(2)=1, a(3)=0, a(4)=2`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A340762

/-- `eq[2, A000005(a(A000010(n)))]` -/
def P17623527530836035086.Spec : Prop :=
  ∀ n, (P17623527530836035086.a n : ℤ) = A340762 (n + 1)

theorem P17623527530836035086.correct : P17623527530836035086.Spec := by
  intro n
  simp only [A340762, Nat.add_sub_cancel]

end A340762

/-! ## A340762.P17520104006749922984

`eq[2, A031067(a(A000010(n)))]` with `a(0)=0, a(1)=0, a(2)=3, a(3)=1, a(4)=2`
-/

namespace A340762.P17520104006749922984
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 3, 1, 2] fun n f2 =>
  A031067 (f2 (A000010 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A340762.P17520104006749922984

namespace A340762

/-- `eq[2, A031067(a(A000010(n)))]` -/
def P17520104006749922984.Spec : Prop :=
  ∀ n, (P17520104006749922984.a n : ℤ) = A340762 (n + 1)

end A340762

/-! ## A340762.P6764040154696781817

`eq[1, A158298(a(A000010(n)))]` with `a(0)=2, a(1)=3, a(2)=2, a(3)=3, a(4)=1`
-/

namespace A340762.P6764040154696781817
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2, 3, 2, 3, 1] fun n f2 =>
  A158298 (f2 (A000010 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A340762.P6764040154696781817

namespace A340762

/-- `eq[1, A158298(a(A000010(n)))]` -/
def P6764040154696781817.Spec : Prop :=
  ∀ n, (P6764040154696781817.a n : ℤ) = A340762 (n + 1)

end A340762

/-! ## A340762.P1341657289932033149

`eq[2, A052297(a(A000010(n+1)-1)+1)]+1` with `a(0)=1, a(1)=0, a(2)=0, a(3)=2`
-/

namespace A340762.P1341657289932033149
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0, 2] fun n f2 =>
  A052297 (f2 (A000010 (n + 1) - 1).toNat + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A340762.P1341657289932033149

namespace A340762

/-- `eq[2, A052297(a(A000010(n+1)-1)+1)]+1` -/
def P1341657289932033149.Spec : Prop :=
  ∀ n, (P1341657289932033149.a n : ℤ) = A340762 (n + 1)

end A340762

/-! ## A340762.P9125283965783042527

`lt[2, A049113(n+1)]+1`
-/

namespace A340762.P9125283965783042527
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049113 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A340762.P9125283965783042527

namespace A340762

/-- `lt[2, A049113(n+1)]+1` -/
def P9125283965783042527.Spec : Prop :=
  ∀ n, (P9125283965783042527.a n : ℤ) = A340762 (n + 1)

end A340762

/-! ## A340762.P6333245130829628004

`lt[2, A049116(n+1)]+1`
-/

namespace A340762.P6333245130829628004
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049116 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A340762.P6333245130829628004

namespace A340762

/-- `lt[2, A049116(n+1)]+1` -/
def P6333245130829628004.Spec : Prop :=
  ∀ n, (P6333245130829628004.a n : ℤ) = A340762 (n + 1)

end A340762

/-! ## A340762.P12083803774642365686

`A020725(lt[2, A049116(n+1)])`
-/

namespace A340762.P12083803774642365686
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049116 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A340762.P12083803774642365686

namespace A340762

/-- `A020725(lt[2, A049116(n+1)])` -/
def P12083803774642365686.Spec : Prop :=
  ∀ n, P12083803774642365686.a n = A340762 (n + 1)

end A340762

/-! ## A340762.P9773516195721508268

`lt[2, A049116(A000007(n)+n)]`
-/

namespace A340762.P9773516195721508268
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049116 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A340762.P9773516195721508268

namespace A340762

/-- `lt[2, A049116(A000007(n)+n)]` -/
def P9773516195721508268.Spec : Prop :=
  ∀ n, (P9773516195721508268.a n : ℤ) = A340762 (n + 1)

end A340762

/-! ## A340762.P8235623633214252145

`lt[2, A049116(abs(A000007(n)-n))]`
-/

namespace A340762.P8235623633214252145
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049116 |A000007 n - (n : ℤ)|.toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A340762.P8235623633214252145

namespace A340762

/-- `lt[2, A049116(abs(A000007(n)-n))]` -/
def P8235623633214252145.Spec : Prop :=
  ∀ n, (P8235623633214252145.a n : ℤ) = A340762 (n + 1)

end A340762

/-! ## A340762.P13432994461950866586

`eq[1, dr(a(A225530(n)))]` with `a(0)=2, a(1)=4, a(2)=-3, a(3)=0, a(4)=1`
-/

namespace A340762.P13432994461950866586
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2, 4, -3, 0, 1] fun n f2 =>
  (SequenceMachineLib.digitalRoot (f2 (A225530 n).toNat) : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A340762.P13432994461950866586

namespace A340762

/-- `eq[1, dr(a(A225530(n)))]` -/
def P13432994461950866586.Spec : Prop :=
  ∀ n, (P13432994461950866586.a n : ℤ) = A340762 (n + 1)

end A340762

/-!
# A340763: Number of primes p <= n that are congruent to 1 modulo 3.

The programs for A340763, the canonical program `A340763.P400008052296073909` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A340763 has offset 1).

The definition of A340763 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A340763.P400008052296073909

`∑[char[p?[3*n+1]-1]]`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A340763

/-- `∑[char[p?[3*n+1]-1]]` -/
def P400008052296073909.Spec : Prop :=
  ∀ n, (P400008052296073909.a n : ℤ) = A340763 (n + 1)

theorem P400008052296073909.correct : P400008052296073909.Spec := by
  intro n
  simp only [A340763, Nat.add_sub_cancel]

end A340763

/-! ## A340763.P1876778496409801342

`∑[∑{e}[5^(n%3)+n, #]!%2]-1`
-/

namespace A340763.P1876778496409801342
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 ^ (n % 3) + n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (∑ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p) % 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 1

end

end A340763.P1876778496409801342

namespace A340763

/-- `∑[∑{e}[5^(n%3)+n, #]!%2]-1` -/
def P1876778496409801342.Spec : Prop :=
  ∀ n, P1876778496409801342.a n = A340763 (n + 1)

end A340763

/-! ## A340763.P17683309906066728861

`∑[∑{p}[C((n+2)%3, 2)+n, val(#, n+1)]]`
-/

namespace A340763.P17683309906066728861
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ((n + 2) % 3) 2 + n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n), SequenceMachineLib.valuation p (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A340763.P17683309906066728861

namespace A340763

/-- `∑[∑{p}[C((n+2)%3, 2)+n, val(#, n+1)]]` -/
def P17683309906066728861.Spec : Prop :=
  ∀ n, (P17683309906066728861.a n : ℤ) = A340763 (n + 1)

end A340763

/-! ## A340763.P16196679590193478172

`fp[A002476(n+1)-1]`
-/

namespace A340763.P16196679590193478172
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002476 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A340763.P16196679590193478172

namespace A340763

/-- `fp[A002476(n+1)-1]` -/
def P16196679590193478172.Spec : Prop :=
  ∀ n, (P16196679590193478172.a n : ℤ) = A340763 (n + 1)

end A340763

/-! ## A340763.P18365782476188613375

`∑[char[A002476(1+n)-1]]`
-/

namespace A340763.P18365782476188613375
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002476 (1 + n) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A340763.P18365782476188613375

namespace A340763

/-- `∑[char[A002476(1+n)-1]]` -/
def P18365782476188613375.Spec : Prop :=
  ∀ n, (P18365782476188613375.a n : ℤ) = A340763 (n + 1)

end A340763

/-! ## A340763.P10788935212841436691

`∑[char[A070850(n+1)-1]]`
-/

namespace A340763.P10788935212841436691
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070850 (n + 1) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A340763.P10788935212841436691

namespace A340763

/-- `∑[char[A070850(n+1)-1]]` -/
def P10788935212841436691.Spec : Prop :=
  ∀ n, (P10788935212841436691.a n : ℤ) = A340763 (n + 1)

end A340763

/-! ## A340763.P5047359246593291239

`∑[char[A007645(n+2)-1]]`
-/

namespace A340763.P5047359246593291239
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007645 (n + 2) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A340763.P5047359246593291239

namespace A340763

/-- `∑[char[A007645(n+2)-1]]` -/
def P5047359246593291239.Spec : Prop :=
  ∀ n, (P5047359246593291239.a n : ℤ) = A340763 (n + 1)

end A340763

/-! ## A340763.P14098774275246556635

`∑[char[3*A024892(n+1)]]`
-/

namespace A340763.P14098774275246556635
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A024892 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A340763.P14098774275246556635

namespace A340763

/-- `∑[char[3*A024892(n+1)]]` -/
def P14098774275246556635.Spec : Prop :=
  ∀ n, (P14098774275246556635.a n : ℤ) = A340763 (n + 1)

end A340763

/-! ## A340763.P16813535609106087869

`∑[C(3, A320116(n+1))]-3`
-/

namespace A340763.P16813535609106087869
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 3 (A320116 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 3

end

end A340763.P16813535609106087869

namespace A340763

/-- `∑[C(3, A320116(n+1))]-3` -/
def P16813535609106087869.Spec : Prop :=
  ∀ n, P16813535609106087869.a n = A340763 (n + 1)

end A340763

/-! ## A340763.P4720638107957954758

`fp[A123365(n+1)-1]-1`
-/

namespace A340763.P4720638107957954758
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123365 (n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 : ℤ) - 1

end

end A340763.P4720638107957954758

namespace A340763

/-- `fp[A123365(n+1)-1]-1` -/
def P4720638107957954758.Spec : Prop :=
  ∀ n, P4720638107957954758.a n = A340763 (n + 1)

end A340763

/-! ## A340763.P7607706409799683442

`∑[char[record[A057063(3*n+4)]]]`
-/

namespace A340763.P7607706409799683442
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057063 (3 * n + 4)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A340763.P7607706409799683442

namespace A340763

/-- `∑[char[record[A057063(3*n+4)]]]` -/
def P7607706409799683442.Spec : Prop :=
  ∀ n, (P7607706409799683442.a n : ℤ) = A340763 (n + 1)

end A340763

/-! ## A340763.P8779952277784862779

`∑[char[3*n]*A010051(n+1)]`
-/

namespace A340763.P8779952277784862779
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ) * A010051 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A340763.P8779952277784862779

namespace A340763

/-- `∑[char[3*n]*A010051(n+1)]` -/
def P8779952277784862779.Spec : Prop :=
  ∀ n, P8779952277784862779.a n = A340763 (n + 1)

end A340763

/-! ## A340763.P10130454241967412251

`∑[char[6*n]*A105661(n+1)]`
-/

namespace A340763.P10130454241967412251
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6 * n

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ) * A105661 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A340763.P10130454241967412251

namespace A340763

/-- `∑[char[6*n]*A105661(n+1)]` -/
def P10130454241967412251.Spec : Prop :=
  ∀ n, P10130454241967412251.a n = A340763 (n + 1)

end A340763

/-! ## A340763.P11397414339426198485

`∑[(1-n²%3)%A049076(n+1)]`
-/

namespace A340763.P11397414339426198485
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (1 - ((n ^ 2 % 3 : ℕ) : ℤ)) (A049076 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A340763.P11397414339426198485

namespace A340763

/-- `∑[(1-n²%3)%A049076(n+1)]` -/
def P11397414339426198485.Spec : Prop :=
  ∀ n, P11397414339426198485.a n = A340763 (n + 1)

end A340763

/-! ## A340763.P16536699011277657057

`A340764(n+1)-A321856(n+1)`
-/

namespace A340763.P16536699011277657057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340764 (n + 1) - A321856 (n + 1)

end

end A340763.P16536699011277657057

namespace A340763

/-- `A340764(n+1)-A321856(n+1)` -/
def P16536699011277657057.Spec : Prop :=
  ∀ n, P16536699011277657057.a n = A340763 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16536699011277657057.correct : P16536699011277657057.Spec := by
  sequence_tactic Tactics.unfold_references [A340763] [A340763.P16536699011277657057.a, A340763.P400008052296073909.f3, A340763.P400008052296073909.f2, A340763.P400008052296073909.f1, A340763.P400008052296073909.a] [A321856, A321856.P5955438199754994366.a, A340764, A340764.P6242509030891960440.f2, A340764.P6242509030891960440.f1, A340764.P6242509030891960440.a, A061007, A061007.P1649170130193805129.f1, A061007.P1649170130193805129.a] {features := ["zpow"]}

end A340763

/-! ## A340763.P10531623327152637855

`∑[A239961(C(3, A320116(n+1))+1)]`
-/

namespace A340763.P10531623327152637855
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239961 (Nat.choose 3 (A320116 (n + 1)).toNat + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A340763.P10531623327152637855

namespace A340763

/-- `∑[A239961(C(3, A320116(n+1))+1)]` -/
def P10531623327152637855.Spec : Prop :=
  ∀ n, P10531623327152637855.a n = A340763 (n + 1)

end A340763

/-! ## A340763.P7755912228011374978

`∑[floor(A055668(n+1)/2)]`
-/

namespace A340763.P7755912228011374978
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A055668 (n + 1) : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A340763.P7755912228011374978

namespace A340763

/-- `∑[floor(A055668(n+1)/2)]` -/
def P7755912228011374978.Spec : Prop :=
  ∀ n, P7755912228011374978.a n = A340763 (n + 1)

end A340763

/-! ## A340763.P9009595107240300168

`∑[col(A055667(n+1)%5)]`
-/

namespace A340763.P9009595107240300168
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (Int.tmod (A055667 (n + 1)) 5).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A340763.P9009595107240300168

namespace A340763

/-- `∑[col(A055667(n+1)%5)]` -/
def P9009595107240300168.Spec : Prop :=
  ∀ n, (P9009595107240300168.a n : ℤ) = A340763 (n + 1)

end A340763

/-! ## A340763.P17519785525410212914

`∑[char[eq[A227128(n+1), n]]]`
-/

namespace A340763.P17519785525410212914
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227128 (n + 1)

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f3 j = (f4 j : ℤ)) n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A340763.P17519785525410212914

namespace A340763

/-- `∑[char[eq[A227128(n+1), n]]]` -/
def P17519785525410212914.Spec : Prop :=
  ∀ n, (P17519785525410212914.a n : ℤ) = A340763 (n + 1)

end A340763

/-! ## A340763.P18382172902315626313

`∑[char[A143430(n+1)-1]]`
-/

namespace A340763.P18382172902315626313
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143430 (n + 1) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A340763.P18382172902315626313

namespace A340763

/-- `∑[char[A143430(n+1)-1]]` -/
def P18382172902315626313.Spec : Prop :=
  ∀ n, (P18382172902315626313.a n : ℤ) = A340763 (n + 1)

end A340763

/-!
# A340764: Number of primes p <= n that are congruent to 2 modulo 3.

The programs for A340764, the canonical program `A340764.P6242509030891960440` is in `Seq.B001.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A340764 has offset 1).

The definition of A340764 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A340764.P15143247270653479743

`∑[char[p?[3*n-1]-1]]`
-/

namespace A340764.P15143247270653479743
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * n : ℤ) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => (f3 j).toNat.Prime) n) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A340764.P15143247270653479743

namespace A340764

/-- `∑[char[p?[3*n-1]-1]]` -/
def P15143247270653479743.Spec : Prop :=
  ∀ n, (P15143247270653479743.a n : ℤ) = A340764 (n + 1)

end A340764

/-! ## A340764.P8488552871666652871

`∑[((n*∑{p}[n+1, floor(#/(n+1))])%3)%2]`
-/

namespace A340764.P8488552871666652871
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Int.tmod ((n : ℤ) * (∑ p ∈ Nat.primeFactors (f2 n), ⌊(p : ℚ) / (n + 1 : ℚ)⌋)) 3) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A340764.P8488552871666652871

namespace A340764

/-- `∑[((n*∑{p}[n+1, floor(#/(n+1))])%3)%2]` -/
def P8488552871666652871.Spec : Prop :=
  ∀ n, P8488552871666652871.a n = A340764 (n + 1)

end A340764

/-! ## A340764.P58965425395481020

`∑[((n*floor(n^(1-∑{e}[n+1, #])))%3)%2]`
-/

namespace A340764.P58965425395481020
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Int.tmod ((n : ℤ) * ⌊(n : ℚ) ^ (1 - ((∑ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p : ℕ) : ℤ) : ℤ)⌋) 3) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A340764.P58965425395481020

namespace A340764

/-- `∑[((n*floor(n^(1-∑{e}[n+1, #])))%3)%2]` -/
def P58965425395481020.Spec : Prop :=
  ∀ n, P58965425395481020.a n = A340764 (n + 1)

end A340764

/-! ## A340764.P1339937504122944989

`fp[A003627(n+1)-1]`
-/

namespace A340764.P1339937504122944989
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003627 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A340764.P1339937504122944989

namespace A340764

/-- `fp[A003627(n+1)-1]` -/
def P1339937504122944989.Spec : Prop :=
  ∀ n, (P1339937504122944989.a n : ℤ) = A340764 (n + 1)

end A340764

/-! ## A340764.P836858296270977553

`∑[char[A003627(1+n)-1]]`
-/

namespace A340764.P836858296270977553
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003627 (1 + n) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A340764.P836858296270977553

namespace A340764

/-- `∑[char[A003627(1+n)-1]]` -/
def P836858296270977553.Spec : Prop :=
  ∀ n, (P836858296270977553.a n : ℤ) = A340764 (n + 1)

end A340764

/-! ## A340764.P12620522871230490971

`∑[char[eq[2, A293450(n+1)]]]`
-/

namespace A340764.P12620522871230490971
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293450 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f3 j : ℤ) = f4 j) n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A340764.P12620522871230490971

namespace A340764

/-- `∑[char[eq[2, A293450(n+1)]]]` -/
def P12620522871230490971.Spec : Prop :=
  ∀ n, (P12620522871230490971.a n : ℤ) = A340764 (n + 1)

end A340764

/-! ## A340764.P3923997346912257219

`∑[C(A005074(n+1), n+1)]`
-/

namespace A340764.P3923997346912257219
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A005074 (n + 1)).toNat (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A340764.P3923997346912257219

namespace A340764

/-- `∑[C(A005074(n+1), n+1)]` -/
def P3923997346912257219.Spec : Prop :=
  ∀ n, (P3923997346912257219.a n : ℤ) = A340764 (n + 1)

end A340764

/-! ## A340764.P14934798407690756626

`∑[and(n%3, A010051(n+1))]`
-/

namespace A340764.P14934798407690756626
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land ((n % 3 : ℕ) : ℤ) (A010051 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A340764.P14934798407690756626

namespace A340764

/-- `∑[and(n%3, A010051(n+1))]` -/
def P14934798407690756626.Spec : Prop :=
  ∀ n, P14934798407690756626.a n = A340764 (n + 1)

end A340764

/-! ## A340764.P5675931075101608205

`∑[char[record[A000010(2+3*n)]]]`
-/

namespace A340764.P5675931075101608205
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (2 + 3 * n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A340764.P5675931075101608205

namespace A340764

/-- `∑[char[record[A000010(2+3*n)]]]` -/
def P5675931075101608205.Spec : Prop :=
  ∀ n, (P5675931075101608205.a n : ℤ) = A340764 (n + 1)

end A340764

/-! ## A340764.P10430347858683675621

`∑[char[record[A003958(3*n+2)]]]`
-/

namespace A340764.P10430347858683675621
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003958 (3 * n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A340764.P10430347858683675621

namespace A340764

/-- `∑[char[record[A003958(3*n+2)]]]` -/
def P10430347858683675621.Spec : Prop :=
  ∀ n, (P10430347858683675621.a n : ℤ) = A340764 (n + 1)

end A340764

/-! ## A340764.P3584971224169813

`∑[char[record[A033879(3*n+2)]]]`
-/

namespace A340764.P3584971224169813
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033879 (3 * n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A340764.P3584971224169813

namespace A340764

/-- `∑[char[record[A033879(3*n+2)]]]` -/
def P3584971224169813.Spec : Prop :=
  ∀ n, (P3584971224169813.a n : ℤ) = A340764 (n + 1)

end A340764

/-! ## A340764.P15154867699166200862

`∑[char[record[A322352(3*n+2)]]]`
-/

namespace A340764.P15154867699166200862
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322352 (3 * n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A340764.P15154867699166200862

namespace A340764

/-- `∑[char[record[A322352(3*n+2)]]]` -/
def P15154867699166200862.Spec : Prop :=
  ∀ n, (P15154867699166200862.a n : ℤ) = A340764 (n + 1)

end A340764

/-! ## A340764.P1036926051402129230

`∑[char[record[A326147(3*n+2)]]]`
-/

namespace A340764.P1036926051402129230
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326147 (3 * n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A340764.P1036926051402129230

namespace A340764

/-- `∑[char[record[A326147(3*n+2)]]]` -/
def P1036926051402129230.Spec : Prop :=
  ∀ n, (P1036926051402129230.a n : ℤ) = A340764 (n + 1)

end A340764

/-! ## A340764.P18167247455815339958

`∑[A010051(n*∑[n]%3+1)]`
-/

namespace A340764.P18167247455815339958
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (n * ((∑ j ∈ Finset.range (n + 1), f2 j) % 3) + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A340764.P18167247455815339958

namespace A340764

/-- `∑[A010051(n*∑[n]%3+1)]` -/
def P18167247455815339958.Spec : Prop :=
  ∀ n, P18167247455815339958.a n = A340764 (n + 1)

end A340764

/-! ## A340764.P6242509030891960440

`∑[(∑[n]*A061007(n+1))%3]`

The canonical program, it is in `Seq.B001.C013`.
-/

namespace A340764

/-- `∑[(∑[n]*A061007(n+1))%3]` -/
def P6242509030891960440.Spec : Prop :=
  ∀ n, P6242509030891960440.a n = A340764 (n + 1)

theorem P6242509030891960440.correct : P6242509030891960440.Spec := by
  intro n
  simp only [A340764, Nat.add_sub_cancel]

end A340764

/-! ## A340764.P4329613646521706549

`∑[(∑[n]*A080339(n+1))%3]`
-/

namespace A340764.P4329613646521706549
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) * A080339 (n + 1)) 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A340764.P4329613646521706549

namespace A340764

/-- `∑[(∑[n]*A080339(n+1))%3]` -/
def P4329613646521706549.Spec : Prop :=
  ∀ n, P4329613646521706549.a n = A340764 (n + 1)

end A340764

/-! ## A340764.P12146584755976501696

`∑[char[record[A006530(3*n+2)]-1]]`
-/

namespace A340764.P12146584755976501696
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (3 * n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A340764.P12146584755976501696

namespace A340764

/-- `∑[char[record[A006530(3*n+2)]-1]]` -/
def P12146584755976501696.Spec : Prop :=
  ∀ n, (P12146584755976501696.a n : ℤ) = A340764 (n + 1)

end A340764

/-! ## A340764.P13872092101842188547

`∑[char[record[A020639(3*n+2)]-1]]`
-/

namespace A340764.P13872092101842188547
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (3 * n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A340764.P13872092101842188547

namespace A340764

/-- `∑[char[record[A020639(3*n+2)]-1]]` -/
def P13872092101842188547.Spec : Prop :=
  ∀ n, (P13872092101842188547.a n : ℤ) = A340764 (n + 1)

end A340764

/-! ## A340764.P6700809059298126297

`∑[C(A080425(n), A073182(n+1))]`
-/

namespace A340764.P6700809059298126297
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A080425 n).toNat (A073182 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A340764.P6700809059298126297

namespace A340764

/-- `∑[C(A080425(n), A073182(n+1))]` -/
def P6700809059298126297.Spec : Prop :=
  ∀ n, (P6700809059298126297.a n : ℤ) = A340764 (n + 1)

end A340764

/-! ## A340764.P4178170604373748566

`A340763(n+1)+A321856(n+1)`
-/

namespace A340764.P4178170604373748566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340763 (n + 1) + A321856 (n + 1)

end

end A340764.P4178170604373748566

namespace A340764

/-- `A340763(n+1)+A321856(n+1)` -/
def P4178170604373748566.Spec : Prop :=
  ∀ n, P4178170604373748566.a n = A340764 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4178170604373748566.correct : P4178170604373748566.Spec := by
  sequence_tactic Tactics.unfold_references [A340764] [A340764.P4178170604373748566.a, A340764.P6242509030891960440.f2, A340764.P6242509030891960440.f1, A340764.P6242509030891960440.a] [A061007, A061007.P1649170130193805129.f1, A061007.P1649170130193805129.a, A321856, A321856.P5955438199754994366.a, A340763, A340763.P400008052296073909.f3, A340763.P400008052296073909.f2, A340763.P400008052296073909.f1, A340763.P400008052296073909.a] {features := ["zpow"]}

end A340764

/-!
# A340765: Numbers k such that iterations of phi(k), phi(phi(k)), ... end in ... 6, 2, 1.

The programs for A340765, there is no canonical definition to state claims against.
-/

/-! ## A340765.P3747553211885069127

`eq[2, A000005(a(A000010(n)))]` with `a(0)=0, a(1)=1, a(2)=0, a(3)=0, a(4)=1, a(5)=0, a(6)=2`
-/

namespace A340765.P3747553211885069127
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 0, 0, 1, 0, 2] fun n f2 =>
  A000005 (f2 (A000010 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A340765.P3747553211885069127

/-! ## A340765.P10833304219556039741

`eq[2, A031067(a(A000010(n)))]` with `a(0)=1, a(1)=1, a(2)=0, a(3)=0, a(4)=1, a(5)=1, a(6)=2`
-/

namespace A340765.P10833304219556039741
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 0, 0, 1, 1, 2] fun n f2 =>
  A031067 (f2 (A000010 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A340765.P10833304219556039741

/-! ## A340765.P6953431960423478500

`eq[1, A049541(a(A000010(n)))]` with `a(0)=0, a(1)=2, a(2)=2, a(3)=0, a(4)=2, a(5)=2, a(6)=1`
-/

namespace A340765.P6953431960423478500
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 2, 0, 2, 2, 1] fun n f2 =>
  A049541 (f2 (A000010 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A340765.P6953431960423478500

/-! ## A340765.P16646213676266117550

`eq[0, A025581(a(A000010(n)))]` with `a(0)=3, a(1)=2, a(2)=2, a(3)=2, a(4)=1, a(5)=1, a(6)=0`
-/

namespace A340765.P16646213676266117550
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.rec [3, 2, 2, 2, 1, 1, 0] fun n f2 =>
  A025581 (f2 (A000010 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A340765.P16646213676266117550

/-! ## A340765.P1798224006437684676

`eq[1, A158298(a(A000010(n)))]` with `a(0)=0, a(1)=0, a(2)=2, a(3)=3, a(4)=2, a(5)=3, a(6)=1`
-/

namespace A340765.P1798224006437684676
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 2, 3, 2, 3, 1] fun n f2 =>
  A158298 (f2 (A000010 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A340765.P1798224006437684676

/-!
# A340766: Number of ordered subsequences of {1,...,2n} containing at least n elements and such that the first differences contain only odd numbers.

The programs for A340766, there is no canonical definition to state claims against.
-/

/-! ## A340766.P2686142172761047394

`A345123(C(2*n+1, 2)+n)`
-/

namespace A340766.P2686142172761047394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345123 (Nat.choose (2 * n + 1) 2 + n)

end

end A340766.P2686142172761047394

/-! ## A340766.P12065592890938295946

`A345123(∑[4*n])`
-/

namespace A340766.P12065592890938295946
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345123 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A340766.P12065592890938295946

/-! ## A340766.P17128513256640881099

`record[A345123(A286147(A286147(n)))]`
-/

namespace A340766.P17128513256640881099
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345123 (A286147 (A286147 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A340766.P17128513256640881099

/-! ## A340766.P16495203329112783076

`record[A010052(2*n+1)*A345123(n)]`
-/

namespace A340766.P16495203329112783076
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010052 (2 * n + 1) * A345123 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A340766.P16495203329112783076

/-!
# A340767: Number of primes p <= 6*n + 5 that are congruent to 2 modulo 3.

The programs for A340767, the canonical program `A340767.P5650621943417437149` is in `Seq.B002.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A340767 has offset 0).

The definition of A340767 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A340764, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A340767.P5650621943417437149

`A340764(6*n+5)`

The canonical program, it is in `Seq.B002.C007`.
-/

namespace A340767

/-- `A340764(6*n+5)` -/
def P5650621943417437149.Spec : Prop :=
  ∀ n, P5650621943417437149.a n = A340767 n

theorem P5650621943417437149.correct : P5650621943417437149.Spec := by
  intro n
  simp only [A340767]

end A340767

/-! ## A340767.P16800755676536844753

`∑[C(C(2, ∑{e}[6*n+5, #]), 2)]+1`
-/

namespace A340767.P16800755676536844753
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6 * n + 5

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Nat.choose 2 (∑ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p)) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A340767.P16800755676536844753

namespace A340767

/-- `∑[C(C(2, ∑{e}[6*n+5, #]), 2)]+1` -/
def P16800755676536844753.Spec : Prop :=
  ∀ n, (P16800755676536844753.a n : ℤ) = A340767 n

end A340767

/-! ## A340767.P13553772245177090941

`∑[floor(2/∏{e}[n+5*(n+1), #+1])]+1`
-/

namespace A340767.P13553772245177090941
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5 * (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊2 / ((∏ p ∈ Nat.primeFactors (f2 n), (Nat.factorization (f2 n) p + 1) : ℕ) : ℚ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A340767.P13553772245177090941

namespace A340767

/-- `∑[floor(2/∏{e}[n+5*(n+1), #+1])]+1` -/
def P13553772245177090941.Spec : Prop :=
  ∀ n, P13553772245177090941.a n = A340767 n

end A340767

/-! ## A340767.P3297191865864665704

`A172103(n+1)+1`
-/

namespace A340767.P3297191865864665704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172103 (n + 1) + 1

end

end A340767.P3297191865864665704

namespace A340767

/-- `A172103(n+1)+1` -/
def P3297191865864665704.Spec : Prop :=
  ∀ n, P3297191865864665704.a n = A340767 n

end A340767

/-! ## A340767.P2686925058177024362

`∑[A167020(n+1)]+1`
-/

namespace A340767.P2686925058177024362
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167020 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A340767.P2686925058177024362

namespace A340767

/-- `∑[A167020(n+1)]+1` -/
def P2686925058177024362.Spec : Prop :=
  ∀ n, P2686925058177024362.a n = A340767 n

end A340767

/-! ## A340767.P18335490265375715435

`∑[C(2, A067760(3*n))]`
-/

namespace A340767.P18335490265375715435
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (A067760 (3 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A340767.P18335490265375715435

namespace A340767

/-- `∑[C(2, A067760(3*n))]` -/
def P18335490265375715435.Spec : Prop :=
  ∀ n, (P18335490265375715435.a n : ℤ) = A340767 n

end A340767

/-! ## A340767.P9952129979491950774

`fp[A059325(n+1)]+1`
-/

namespace A340767.P9952129979491950774
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059325 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A340767.P9952129979491950774

namespace A340767

/-- `fp[A059325(n+1)]+1` -/
def P9952129979491950774.Spec : Prop :=
  ∀ n, (P9952129979491950774.a n : ℤ) = A340767 n

end A340767

/-! ## A340767.P11984948306386841996

`∑[A075743(Δ[n²])]+1`
-/

namespace A340767.P11984948306386841996
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075743 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A340767.P11984948306386841996

namespace A340767

/-- `∑[A075743(Δ[n²])]+1` -/
def P11984948306386841996.Spec : Prop :=
  ∀ n, P11984948306386841996.a n = A340767 n

end A340767

/-! ## A340767.P15108308153245967232

`1-∑[A156706(2*n+1)]`
-/

namespace A340767.P15108308153245967232
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156706 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A340767.P15108308153245967232

namespace A340767

/-- `1-∑[A156706(2*n+1)]` -/
def P15108308153245967232.Spec : Prop :=
  ∀ n, P15108308153245967232.a n = A340767 n

end A340767

/-! ## A340767.P18070171025247585309

`fp[A024898(n+1)-1]+1`
-/

namespace A340767.P18070171025247585309
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024898 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A340767.P18070171025247585309

namespace A340767

/-- `fp[A024898(n+1)-1]+1` -/
def P18070171025247585309.Spec : Prop :=
  ∀ n, (P18070171025247585309.a n : ℤ) = A340767 n

end A340767

/-! ## A340767.P17187948964481103754

`A020725(A172103(n+1))`
-/

namespace A340767.P17187948964481103754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (A172103 (n + 1)).toNat

end

end A340767.P17187948964481103754

namespace A340767

/-- `A020725(A172103(n+1))` -/
def P17187948964481103754.Spec : Prop :=
  ∀ n, P17187948964481103754.a n = A340767 n

end A340767

/-! ## A340767.P670944582332440056

`A172104(n+1)+A323011(n+1)+1`
-/

namespace A340767.P670944582332440056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172104 (n + 1) + (A323011 (n + 1) + 1)

end

end A340767.P670944582332440056

namespace A340767

/-- `A172104(n+1)+A323011(n+1)+1` -/
def P670944582332440056.Spec : Prop :=
  ∀ n, P670944582332440056.a n = A340767 n

end A340767

/-! ## A340767.P2897032050827600723

`∑[A056563(3*(n+1))]`
-/

namespace A340767.P2897032050827600723
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056563 (3 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A340767.P2897032050827600723

namespace A340767

/-- `∑[A056563(3*(n+1))]` -/
def P2897032050827600723.Spec : Prop :=
  ∀ n, P2897032050827600723.a n = A340767 n

end A340767

/-!
# A340768: Third-smallest divisor of n-th composite number.

The programs for A340768, there is no canonical definition to state claims against.
-/

/-! ## A340768.P4588519152409413790

`A292269(Δ[A053767(n)])`
-/

namespace A340768.P4588519152409413790
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053767 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292269 (f1 (n + 1) - f1 n).toNat

end

end A340768.P4588519152409413790

/-! ## A340768.P13146747532793303406

`filter[A292269(n+1), A069513(#)]`
-/

namespace A340768.P13146747532793303406
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292269 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A069513 (f1 j).toNat = 1) n)

end

end A340768.P13146747532793303406

/-! ## A340768.P12041153014708546772

`filter[A292269(n+1), A092248(#)]`
-/

namespace A340768.P12041153014708546772
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292269 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A092248 (f1 j).toNat = 1) n)

end

end A340768.P12041153014708546772

/-! ## A340768.P4982030528779194530

`filter[A292269(n+1), A101040(#)]`
-/

namespace A340768.P4982030528779194530
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292269 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A101040 (f1 j).toNat = 1) n)

end

end A340768.P4982030528779194530

/-! ## A340768.P3261415238478109951

`filter[A292269(n+1), A179770(#)]`
-/

namespace A340768.P3261415238478109951
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292269 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A179770 (f1 j).toNat = 1) n)

end

end A340768.P3261415238478109951

/-! ## A340768.P14218566831407967170

`filter[A292269(n+1), A211487(#)]`
-/

namespace A340768.P14218566831407967170
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292269 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A211487 (f1 j).toNat = 1) n)

end

end A340768.P14218566831407967170

/-! ## A340768.P324319348766850854

`filter[A292269(n+1), A252372(#)]`
-/

namespace A340768.P324319348766850854
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292269 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A252372 (f1 j).toNat = 1) n)

end

end A340768.P324319348766850854

/-! ## A340768.P12030982644379540824

`filter[A292269(n+1), A267155(#)]`
-/

namespace A340768.P12030982644379540824
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292269 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267155 (f1 j).toNat = 1) n)

end

end A340768.P12030982644379540824

/-! ## A340768.P7084831249447689598

`filter[A292269(n+1), A267810(#)]`
-/

namespace A340768.P7084831249447689598
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292269 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267810 (f1 j).toNat = 1) n)

end

end A340768.P7084831249447689598

/-! ## A340768.P17164846913522059139

`filter[A292269(n+1), A296084(#)]`
-/

namespace A340768.P17164846913522059139
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292269 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A296084 (f1 j).toNat = 1) n)

end

end A340768.P17164846913522059139

/-!
# A340769: The third-smallest divisor of n-th square number, n>1.

The programs for A340769, there is no canonical definition to state claims against.
-/

/-! ## A340769.P13085215026235575314

`A292269((2+n)²)`
-/

namespace A340769.P13085215026235575314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292269 ((2 + n) ^ 2)

end

end A340769.P13085215026235575314

/-! ## A340769.P172112095050780744

`A285323(A087207(n+2))`
-/

namespace A340769.P172112095050780744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285323 (A087207 (n + 2)).toNat

end

end A340769.P172112095050780744

/-!
# A340770: Indices k of prime numbers such that prime(k)-2 and prime(k)^2-2 are both prime numbers.

The programs for A340770, there is no canonical definition to state claims against.
-/

/-! ## A340770.P14188755592073691995

`∩[A107770(n+1), A137291(n+1)]`
-/

namespace A340770.P14188755592073691995
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107770 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137291 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A340770.P14188755592073691995

/-! ## A340770.P16996063934779043794

`∩[A107770(n+1), A173472(n+1)]`
-/

namespace A340770.P16996063934779043794
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107770 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173472 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A340770.P16996063934779043794

/-! ## A340770.P12424953650003030067

`filter[A137291(1+n), A062301(#)]`
-/

namespace A340770.P12424953650003030067
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137291 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A062301 (f1 j).toNat = 1) n)

end

end A340770.P12424953650003030067

/-! ## A340770.P4328741808857286410

`filter[A173472(n+1), A062301(#)]`
-/

namespace A340770.P4328741808857286410
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173472 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A062301 (f1 j).toNat = 1) n)

end

end A340770.P4328741808857286410

/-! ## A340770.P457333205596789264

`A000720(A128550(1+n))+1`
-/

namespace A340770.P457333205596789264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A128550 (1 + n)).toNat + 1

end

end A340770.P457333205596789264

/-! ## A340770.P5722339524968586843

`A061395(A128550(n+1)+2)`
-/

namespace A340770.P5722339524968586843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (A128550 (n + 1) + 2).toNat

end

end A340770.P5722339524968586843

/-! ## A340770.P3177741256546753810

`A000720(ceil(sqrt(A065017(n+1))))`
-/

namespace A340770.P3177741256546753810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 ⌈Real.sqrt (A065017 (n + 1) : ℝ)⌉.toNat

end

end A340770.P3177741256546753810

/-! ## A340770.P1987422507645031658

`A304106(A128550(n+1))`
-/

namespace A340770.P1987422507645031658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304106 (A128550 (n + 1)).toNat

end

end A340770.P1987422507645031658

/-!
# A340771: Numbers which are the sum of some number of consecutive prime squares.

The programs for A340771, there is no canonical definition to state claims against.
-/

/-! ## A340771.P11607604459709876972

`A048261(eq[A054977(n), A124775(n)])`
-/

namespace A340771.P11607604459709876972
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054977 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124775 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048261 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A340771.P11607604459709876972

/-! ## A340771.P17105470857365414201

`∑{p}[A066117(n+1)², #²]`
-/

namespace A340771.P17105470857365414201
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066117 (n + 1) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, p ^ 2

end

end A340771.P17105470857365414201

/-! ## A340771.P16019017301436544926

`A005063(A066117(n+1))`
-/

namespace A340771.P16019017301436544926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005063 (A066117 (n + 1)).toNat

end

end A340771.P16019017301436544926

/-!
# A340772: Number of strictly increasing sequences of n integers 0 < u_1 < ... < u_n such that 1/u_1 + 1/(u_1 + u_2) + ... + 1/(u_1 + ... + u_n) = n/(n+1).

The programs for A340772, there is no canonical definition to state claims against.
-/

/-! ## A340772.P5457593711058370742

`A309149(a(n-1))+2` with `a(0)=1, a(1)=1`
-/

namespace A340772.P5457593711058370742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A309149 (a (n - 1)).toNat + 2

end

end A340772.P5457593711058370742

/-! ## A340772.P8822537504937972001

`A031492(A261005(n))`
-/

namespace A340772.P8822537504937972001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031492 (A261005 n).toNat

end

end A340772.P8822537504937972001

/-!
# A340774: Dirichlet g.f.: Sum_{n>0} a(n)/n^s = zeta(s-1) * zeta(2*s-1).

The programs for A340774, the canonical program `A340774.P8127324298675915138` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A340774 has offset 1).

The definition of A340774 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A340774.P5193813682036287660

`∑{d}[A000188(n+1), (n+1)/#]`
-/

namespace A340774.P5193813682036287660
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000188 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, (n + 1 : ℚ) / (d : ℚ)

end

end A340774.P5193813682036287660

namespace A340774

/-- `∑{d}[A000188(n+1), (n+1)/#]` -/
def P5193813682036287660.Spec : Prop :=
  ∀ n, P5193813682036287660.a n = (A340774 (n + 1) : ℚ)

end A340774

/-! ## A340774.P6760147737492649942

`∑{d}[sqrt(A008833(n+1)), (n+1)/#]`
-/

namespace A340774.P6760147737492649942
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A008833 (n + 1) : ℝ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (SequenceMachineLib.roundAway (f1 n)).natAbs, (n + 1 : ℚ) / (d : ℚ)

end

end A340774.P6760147737492649942

namespace A340774

/-- `∑{d}[sqrt(A008833(n+1)), (n+1)/#]` -/
def P6760147737492649942.Spec : Prop :=
  ∀ n, P6760147737492649942.a n = (A340774 (n + 1) : ℚ)

end A340774

/-! ## A340774.P12431565545221825975

`∑{d}[A057918(n+1)+1, (n+1)/#]`
-/

namespace A340774.P12431565545221825975
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057918 (n + 1) + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, (n + 1 : ℚ) / (d : ℚ)

end

end A340774.P12431565545221825975

namespace A340774

/-- `∑{d}[A057918(n+1)+1, (n+1)/#]` -/
def P12431565545221825975.Spec : Prop :=
  ∀ n, P12431565545221825975.a n = (A340774 (n + 1) : ℚ)

end A340774

/-! ## A340774.P83361161590307212

`(n+1)*∑{d}[n+1, A037213(#)/#]`
-/

namespace A340774.P83361161590307212
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) * (∑ d ∈ Nat.divisors (f1 n), (A037213 d : ℚ) / (d : ℚ))

end

end A340774.P83361161590307212

namespace A340774

/-- `(n+1)*∑{d}[n+1, A037213(#)/#]` -/
def P83361161590307212.Spec : Prop :=
  ∀ n, P83361161590307212.a n = (A340774 (n + 1) : ℚ)

end A340774

/-! ## A340774.P11581398456969905142

`A019554(n+1)*A069290(n+1)`
-/

namespace A340774.P11581398456969905142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019554 (n + 1) * A069290 (n + 1)

end

end A340774.P11581398456969905142

namespace A340774

/-- `A019554(n+1)*A069290(n+1)` -/
def P11581398456969905142.Spec : Prop :=
  ∀ n, P11581398456969905142.a n = A340774 (n + 1)

end A340774

/-! ## A340774.P17785712433389351842

`∑{d}[sqrt(A008833(n+1)), #]*A019554(n+1)`
-/

namespace A340774.P17785712433389351842
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A008833 (n + 1) : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (SequenceMachineLib.roundAway (f1 n)).natAbs, d : ℕ) : ℤ) * A019554 (n + 1)

end

end A340774.P17785712433389351842

namespace A340774

/-- `∑{d}[sqrt(A008833(n+1)), #]*A019554(n+1)` -/
def P17785712433389351842.Spec : Prop :=
  ∀ n, P17785712433389351842.a n = A340774 (n + 1)

end A340774

/-! ## A340774.P1513722533396067152

`∑{d}[n+1, A000010(#)*A069290((n+1)/#)]`
-/

namespace A340774.P1513722533396067152
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000010 d * A069290 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A340774.P1513722533396067152

namespace A340774

/-- `∑{d}[n+1, A000010(#)*A069290((n+1)/#)]` -/
def P1513722533396067152.Spec : Prop :=
  ∀ n, P1513722533396067152.a n = A340774 (n + 1)

end A340774

/-! ## A340774.P8127324298675915138

`∑{d}[n+1, A057670(#)*A061019((n+1)/#)]`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A340774

/-- `∑{d}[n+1, A057670(#)*A061019((n+1)/#)]` -/
def P8127324298675915138.Spec : Prop :=
  ∀ n, P8127324298675915138.a n = A340774 (n + 1)

theorem P8127324298675915138.correct : P8127324298675915138.Spec := by
  intro n
  simp only [A340774, Nat.add_sub_cancel]

end A340774

/-! ## A340774.P8663809603411383723

`∑{d}[n+1, A055155(#)*A074722((n+1)/#)]`
-/

namespace A340774.P8663809603411383723
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A055155 d * A074722 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A340774.P8663809603411383723

namespace A340774

/-- `∑{d}[n+1, A055155(#)*A074722((n+1)/#)]` -/
def P8663809603411383723.Spec : Prop :=
  ∀ n, P8663809603411383723.a n = A340774 (n + 1)

end A340774

/-! ## A340774.P5581584281053117983

`∑{d}[n+1, A007431(#)*A124316((n+1)/#)]`
-/

namespace A340774.P5581584281053117983
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A007431 d * A124316 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A340774.P5581584281053117983

namespace A340774

/-- `∑{d}[n+1, A007431(#)*A124316((n+1)/#)]` -/
def P5581584281053117983.Spec : Prop :=
  ∀ n, P5581584281053117983.a n = A340774 (n + 1)

end A340774

/-! ## A340774.P3105142867246096028

`∑{d}[n+1, A060640(#)*A178450((n+1)/#)]`
-/

namespace A340774.P3105142867246096028
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A060640 d * A178450 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A340774.P3105142867246096028

namespace A340774

/-- `∑{d}[n+1, A060640(#)*A178450((n+1)/#)]` -/
def P3105142867246096028.Spec : Prop :=
  ∀ n, P3105142867246096028.a n = A340774 (n + 1)

end A340774

/-! ## A340774.P8091317972563170978

`∑{d}[n+1, A035316(#)*A346612((n+1)/#)]`
-/

namespace A340774.P8091317972563170978
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A035316 d * A346612 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A340774.P8091317972563170978

namespace A340774

/-- `∑{d}[n+1, A035316(#)*A346612((n+1)/#)]` -/
def P8091317972563170978.Spec : Prop :=
  ∀ n, P8091317972563170978.a n = A340774 (n + 1)

end A340774

/-! ## A340774.P5753646783199681126

`∑{d}[n+1, A346613(#)*A358272((n+1)/#)]`
-/

namespace A340774.P5753646783199681126
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A346613 d * A358272 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A340774.P5753646783199681126

namespace A340774

/-- `∑{d}[n+1, A346613(#)*A358272((n+1)/#)]` -/
def P5753646783199681126.Spec : Prop :=
  ∀ n, P5753646783199681126.a n = A340774 (n + 1)

end A340774

/-! ## A340774.P4399654348845066688

`A000203(A000188(n+1))*A019554(n+1)`
-/

namespace A340774.P4399654348845066688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A000188 (n + 1)).toNat * A019554 (n + 1)

end

end A340774.P4399654348845066688

namespace A340774

/-- `A000203(A000188(n+1))*A019554(n+1)` -/
def P4399654348845066688.Spec : Prop :=
  ∀ n, P4399654348845066688.a n = A340774 (n + 1)

end A340774

/-! ## A340774.P3541815658086981077

`∑{d}[A019554(A003557(n+1)), #*A019554(n+1)]`
-/

namespace A340774.P3541815658086981077
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019554 (A003557 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, (d : ℤ) * A019554 (n + 1)

end

end A340774.P3541815658086981077

namespace A340774

/-- `∑{d}[A019554(A003557(n+1)), #*A019554(n+1)]` -/
def P3541815658086981077.Spec : Prop :=
  ∀ n, P3541815658086981077.a n = A340774 (n + 1)

end A340774

/-! ## A340774.P12443766406937891919

`A007947(n+1)/A152958(A007947(n+1))*A152958(n+1)`
-/

namespace A340774.P12443766406937891919
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007947 (n + 1) : ℚ) / (A152958 (A007947 (n + 1)).toNat : ℚ) * (A152958 (n + 1) : ℚ)

end

end A340774.P12443766406937891919

namespace A340774

/-- `A007947(n+1)/A152958(A007947(n+1))*A152958(n+1)` -/
def P12443766406937891919.Spec : Prop :=
  ∀ n, P12443766406937891919.a n = (A340774 (n + 1) : ℚ)

end A340774

/-! ## A340774.P18236785517808226327

`A000203(A000188(n+1))*A053166((n+1)*A003557(n+1))`
-/

namespace A340774.P18236785517808226327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A000188 (n + 1)).toNat * A053166 ((n + 1 : ℤ) * A003557 (n + 1)).toNat

end

end A340774.P18236785517808226327

namespace A340774

/-- `A000203(A000188(n+1))*A053166((n+1)*A003557(n+1))` -/
def P18236785517808226327.Spec : Prop :=
  ∀ n, P18236785517808226327.a n = A340774 (n + 1)

end A340774

/-! ## A340774.P876922371203799636

`A000203(A000188(n+1))*A053166((n+1)*A057521(n+1))`
-/

namespace A340774.P876922371203799636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A000188 (n + 1)).toNat * A053166 ((n + 1 : ℤ) * A057521 (n + 1)).toNat

end

end A340774.P876922371203799636

namespace A340774

/-- `A000203(A000188(n+1))*A053166((n+1)*A057521(n+1))` -/
def P876922371203799636.Spec : Prop :=
  ∀ n, P876922371203799636.a n = A340774 (n + 1)

end A340774

/-!
# A340775: G.f.: Sum_{n>=0} x^n/(1 - x^2*(1+x)^n).

The programs for A340775, there is no canonical definition to state claims against.
-/

/-! ## A340775.P5225265623065702617

`A003056(A128728(n)+A003724(n))`
-/

namespace A340775.P5225265623065702617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (A128728 n + A003724 n).toNat

end

end A340775.P5225265623065702617

/-! ## A340775.P3766906059072921455

`A364347(A000055(n))+floor(n/2)`
-/

namespace A340775.P3766906059072921455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364347 (A000055 n).toNat + ⌊(n : ℚ) / 2⌋

end

end A340775.P3766906059072921455

/-! ## A340775.P1376758512377169217

`A008619(A113863(n)-n%floor(sqrt(n+1)))`
-/

namespace A340775.P1376758512377169217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A113863 n - ((n % Nat.sqrt (n + 1) : ℕ) : ℤ)).toNat

end

end A340775.P1376758512377169217

/-! ## A340775.P2209720849633275827

`A204553(A204449(n))`
-/

namespace A340775.P2209720849633275827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204553 (A204449 n).toNat

end

end A340775.P2209720849633275827

/-! ## A340775.P17555871437719587294

`A380378(A225114(n))`
-/

namespace A340775.P17555871437719587294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380378 (A225114 n).toNat

end

end A340775.P17555871437719587294

/-!
# A340776: G.f.: Sum_{n>=0} x^n/(1 - x*(1+x)^(n+1)).

The programs for A340776, there is no canonical definition to state claims against.
-/

/-! ## A340776.P13103043530731147685

`∑[abs(Δ[A099236(n)])]`
-/

namespace A340776.P13103043530731147685
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099236 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A340776.P13103043530731147685

/-! ## A340776.P16541671312346307072

`A099236(n+1)-1`
-/

namespace A340776.P16541671312346307072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099236 (n + 1) - 1

end

end A340776.P16541671312346307072

/-! ## A340776.P11306718513949698951

`record[Δ[A099236(∑[n]%(n+1))]]`
-/

namespace A340776.P11306718513949698951
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099236 ((∑ j ∈ Finset.range (n + 1), f3 j) % (n + 1))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A340776.P11306718513949698951

/-! ## A340776.P14708885222440537817

`A023443(A099236(n+1))`
-/

namespace A340776.P14708885222440537817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A099236 (n + 1)).toNat

end

end A340776.P14708885222440537817

/-!
# A340780: Losing positions n (P-positions) in the following game: two players take turns dividing the current value of n by either a prime power > 1 or by A007947(n) to obtain the new value of n. The winner is the player whose division results in 1.

The programs for A340780, there is no canonical definition to state claims against.
-/

/-! ## A340780.P2319772325018678214

`record[(n+1)^val(A050336(n+1)+1, 10)]`
-/

namespace A340780.P2319772325018678214
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ SequenceMachineLib.valuation (A050336 (n + 1) + 1).toNat 10

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A340780.P2319772325018678214

/-! ## A340780.P15201408667385596943

`∩[A353355(n+1), A385576(n+1)]`
-/

namespace A340780.P15201408667385596943
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353355 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385576 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A340780.P15201408667385596943

/-! ## A340780.P7471064932588256927

`filter[A381540(n+1), A373975(#)]`
-/

namespace A340780.P7471064932588256927
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381540 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373975 (f1 j).toNat = 1) n)

end

end A340780.P7471064932588256927

/-! ## A340780.P12115674680999041020

`∩[A145784(n+1), A381540(n+1)]`
-/

namespace A340780.P12115674680999041020
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145784 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381540 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A340780.P12115674680999041020

/-! ## A340780.P10344942045519360737

`∩[A162947(n+1), A381540(n+1)]`
-/

namespace A340780.P10344942045519360737
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162947 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381540 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A340780.P10344942045519360737

/-!
# A340781: a(n) = (n - 1)*prime(n + 1) mod prime(n).

The programs for A340781, the canonical program `A340781.P2221060451037075781` is in `Seq.B002.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A340781 has offset 1).

The definition of A340781 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A340781.P2221060451037075781

`A306192(n+1)%A000040(n+1)`

The canonical program, it is in `Seq.B002.C007`.
-/

namespace A340781

/-- `A306192(n+1)%A000040(n+1)` -/
def P2221060451037075781.Spec : Prop :=
  ∀ n, P2221060451037075781.a n = A340781 (n + 1)

theorem P2221060451037075781.correct : P2221060451037075781.Spec := by
  intro n
  simp only [A340781, Nat.add_sub_cancel]

end A340781

/-! ## A340781.P9420046103509076942

`(n*A000040(n+2))%A000040(n+1)`
-/

namespace A340781.P9420046103509076942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((n : ℤ) * A000040 (n + 2)) (A000040 (n + 1))

end

end A340781.P9420046103509076942

namespace A340781

/-- `(n*A000040(n+2))%A000040(n+1)` -/
def P9420046103509076942.Spec : Prop :=
  ∀ n, P9420046103509076942.a n = A340781 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9420046103509076942.correct : P9420046103509076942.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A340781] [A340781.P9420046103509076942.a, A340781.P2221060451037075781.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A306192, A306192.P5294822725065282697.a]

end A340781

/-! ## A340781.P9612960792120673130

`A306192(1+n)%Δ[A007504(n)]`
-/

namespace A340781.P9612960792120673130
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A306192 (1 + n)) (f1 (n + 1) - f1 n)

end

end A340781.P9612960792120673130

namespace A340781

/-- `A306192(1+n)%Δ[A007504(n)]` -/
def P9612960792120673130.Spec : Prop :=
  ∀ n, P9612960792120673130.a n = A340781 (n + 1)

end A340781

/-! ## A340781.P4534765710637737136

`(A001043(n+1)*n)%Δ[A007504(n)]`
-/

namespace A340781.P4534765710637737136
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001043 (n + 1) * (n : ℤ)) (f1 (n + 1) - f1 n)

end

end A340781.P4534765710637737136

namespace A340781

/-- `(A001043(n+1)*n)%Δ[A007504(n)]` -/
def P4534765710637737136.Spec : Prop :=
  ∀ n, P4534765710637737136.a n = A340781 (n + 1)

end A340781

/-! ## A340781.P6068129975113121337

`(A001223(n+1)*n)%Δ[A007504(n)]`
-/

namespace A340781.P6068129975113121337
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001223 (n + 1) * (n : ℤ)) (f1 (n + 1) - f1 n)

end

end A340781.P6068129975113121337

namespace A340781

/-- `(A001223(n+1)*n)%Δ[A007504(n)]` -/
def P6068129975113121337.Spec : Prop :=
  ∀ n, P6068129975113121337.a n = A340781 (n + 1)

end A340781

/-! ## A340781.P9200292882626948667

`(n*A045344(n+1))%A000040(n+1)`
-/

namespace A340781.P9200292882626948667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((n : ℤ) * A045344 (n + 1)) (A000040 (n + 1))

end

end A340781.P9200292882626948667

namespace A340781

/-- `(n*A045344(n+1))%A000040(n+1)` -/
def P9200292882626948667.Spec : Prop :=
  ∀ n, P9200292882626948667.a n = A340781 (n + 1)

end A340781

/-! ## A340781.P11659239808613394414

`(A065091(n+1)*n)%A000040(n+1)`
-/

namespace A340781.P11659239808613394414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A065091 (n + 1) * (n : ℤ)) (A000040 (n + 1))

end

end A340781.P11659239808613394414

namespace A340781

/-- `(A065091(n+1)*n)%A000040(n+1)` -/
def P11659239808613394414.Spec : Prop :=
  ∀ n, P11659239808613394414.a n = A340781 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11659239808613394414.correct : P11659239808613394414.Spec := by
  sequence_tactic Tactics.unfold_references [A340781] [A340781.P11659239808613394414.a, A340781.P2221060451037075781.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A065091, A065091.P6971844946592549357.a, A306192, A306192.P5294822725065282697.a] {features := []}

end A340781

/-! ## A340781.P13994090255984620191

`(n*A045533(n+1))%A273960(n+1)`
-/

namespace A340781.P13994090255984620191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((n : ℤ) * A045533 (n + 1)) (A273960 (n + 1))

end

end A340781.P13994090255984620191

namespace A340781

/-- `(n*A045533(n+1))%A273960(n+1)` -/
def P13994090255984620191.Spec : Prop :=
  ∀ n, P13994090255984620191.a n = A340781 (n + 1)

end A340781

/-! ## A340781.P8001315687645536935

`(n*A001223(n+1))%A008578(n+2)`
-/

namespace A340781.P8001315687645536935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((n : ℤ) * A001223 (n + 1)) (A008578 (n + 2))

end

end A340781.P8001315687645536935

namespace A340781

/-- `(n*A001223(n+1))%A008578(n+2)` -/
def P8001315687645536935.Spec : Prop :=
  ∀ n, P8001315687645536935.a n = A340781 (n + 1)

end A340781

/-! ## A340781.P5784611058780203825

`(n*A008578(n+3))%A008578(n+2)`
-/

namespace A340781.P5784611058780203825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((n : ℤ) * A008578 (n + 3)) (A008578 (n + 2))

end

end A340781.P5784611058780203825

namespace A340781

/-- `(n*A008578(n+3))%A008578(n+2)` -/
def P5784611058780203825.Spec : Prop :=
  ∀ n, P5784611058780203825.a n = A340781 (n + 1)

end A340781

/-! ## A340781.P15838926057418934065

`(n*A001043(n+1))%record[A020639(n+2)]`
-/

namespace A340781.P15838926057418934065
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((n : ℤ) * A001043 (n + 1)) (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A340781.P15838926057418934065

namespace A340781

/-- `(n*A001043(n+1))%record[A020639(n+2)]` -/
def P15838926057418934065.Spec : Prop :=
  ∀ n, P15838926057418934065.a n = A340781 (n + 1)

end A340781

/-! ## A340781.P16640179203969625257

`(n*A129767(2*n+3))%A129767(2*n+1)`
-/

namespace A340781.P16640179203969625257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((n : ℤ) * A129767 (2 * n + 3)) (A129767 (2 * n + 1))

end

end A340781.P16640179203969625257

namespace A340781

/-- `(n*A129767(2*n+3))%A129767(2*n+1)` -/
def P16640179203969625257.Spec : Prop :=
  ∀ n, P16640179203969625257.a n = A340781 (n + 1)

end A340781

/-! ## A340781.P14582334530072064373

`(n*A209259(2*n+3))%A209259(2*n+1)`
-/

namespace A340781.P14582334530072064373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((n : ℤ) * A209259 (2 * n + 3)) (A209259 (2 * n + 1))

end

end A340781.P14582334530072064373

namespace A340781

/-- `(n*A209259(2*n+3))%A209259(2*n+1)` -/
def P14582334530072064373.Spec : Prop :=
  ∀ n, P14582334530072064373.a n = A340781 (n + 1)

end A340781

/-! ## A340781.P1668277227373269540

`lcm(n, A207790(2*(n+2)))%A207790(2*(n+1))`
-/

namespace A340781.P1668277227373269540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Int.lcm (n : ℤ) (A207790 (2 * (n + 2))) : ℤ) (A207790 (2 * (n + 1)))

end

end A340781.P1668277227373269540

namespace A340781

/-- `lcm(n, A207790(2*(n+2)))%A207790(2*(n+1))` -/
def P1668277227373269540.Spec : Prop :=
  ∀ n, P1668277227373269540.a n = A340781 (n + 1)

end A340781

/-!
# A340783: a(n) = n if n <= 3; for n>3, a(n) = the closest number to a(n-1) that has not occurred earlier and has at least one common factor with a(n-2), but none with a(n-1). In case of a tie, choose the smaller.

The programs for A340783, there is no canonical definition to state claims against.
-/

/-! ## A340783.P4217164536213525194

`A387731(A077168(n))`
-/

namespace A340783.P4217164536213525194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387731 (A077168 n).toNat

end

end A340783.P4217164536213525194

/-! ## A340783.P9307352023174851498

`A387731(n+1)%A133590(n+1)`
-/

namespace A340783.P9307352023174851498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A387731 (n + 1)) (A133590 (n + 1))

end

end A340783.P9307352023174851498

/-! ## A340783.P5632903009806473149

`A387731(n+1)+A000007(A000079(n))`
-/

namespace A340783.P5632903009806473149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387731 (n + 1) + A000007 (A000079 n).toNat

end

end A340783.P5632903009806473149

/-! ## A340783.P750560464262611376

`A387731(n+1)+A000007(A014210(n))`
-/

namespace A340783.P750560464262611376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387731 (n + 1) + A000007 (A014210 n).toNat

end

end A340783.P750560464262611376

/-! ## A340783.P3329298346249169778

`A387731(n+1)+A075206(A228147(n))`
-/

namespace A340783.P3329298346249169778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387731 (n + 1) + A075206 (A228147 n).toNat

end

end A340783.P3329298346249169778

/-!
# A340784: Heinz numbers of even-length integer partitions of even numbers.

The programs for A340784, the canonical program `A340784.P18190419391720154980` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A340784 has offset 1).

The definition of A340784 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5003 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A340784.P9589984262315827609

`lt[0, A353331(1+n)]+1`
-/

namespace A340784.P9589984262315827609
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353331 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A340784.P9589984262315827609

namespace A340784

/-- `lt[0, A353331(1+n)]+1` -/
def P9589984262315827609.Spec : Prop :=
  ∀ n, (P9589984262315827609.a n : ℤ) = A340784 (n + 1)

end A340784

/-! ## A340784.P11277331361703189112

`eq[1, A353331(n+1)]+1`
-/

namespace A340784.P11277331361703189112
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353331 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A340784.P11277331361703189112

namespace A340784

/-- `eq[1, A353331(n+1)]+1` -/
def P11277331361703189112.Spec : Prop :=
  ∀ n, (P11277331361703189112.a n : ℤ) = A340784 (n + 1)

end A340784

/-! ## A340784.P6155710674749080907

`lt[1, A008458(A353333(n+1))]+1`
-/

namespace A340784.P6155710674749080907
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008458 (A353333 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A340784.P6155710674749080907

namespace A340784

/-- `lt[1, A008458(A353333(n+1))]+1` -/
def P6155710674749080907.Spec : Prop :=
  ∀ n, (P6155710674749080907.a n : ℤ) = A340784 (n + 1)

end A340784

/-! ## A340784.P323430964305215161

`record[A000027(n+1)*A353331(n+1)]`
-/

namespace A340784.P323430964305215161
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (n + 1) * A353331 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A340784.P323430964305215161

namespace A340784

/-- `record[A000027(n+1)*A353331(n+1)]` -/
def P323430964305215161.Spec : Prop :=
  ∀ n, P323430964305215161.a n = A340784 (n + 1)

end A340784

/-! ## A340784.P2380617154684624732

`filter[A322014(n+1), A065043(#)]`
-/

namespace A340784.P2380617154684624732
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322014 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A065043 (f1 j).toNat = 1) n)

end

end A340784.P2380617154684624732

namespace A340784

/-- `filter[A322014(n+1), A065043(#)]` -/
def P2380617154684624732.Spec : Prop :=
  ∀ n, P2380617154684624732.a n = A340784 (n + 1)

end A340784

/-! ## A340784.P10500607915291048738

`filter[A322014(n+1), A353331(#)]`
-/

namespace A340784.P10500607915291048738
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322014 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353331 (f1 j).toNat = 1) n)

end

end A340784.P10500607915291048738

namespace A340784

/-- `filter[A322014(n+1), A353331(#)]` -/
def P10500607915291048738.Spec : Prop :=
  ∀ n, P10500607915291048738.a n = A340784 (n + 1)

end A340784

/-! ## A340784.P12700533592717586281

`filter[A028260(n+1), A353331(#)]`
-/

namespace A340784.P12700533592717586281
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028260 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353331 (f1 j).toNat = 1) n)

end

end A340784.P12700533592717586281

namespace A340784

/-- `filter[A028260(n+1), A353331(#)]` -/
def P12700533592717586281.Spec : Prop :=
  ∀ n, P12700533592717586281.a n = A340784 (n + 1)

end A340784

/-! ## A340784.P14790324779277526811

`∩[A028260(n+1), A322014(n+1)]`
-/

namespace A340784.P14790324779277526811
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028260 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322014 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A340784.P14790324779277526811

namespace A340784

/-- `∩[A028260(n+1), A322014(n+1)]` -/
def P14790324779277526811.Spec : Prop :=
  ∀ n, (P14790324779277526811.a n : ℤ) = A340784 (n + 1)

end A340784

/-! ## A340784.P14257011962903014572

`filter[A018252(n+1), A353331(#)]`
-/

namespace A340784.P14257011962903014572
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353331 (f1 j).toNat = 1) n)

end

end A340784.P14257011962903014572

namespace A340784

/-- `filter[A018252(n+1), A353331(#)]` -/
def P14257011962903014572.Spec : Prop :=
  ∀ n, P14257011962903014572.a n = A340784 (n + 1)

end A340784

/-! ## A340784.P5534700381876261016

`filter[A141468(n+2), A353331(#)]`
-/

namespace A340784.P5534700381876261016
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141468 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353331 (f1 j).toNat = 1) n)

end

end A340784.P5534700381876261016

namespace A340784

/-- `filter[A141468(n+2), A353331(#)]` -/
def P5534700381876261016.Spec : Prop :=
  ∀ n, P5534700381876261016.a n = A340784 (n + 1)

end A340784

/-! ## A340784.P5730619593759555980

`filter[A300061(n+1), A065043(#)]`
-/

namespace A340784.P5730619593759555980
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300061 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A065043 (f1 j).toNat = 1) n)

end

end A340784.P5730619593759555980

namespace A340784

/-- `filter[A300061(n+1), A065043(#)]` -/
def P5730619593759555980.Spec : Prop :=
  ∀ n, P5730619593759555980.a n = A340784 (n + 1)

end A340784

/-! ## A340784.P12460658910273969685

`filter[A300061(n+1), A353331(#)]`
-/

namespace A340784.P12460658910273969685
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300061 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353331 (f1 j).toNat = 1) n)

end

end A340784.P12460658910273969685

namespace A340784

/-- `filter[A300061(n+1), A353331(#)]` -/
def P12460658910273969685.Spec : Prop :=
  ∀ n, P12460658910273969685.a n = A340784 (n + 1)

end A340784

/-! ## A340784.P18190419391720154980

`∩[A028260(n+1), A300061(n+1)]`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A340784

/-- `∩[A028260(n+1), A300061(n+1)]` -/
def P18190419391720154980.Spec : Prop :=
  ∀ n, (P18190419391720154980.a n : ℤ) = A340784 (n + 1)

theorem P18190419391720154980.correct : P18190419391720154980.Spec := by
  intro n
  simp only [A340784, Nat.add_sub_cancel]

end A340784

/-! ## A340784.P4687752644976637140

`∩[A300061(n+1), A322014(n+1)]`
-/

namespace A340784.P4687752644976637140
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300061 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322014 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A340784.P4687752644976637140

namespace A340784

/-- `∩[A300061(n+1), A322014(n+1)]` -/
def P4687752644976637140.Spec : Prop :=
  ∀ n, (P4687752644976637140.a n : ℤ) = A340784 (n + 1)

end A340784

/-! ## A340784.P5664329039132398691

`filter[A347450(n+1), A353331(#)]`
-/

namespace A340784.P5664329039132398691
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347450 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353331 (f1 j).toNat = 1) n)

end

end A340784.P5664329039132398691

namespace A340784

/-- `filter[A347450(n+1), A353331(#)]` -/
def P5664329039132398691.Spec : Prop :=
  ∀ n, P5664329039132398691.a n = A340784 (n + 1)

end A340784

/-! ## A340784.P7172939226339222053

`∩[A300061(n+1), A347450(n+1)]`
-/

namespace A340784.P7172939226339222053
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300061 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347450 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A340784.P7172939226339222053

namespace A340784

/-- `∩[A300061(n+1), A347450(n+1)]` -/
def P7172939226339222053.Spec : Prop :=
  ∀ n, (P7172939226339222053.a n : ℤ) = A340784 (n + 1)

end A340784

/-! ## A340784.P3543804759639952577

`filter[A174891(n+1), A353331(#)]`
-/

namespace A340784.P3543804759639952577
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174891 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353331 (f1 j).toNat = 1) n)

end

end A340784.P3543804759639952577

namespace A340784

/-- `filter[A174891(n+1), A353331(#)]` -/
def P3543804759639952577.Spec : Prop :=
  ∀ n, P3543804759639952577.a n = A340784 (n + 1)

end A340784

/-! ## A340784.P16346164525497590618

`filter[A239289(n+1), A353331(#)]`
-/

namespace A340784.P16346164525497590618
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239289 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353331 (f1 j).toNat = 1) n)

end

end A340784.P16346164525497590618

namespace A340784

/-- `filter[A239289(n+1), A353331(#)]` -/
def P16346164525497590618.Spec : Prop :=
  ∀ n, P16346164525497590618.a n = A340784 (n + 1)

end A340784

/-! ## A340784.P15968666882403867141

`filter[A233182(n+1), A353331(#)]`
-/

namespace A340784.P15968666882403867141
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233182 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353331 (f1 j).toNat = 1) n)

end

end A340784.P15968666882403867141

namespace A340784

/-- `filter[A233182(n+1), A353331(#)]` -/
def P15968666882403867141.Spec : Prop :=
  ∀ n, P15968666882403867141.a n = A340784 (n + 1)

end A340784

/-! ## A340784.P11619178187547778254

`filter[A065090(n+1), A353331(#)]`
-/

namespace A340784.P11619178187547778254
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065090 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353331 (f1 j).toNat = 1) n)

end

end A340784.P11619178187547778254

namespace A340784

/-- `filter[A065090(n+1), A353331(#)]` -/
def P11619178187547778254.Spec : Prop :=
  ∀ n, P11619178187547778254.a n = A340784 (n + 1)

end A340784

/-!
# A340785: Number of factorizations of 2n into even factors > 1.

The programs for A340785, there is no canonical definition to state claims against.
-/

/-! ## A340785.P14026109951095938922

`A349906(2*(n+1))`
-/

namespace A340785.P14026109951095938922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349906 (2 * (n + 1))

end

end A340785.P14026109951095938922

/-! ## A340785.P2290374909561543912

`A108501(A008619(n))^(n%2)`
-/

namespace A340785.P2290374909561543912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108501 (A008619 n).toNat ^ (n % 2)

end

end A340785.P2290374909561543912

/-! ## A340785.P8265003577317886741

`A108501(A004526(n)+1)^and(1, n)`
-/

namespace A340785.P8265003577317886741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108501 (A004526 n + 1).toNat ^ Nat.land 1 n

end

end A340785.P8265003577317886741

/-! ## A340785.P10080646781005516468

`A320439(A290641(2*(n+1)))`
-/

namespace A340785.P10080646781005516468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320439 (A290641 (2 * (n + 1))).toNat

end

end A340785.P10080646781005516468

/-! ## A340785.P10065266309742431944

`A055881(A384003(n))`
-/

namespace A340785.P10065266309742431944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055881 (A384003 n).toNat

end

end A340785.P10065266309742431944

/-!
# A340786: Number of factorizations of 4n into an even number of even factors > 1.

The programs for A340786, there is no canonical definition to state claims against.
-/

/-! ## A340786.P7310648537772834016

`or(A039999(A255483(n)), A069157(n+1))`
-/

namespace A340786.P7310648537772834016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A039999 (A255483 n).toNat) (A069157 (n + 1))

end

end A340786.P7310648537772834016

/-! ## A340786.P13122057050323085843

`A001511(∑[C(n+3, 2)]*A034836(n+1))`
-/

namespace A340786.P13122057050323085843
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 3) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001511 (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) * A034836 (n + 1)).toNat

end

end A340786.P13122057050323085843

/-! ## A340786.P9055464167195295665

`A320266(n+1)+A295883(A000079(n))`
-/

namespace A340786.P9055464167195295665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320266 (n + 1) + A295883 (A000079 n).toNat

end

end A340786.P9055464167195295665

/-! ## A340786.P2514721654727576477

`A086342(A178034(n+1))`
-/

namespace A340786.P2514721654727576477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086342 (A178034 (n + 1)).toNat

end

end A340786.P2514721654727576477

/-! ## A340786.P5005061902081670595

`A160006(A317834(n+1))`
-/

namespace A340786.P5005061902081670595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160006 (A317834 (n + 1)).toNat

end

end A340786.P5005061902081670595

/-!
# A340787: Heinz numbers of integer partitions of positive rank.

The programs for A340787, the canonical program `A340787.P4886103206497556127` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A340787 has offset 1).

The definition of A340787 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A340787.P4886103206497556127

`eq[0, A331281(1+n)]+1`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A340787

/-- `eq[0, A331281(1+n)]+1` -/
def P4886103206497556127.Spec : Prop :=
  ∀ n, (P4886103206497556127.a n : ℤ) = A340787 (n + 1)

theorem P4886103206497556127.correct : P4886103206497556127.Spec := by
  intro n
  simp only [A340787, Nat.add_sub_cancel]

end A340787

/-! ## A340787.P6904633977467819942

`lt[A331281(n+1), 1]+1`
-/

namespace A340787.P6904633977467819942
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331281 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A340787.P6904633977467819942

namespace A340787

/-- `lt[A331281(n+1), 1]+1` -/
def P6904633977467819942.Spec : Prop :=
  ∀ n, (P6904633977467819942.a n : ℤ) = A340787 (n + 1)

end A340787

/-! ## A340787.P16241882704807670219

`eq[0, A331281(gcd(n, C(2, n)))]`
-/

namespace A340787.P16241882704807670219
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331281 (Nat.gcd n (Nat.choose 2 n))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A340787.P16241882704807670219

namespace A340787

/-- `eq[0, A331281(gcd(n, C(2, n)))]` -/
def P16241882704807670219.Spec : Prop :=
  ∀ n, (P16241882704807670219.a n : ℤ) = A340787 (n + 1)

end A340787

/-! ## A340787.P2881017675949340290

`comp[A324521(n+1)-2]+2`
-/

namespace A340787.P2881017675949340290
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324521 (n + 1) - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 2

end

end A340787.P2881017675949340290

namespace A340787

/-- `comp[A324521(n+1)-2]+2` -/
def P2881017675949340290.Spec : Prop :=
  ∀ n, (P2881017675949340290.a n : ℤ) = A340787 (n + 1)

end A340787

/-! ## A340787.P10338966058188855382

`comp[n*A331281(n+2)]+2`
-/

namespace A340787.P10338966058188855382
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A331281 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 2

end

end A340787.P10338966058188855382

namespace A340787

/-- `comp[n*A331281(n+2)]+2` -/
def P10338966058188855382.Spec : Prop :=
  ∀ n, (P10338966058188855382.a n : ℤ) = A340787 (n + 1)

end A340787

/-! ## A340787.P4908362121426207356

`comp[n*A331282(2*(n+1))]+1`
-/

namespace A340787.P4908362121426207356
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A331282 (2 * (n + 1))

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A340787.P4908362121426207356

namespace A340787

/-- `comp[n*A331282(2*(n+1))]+1` -/
def P4908362121426207356.Spec : Prop :=
  ∀ n, (P4908362121426207356.a n : ℤ) = A340787 (n + 1)

end A340787

/-! ## A340787.P3263517233183608398

`∪[A340604(n+1), A340605(n+1)]`
-/

namespace A340787.P3263517233183608398
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340604 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340605 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A340787.P3263517233183608398

namespace A340787

/-- `∪[A340604(n+1), A340605(n+1)]` -/
def P3263517233183608398.Spec : Prop :=
  ∀ n, (P3263517233183608398.a n : ℤ) = A340787 (n + 1)

end A340787

/-! ## A340787.P12684346356176942006

`lt[0, A257541(n+2)]+2`
-/

namespace A340787.P12684346356176942006
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257541 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 2

end

end A340787.P12684346356176942006

namespace A340787

/-- `lt[0, A257541(n+2)]+2` -/
def P12684346356176942006.Spec : Prop :=
  ∀ n, (P12684346356176942006.a n : ℤ) = A340787 (n + 1)

end A340787

/-!
# A340788: Heinz numbers of integer partitions of negative rank.

The programs for A340788, the canonical program `A340788.P11135185760471668957` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A340788 has offset 1).

The definition of A340788 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A340788.P11135185760471668957

`∪[A340929(n+1), A340930(n+1)]`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A340788

/-- `∪[A340929(n+1), A340930(n+1)]` -/
def P11135185760471668957.Spec : Prop :=
  ∀ n, (P11135185760471668957.a n : ℤ) = A340788 (n + 1)

theorem P11135185760471668957.correct : P11135185760471668957.Spec := by
  intro n
  simp only [A340788, Nat.add_sub_cancel]

end A340788

/-! ## A340788.P16548044763546879103

`record[(n+4)*A331282(n+4)]`
-/

namespace A340788.P16548044763546879103
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 4 : ℤ) * A331282 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A340788.P16548044763546879103

namespace A340788

/-- `record[(n+4)*A331282(n+4)]` -/
def P16548044763546879103.Spec : Prop :=
  ∀ n, P16548044763546879103.a n = A340788 (n + 1)

end A340788

/-! ## A340788.P16258723951397219810

`filter[A013929(n+1), A331282(#)]`
-/

namespace A340788.P16258723951397219810
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013929 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A331282 (f1 j).toNat = 1) n)

end

end A340788.P16258723951397219810

namespace A340788

/-- `filter[A013929(n+1), A331282(#)]` -/
def P16258723951397219810.Spec : Prop :=
  ∀ n, P16258723951397219810.a n = A340788 (n + 1)

end A340788

/-! ## A340788.P14668800906226988912

`filter[A344180(n), A331282(#)]`
-/

namespace A340788.P14668800906226988912
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344180 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A331282 (f1 j).toNat = 1) n)

end

end A340788.P14668800906226988912

namespace A340788

/-- `filter[A344180(n), A331282(#)]` -/
def P14668800906226988912.Spec : Prop :=
  ∀ n, P14668800906226988912.a n = A340788 (n + 1)

end A340788

/-! ## A340788.P17858293694149400681

`eq[1, A331282(n+1)]+1`
-/

namespace A340788.P17858293694149400681
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331282 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A340788.P17858293694149400681

namespace A340788

/-- `eq[1, A331282(n+1)]+1` -/
def P17858293694149400681.Spec : Prop :=
  ∀ n, (P17858293694149400681.a n : ℤ) = A340788 (n + 1)

end A340788

/-! ## A340788.P14716228837846060390

`filter[A319701(n+1), A331282(#)]`
-/

namespace A340788.P14716228837846060390
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319701 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A331282 (f1 j).toNat = 1) n)

end

end A340788.P14716228837846060390

namespace A340788

/-- `filter[A319701(n+1), A331282(#)]` -/
def P14716228837846060390.Spec : Prop :=
  ∀ n, P14716228837846060390.a n = A340788 (n + 1)

end A340788

/-! ## A340788.P11465354255900141474

`filter[A319702(n+1), A331282(#)]`
-/

namespace A340788.P11465354255900141474
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319702 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A331282 (f1 j).toNat = 1) n)

end

end A340788.P11465354255900141474

namespace A340788

/-- `filter[A319702(n+1), A331282(#)]` -/
def P11465354255900141474.Spec : Prop :=
  ∀ n, P11465354255900141474.a n = A340788 (n + 1)

end A340788

/-! ## A340788.P8452420588813187994

`filter[A326203(n+1), A331282(#)]`
-/

namespace A340788.P8452420588813187994
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326203 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A331282 (f1 j).toNat = 1) n)

end

end A340788.P8452420588813187994

namespace A340788

/-- `filter[A326203(n+1), A331282(#)]` -/
def P8452420588813187994.Spec : Prop :=
  ∀ n, P8452420588813187994.a n = A340788 (n + 1)

end A340788

/-! ## A340788.P7007711964575939304

`filter[A346488(n+1), A331282(#)]`
-/

namespace A340788.P7007711964575939304
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346488 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A331282 (f1 j).toNat = 1) n)

end

end A340788.P7007711964575939304

namespace A340788

/-- `filter[A346488(n+1), A331282(#)]` -/
def P7007711964575939304.Spec : Prop :=
  ∀ n, P7007711964575939304.a n = A340788 (n + 1)

end A340788

/-! ## A340788.P4021610797616427459

`filter[A326202(n+1), A331282(#)]`
-/

namespace A340788.P4021610797616427459
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326202 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A331282 (f1 j).toNat = 1) n)

end

end A340788.P4021610797616427459

namespace A340788

/-- `filter[A326202(n+1), A331282(#)]` -/
def P4021610797616427459.Spec : Prop :=
  ∀ n, P4021610797616427459.a n = A340788 (n + 1)

end A340788

/-! ## A340788.P353411134375114438

`filter[A305980(n+1), A331282(#)]`
-/

namespace A340788.P353411134375114438
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305980 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A331282 (f1 j).toNat = 1) n)

end

end A340788.P353411134375114438

namespace A340788

/-- `filter[A305980(n+1), A331282(#)]` -/
def P353411134375114438.Spec : Prop :=
  ∀ n, P353411134375114438.a n = A340788 (n + 1)

end A340788

/-! ## A340788.P4310716563994732887

`filter[A322810(n+1), A331282(#)]`
-/

namespace A340788.P4310716563994732887
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322810 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A331282 (f1 j).toNat = 1) n)

end

end A340788.P4310716563994732887

namespace A340788

/-- `filter[A322810(n+1), A331282(#)]` -/
def P4310716563994732887.Spec : Prop :=
  ∀ n, P4310716563994732887.a n = A340788 (n + 1)

end A340788

/-! ## A340788.P14857346318622926983

`filter[A326201(n+1), A331282(#)]`
-/

namespace A340788.P14857346318622926983
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326201 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A331282 (f1 j).toNat = 1) n)

end

end A340788.P14857346318622926983

namespace A340788

/-- `filter[A326201(n+1), A331282(#)]` -/
def P14857346318622926983.Spec : Prop :=
  ∀ n, P14857346318622926983.a n = A340788 (n + 1)

end A340788

/-! ## A340788.P15463700125717624568

`filter[A326139(n+1), A331282(#)]`
-/

namespace A340788.P15463700125717624568
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326139 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A331282 (f1 j).toNat = 1) n)

end

end A340788.P15463700125717624568

namespace A340788

/-- `filter[A326139(n+1), A331282(#)]` -/
def P15463700125717624568.Spec : Prop :=
  ∀ n, P15463700125717624568.a n = A340788 (n + 1)

end A340788

/-! ## A340788.P9336163853597501520

`filter[A002808(n+1), A331282(#)]`
-/

namespace A340788.P9336163853597501520
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A331282 (f1 j).toNat = 1) n)

end

end A340788.P9336163853597501520

namespace A340788

/-- `filter[A002808(n+1), A331282(#)]` -/
def P9336163853597501520.Spec : Prop :=
  ∀ n, P9336163853597501520.a n = A340788 (n + 1)

end A340788

/-! ## A340788.P8195732506026346933

`filter[A018252(n+1), A331282(#)]`
-/

namespace A340788.P8195732506026346933
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A331282 (f1 j).toNat = 1) n)

end

end A340788.P8195732506026346933

namespace A340788

/-- `filter[A018252(n+1), A331282(#)]` -/
def P8195732506026346933.Spec : Prop :=
  ∀ n, P8195732506026346933.a n = A340788 (n + 1)

end A340788

/-! ## A340788.P1556052921537349224

`∩[A324521(n+1), A360668(n+1)]`
-/

namespace A340788.P1556052921537349224
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324521 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360668 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A340788.P1556052921537349224

namespace A340788

/-- `∩[A324521(n+1), A360668(n+1)]` -/
def P1556052921537349224.Spec : Prop :=
  ∀ n, (P1556052921537349224.a n : ℤ) = A340788 (n + 1)

end A340788

/-! ## A340788.P1283304021653054788

`∩[A324521(n+1), A367107(n+1)]`
-/

namespace A340788.P1283304021653054788
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324521 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367107 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A340788.P1283304021653054788

namespace A340788

/-- `∩[A324521(n+1), A367107(n+1)]` -/
def P1283304021653054788.Spec : Prop :=
  ∀ n, (P1283304021653054788.a n : ℤ) = A340788 (n + 1)

end A340788

/-! ## A340788.P16038850288950233997

`filter[A275974(n+1), A331282(#)]`
-/

namespace A340788.P16038850288950233997
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275974 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A331282 (f1 j).toNat = 1) n)

end

end A340788.P16038850288950233997

namespace A340788

/-- `filter[A275974(n+1), A331282(#)]` -/
def P16038850288950233997.Spec : Prop :=
  ∀ n, P16038850288950233997.a n = A340788 (n + 1)

end A340788

/-! ## A340788.P17282973748513920343

`filter[A089088(n), A331282(#)]`
-/

namespace A340788.P17282973748513920343
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089088 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A331282 (f1 j).toNat = 1) n)

end

end A340788.P17282973748513920343

namespace A340788

/-- `filter[A089088(n), A331282(#)]` -/
def P17282973748513920343.Spec : Prop :=
  ∀ n, P17282973748513920343.a n = A340788 (n + 1)

end A340788

/-!
# A340789: a(n) = (n!)^2 * Sum_{k=1..n} (-1)^(k+1) / (k!)^2.

The programs for A340789, the canonical program `A340789.P6861036504713089929` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A340789 has offset 0).

The definition of A340789 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A340789.P6861036504713089929

`n²*a(n-1)-(-1)^n` with `a(0)=0`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A340789

/-- `n²*a(n-1)-(-1)^n` -/
def P6861036504713089929.Spec : Prop :=
  ∀ n, P6861036504713089929.a n = A340789 n

theorem P6861036504713089929.correct : P6861036504713089929.Spec := by
  intro n
  simp only [A340789]

end A340789

/-! ## A340789.P789585746608477509

`-xor(1, -(n²*a(n-1)))` with `a(0)=0, a(1)=1`
-/

namespace A340789.P789585746608477509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  -Int.xor 1 (-((n ^ 2 : ℤ) * a (n - 1)))

end

end A340789.P789585746608477509

namespace A340789

/-- `-xor(1, -(n²*a(n-1)))` -/
def P789585746608477509.Spec : Prop :=
  ∀ n, P789585746608477509.a n = A340789 n

end A340789

/-! ## A340789.P17861114282398820534

`n*n*a(n-1)-(-1)^n` with `a(0)=0`
-/

namespace A340789.P17861114282398820534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (n : ℤ) * ((n : ℤ) * a (n - 1)) - (-1) ^ n

end

end A340789.P17861114282398820534

namespace A340789

/-- `n*n*a(n-1)-(-1)^n` -/
def P17861114282398820534.Spec : Prop :=
  ∀ n, P17861114282398820534.a n = A340789 n

/-- Found by the tactic `unfold_ring`. -/
theorem P17861114282398820534.correct : P17861114282398820534.Spec := by
  sequence_tactic Tactics.unfold_ring [A340789] [A340789.P17861114282398820534.a, A340789.P6861036504713089929.a] []

end A340789

/-! ## A340789.P8385000401666246602

`a(n-1)/n^(-2)-(-1)^n` with `a(0)=0`
-/

namespace A340789.P8385000401666246602
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) / (n : ℚ) ^ (-2 : ℤ) - ((-1) ^ n : ℚ)

end

end A340789.P8385000401666246602

namespace A340789

/-- `a(n-1)/n^(-2)-(-1)^n` -/
def P8385000401666246602.Spec : Prop :=
  ∀ n, P8385000401666246602.a n = (A340789 n : ℚ)

end A340789

/-!
# A340791: Irregular triangle read by rows in which row n lists the positive divisors of n that are >= sqrt(n) in decreasing order.

The programs for A340791, there is no canonical definition to state claims against.
-/

/-! ## A340791.P6219016217731689669

`∑[char[A211275(n+1)]]/A161906(n+1)`
-/

namespace A340791.P6219016217731689669
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211275 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / (A161906 (n + 1) : ℚ)

end

end A340791.P6219016217731689669

/-! ## A340791.P6716520678105073136

`(∑[char[A094820(n+1)]]+1)/A161906(n+1)`
-/

namespace A340791.P6716520678105073136
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094820 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j + 1 : ℕ) : ℚ) / (A161906 (n + 1) : ℚ)

end

end A340791.P6716520678105073136

/-! ## A340791.P9335557257050565752

`∑[A036987(A161906(n+1)²)]/A161906(n+1)`
-/

namespace A340791.P9335557257050565752
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036987 (A161906 (n + 1) ^ 2).toNat

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / (A161906 (n + 1) : ℚ)

end

end A340791.P9335557257050565752

/-! ## A340791.P6307825601074267717

`∑[A068101(A161906(n+1)²)]/A161906(n+1)`
-/

namespace A340791.P6307825601074267717
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068101 (A161906 (n + 1) ^ 2).toNat

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / (A161906 (n + 1) : ℚ)

end

end A340791.P6307825601074267717

/-! ## A340791.P10118752518615539928

`∑[A077618(A161906(n+1)²)]/A161906(n+1)`
-/

namespace A340791.P10118752518615539928
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077618 (A161906 (n + 1) ^ 2).toNat

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / (A161906 (n + 1) : ℚ)

end

end A340791.P10118752518615539928

/-! ## A340791.P10908963200421611748

`∑[A000035(A161906(n+1)!)]/A161906(n+1)`
-/

namespace A340791.P10908963200421611748
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (Nat.factorial (A161906 (n + 1)).toNat)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / (A161906 (n + 1) : ℚ)

end

end A340791.P10908963200421611748

/-! ## A340791.P4790189228906956071

`A161908(n+1)/A161906(n+1)*A319135(n+1)`
-/

namespace A340791.P4790189228906956071
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A161908 (n + 1) : ℚ) / (A161906 (n + 1) : ℚ) * (A319135 (n + 1) : ℚ)

end

end A340791.P4790189228906956071

/-! ## A340791.P2975836413868445140

`∑[A000010(A161906(n+1)²)%2]/A161906(n+1)`
-/

namespace A340791.P2975836413868445140
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000010 (A161906 (n + 1) ^ 2).toNat) 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / (A161906 (n + 1) : ℚ)

end

end A340791.P2975836413868445140

/-! ## A340791.P16619187996632162732

`A340792(n+1)/A161906(n+1)`
-/

namespace A340791.P16619187996632162732
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A340792 (n + 1) : ℚ) / (A161906 (n + 1) : ℚ)

end

end A340791.P16619187996632162732

/-!
# A340792: List in which n appears ceiling(d(n)/2) = A038548(n) times, where d(n) is the number of divisors of n.

The programs for A340792, there is no canonical definition to state claims against.
-/

/-! ## A340792.P10420584946820530851

`∑[char[A211275(1+n)]]`
-/

namespace A340792.P10420584946820530851
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211275 (1 + n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A340792.P10420584946820530851

/-! ## A340792.P1034546908899482720

`fp[fp[A340791(n+1)]]`
-/

namespace A340792.P1034546908899482720
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340791 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A340792.P1034546908899482720

/-! ## A340792.P1336471162658276558

`fp[A094820(n+1)]+1`
-/

namespace A340792.P1336471162658276558
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094820 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A340792.P1336471162658276558

/-! ## A340792.P17253942370650841587

`fp[A211275(2*n+1)]`
-/

namespace A340792.P17253942370650841587
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211275 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A340792.P17253942370650841587

/-! ## A340792.P3848924366846876220

`∑[char[∑[A220400(4*n)]]]`
-/

namespace A340792.P3848924366846876220
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220400 (4 * n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A340792.P3848924366846876220

/-! ## A340792.P13087672426602307600

`∑[round(acot(A161906(n+1)))]`
-/

namespace A340792.P13087672426602307600
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (SequenceMachineLib.acot (A161906 (n + 1) : ℝ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A340792.P13087672426602307600

/-! ## A340792.P5217876649782783005

`∑[char[1+A091627(n)]]+1`
-/

namespace A340792.P5217876649782783005
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A091627 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A340792.P5217876649782783005

/-! ## A340792.P5492653055325644390

`∑[char[A094820(1+n)]]+1`
-/

namespace A340792.P5492653055325644390
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094820 (1 + n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A340792.P5492653055325644390

/-! ## A340792.P16244203492130898073

`fp[∑[A211272(2*n+1)]]`
-/

namespace A340792.P16244203492130898073
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211272 (2 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A340792.P16244203492130898073

/-! ## A340792.P7794012124102612372

`∑[char[∑[A038548(n+1)]]]+1`
-/

namespace A340792.P7794012124102612372
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038548 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A340792.P7794012124102612372

/-!
# A340793: Sequence whose partial sums give A000203.

The programs for A340793, the canonical program `A340793.P11261700506435021643` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A340793 has offset 1).

The definition of A340793 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A340793.P11261700506435021643

`Δ[∑{d}[n, #]]`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A340793

/-- `Δ[∑{d}[n, #]]` -/
def P11261700506435021643.Spec : Prop :=
  ∀ n, P11261700506435021643.a n = A340793 (n + 1)

theorem P11261700506435021643.correct : P11261700506435021643.Spec := by
  intro n
  simp only [A340793, Nat.add_sub_cancel]

end A340793

/-! ## A340793.P16531278692334014345

`∑{d}[1+n, #]-∑{d}[n, #]`
-/

namespace A340793.P16531278692334014345
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ) - ((∑ d ∈ Nat.divisors (f2 n), d : ℕ) : ℤ)

end

end A340793.P16531278692334014345

namespace A340793

/-- `∑{d}[1+n, #]-∑{d}[n, #]` -/
def P16531278692334014345.Spec : Prop :=
  ∀ n, P16531278692334014345.a n = A340793 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P16531278692334014345.correct : P16531278692334014345.Spec := by
  sequence_tactic Tactics.unfold_ring [A340793] [A340793.P16531278692334014345.f1, A340793.P16531278692334014345.f2, A340793.P16531278692334014345.a, A340793.P11261700506435021643.f2, A340793.P11261700506435021643.f1, A340793.P11261700506435021643.a] []

end A340793

/-! ## A340793.P9737133855582471729

`A053222(abs(1-n)+1)`
-/

namespace A340793.P9737133855582471729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053222 (|1 - (n : ℤ)| + 1).toNat

end

end A340793.P9737133855582471729

namespace A340793

/-- `A053222(abs(1-n)+1)` -/
def P9737133855582471729.Spec : Prop :=
  ∀ n, P9737133855582471729.a n = A340793 (n + 1)

end A340793

/-! ## A340793.P14154114032059865980

`Δ[A245092(record[lcm(2, n)/2])]`
-/

namespace A340793.P14154114032059865980
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lcm 2 n : ℚ) / 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245092 (SequenceMachineLib.roundAway (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A340793.P14154114032059865980

namespace A340793

/-- `Δ[A245092(record[lcm(2, n)/2])]` -/
def P14154114032059865980.Spec : Prop :=
  ∀ n, P14154114032059865980.a n = A340793 (n + 1)

end A340793

/-! ## A340793.P2463855370226660957

`A000203(1+n)-∑{d}[n, #]`
-/

namespace A340793.P2463855370226660957
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (1 + n) - ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ)

end

end A340793.P2463855370226660957

namespace A340793

/-- `A000203(1+n)-∑{d}[n, #]` -/
def P2463855370226660957.Spec : Prop :=
  ∀ n, P2463855370226660957.a n = A340793 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2463855370226660957.correct : P2463855370226660957.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A340793] [A340793.P2463855370226660957.f1, A340793.P2463855370226660957.a, A340793.P11261700506435021643.f2, A340793.P11261700506435021643.f1, A340793.P11261700506435021643.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a]

end A340793

/-! ## A340793.P8984784246278240786

`A053223(n-1)+a(n-1)` with `a(0)=1, a(1)=2`
-/

namespace A340793.P8984784246278240786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  A053223 (n - 1) + a (n - 1)

end

end A340793.P8984784246278240786

namespace A340793

/-- `A053223(n-1)+a(n-1)` -/
def P8984784246278240786.Spec : Prop :=
  ∀ n, P8984784246278240786.a n = A340793 (n + 1)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P8984784246278240786.correct : P8984784246278240786.Spec := by
  sequence_tactic Tactics.recursion_induction_references [A340793] [A340793.P8984784246278240786.a, A340793.P11261700506435021643.f2, A340793.P11261700506435021643.f1, A340793.P11261700506435021643.a] [A053223, A053223.P9540762774533158705.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a] {seeds := 2, shifts := [1], recursive := "program", features := []}

end A340793

/-! ## A340793.P9506475221325297678

`Δ[A000203(abs(1-n)+1)%(12*n+1)]`
-/

namespace A340793.P9506475221325297678
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000203 (|1 - (n : ℤ)| + 1).toNat) (12 * n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A340793.P9506475221325297678

namespace A340793

/-- `Δ[A000203(abs(1-n)+1)%(12*n+1)]` -/
def P9506475221325297678.Spec : Prop :=
  ∀ n, P9506475221325297678.a n = A340793 (n + 1)

end A340793

/-! ## A340793.P11039348915312362836

`A000007(n)+Δ[A039653(n)]`
-/

namespace A340793.P11039348915312362836
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039653 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + (f1 (n + 1) - f1 n)

end

end A340793.P11039348915312362836

namespace A340793

/-- `A000007(n)+Δ[A039653(n)]` -/
def P11039348915312362836.Spec : Prop :=
  ∀ n, P11039348915312362836.a n = A340793 (n + 1)

end A340793

/-! ## A340793.P16934072212814621300

`A173455(n+1)+n-A039653(n)`
-/

namespace A340793.P16934072212814621300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173455 (n + 1) + ((n : ℤ) - A039653 n)

end

end A340793.P16934072212814621300

namespace A340793

/-- `A173455(n+1)+n-A039653(n)` -/
def P16934072212814621300.Spec : Prop :=
  ∀ n, P16934072212814621300.a n = A340793 (n + 1)

end A340793

/-! ## A340793.P3509306691790525305

`A000203(n+1)-(A000203(n-1)+a(n-1))` with `a(0)=1, a(1)=2`
-/

namespace A340793.P3509306691790525305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  A000203 (n + 1) - (A000203 (n - 1) + a (n - 1))

end

end A340793.P3509306691790525305

namespace A340793

/-- `A000203(n+1)-(A000203(n-1)+a(n-1))` -/
def P3509306691790525305.Spec : Prop :=
  ∀ n, P3509306691790525305.a n = A340793 (n + 1)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P3509306691790525305.correct : P3509306691790525305.Spec := by
  sequence_tactic Tactics.recursion_induction_references [A340793] [A340793.P3509306691790525305.a, A340793.P11261700506435021643.f2, A340793.P11261700506435021643.f1, A340793.P11261700506435021643.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a] {seeds := 2, shifts := [1], recursive := "program", features := []}

end A340793

/-! ## A340793.P1347595411804897295

`Δ[A039653(n)+A014963(A001316(n))]`
-/

namespace A340793.P1347595411804897295
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039653 n + A014963 (A001316 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A340793.P1347595411804897295

namespace A340793

/-- `Δ[A039653(n)+A014963(A001316(n))]` -/
def P1347595411804897295.Spec : Prop :=
  ∀ n, P1347595411804897295.a n = A340793 (n + 1)

end A340793

/-! ## A340793.P11712107622236705049

`Δ[A039653(n)+A020639(A000010(n+2))]`
-/

namespace A340793.P11712107622236705049
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039653 n + A020639 (A000010 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A340793.P11712107622236705049

namespace A340793

/-- `Δ[A039653(n)+A020639(A000010(n+2))]` -/
def P11712107622236705049.Spec : Prop :=
  ∀ n, P11712107622236705049.a n = A340793 (n + 1)

end A340793

/-! ## A340793.P12355175357301747648

`Δ[A245092(2*(n+1)-A157532(n+1))]`
-/

namespace A340793.P12355175357301747648
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245092 ((2 * (n + 1) : ℤ) - A157532 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A340793.P12355175357301747648

namespace A340793

/-- `Δ[A245092(2*(n+1)-A157532(n+1))]` -/
def P12355175357301747648.Spec : Prop :=
  ∀ n, P12355175357301747648.a n = A340793 (n + 1)

end A340793

/-! ## A340793.P5653555135050903182

`Δ[A245092(n+2-A157532(n+1)+n)]`
-/

namespace A340793.P5653555135050903182
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245092 ((n + 2 : ℤ) - A157532 (n + 1) + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A340793.P5653555135050903182

namespace A340793

/-- `Δ[A245092(n+2-A157532(n+1)+n)]` -/
def P5653555135050903182.Spec : Prop :=
  ∀ n, P5653555135050903182.a n = A340793 (n + 1)

end A340793

/-! ## A340793.P3980645862507400317

`A000203(n+1)+A182629(n)-A046746(n)`
-/

namespace A340793.P3980645862507400317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1) + (A182629 n - A046746 n)

end

end A340793.P3980645862507400317

namespace A340793

/-- `A000203(n+1)+A182629(n)-A046746(n)` -/
def P3980645862507400317.Spec : Prop :=
  ∀ n, P3980645862507400317.a n = A340793 (n + 1)

end A340793

/-! ## A340793.P7339400046670295185

`Δ[A001065(A065262(abs(1-2*n)+1))+1+n]`
-/

namespace A340793.P7339400046670295185
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001065 (A065262 (|1 - (2 * n : ℤ)| + 1).toNat).toNat + 1 + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A340793.P7339400046670295185

namespace A340793

/-- `Δ[A001065(A065262(abs(1-2*n)+1))+1+n]` -/
def P7339400046670295185.Spec : Prop :=
  ∀ n, P7339400046670295185.a n = A340793 (n + 1)

end A340793

/-! ## A340793.P10349379525248619053

`A028310(A039653(n+1))-A039653(n)`
-/

namespace A340793.P10349379525248619053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (A039653 (n + 1)).toNat - A039653 n

end

end A340793.P10349379525248619053

namespace A340793

/-- `A028310(A039653(n+1))-A039653(n)` -/
def P10349379525248619053.Spec : Prop :=
  ∀ n, P10349379525248619053.a n = A340793 (n + 1)

end A340793

/-! ## A340793.P9820336462434909312

`Δ[A039653(n)-A014963(4*n+2)]`
-/

namespace A340793.P9820336462434909312
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039653 n - A014963 (4 * n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A340793.P9820336462434909312

namespace A340793

/-- `Δ[A039653(n)-A014963(4*n+2)]` -/
def P9820336462434909312.Spec : Prop :=
  ∀ n, P9820336462434909312.a n = A340793 (n + 1)

end A340793

/-! ## A340793.P17299820487622249582

`∑{#}[n, C(n, #)*A320568(#+1)]`
-/

namespace A340793.P17299820487622249582
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A320568 (k + 1)

end

end A340793.P17299820487622249582

namespace A340793

/-- `∑{#}[n, C(n, #)*A320568(#+1)]` -/
def P17299820487622249582.Spec : Prop :=
  ∀ n, P17299820487622249582.a n = A340793 (n + 1)

end A340793

/-! ## A340793.P14657331309743088062

`Δ[A322200(∑[n])]`
-/

namespace A340793.P14657331309743088062
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322200 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A340793.P14657331309743088062

namespace A340793

/-- `Δ[A322200(∑[n])]` -/
def P14657331309743088062.Spec : Prop :=
  ∀ n, P14657331309743088062.a n = A340793 (n + 1)

end A340793

/-!
# A340795: a(n) is the number of divisors of n that are Brazilian.

The programs for A340795, there is no canonical definition to state claims against.
-/

/-! ## A340795.P201940888590311959

`A324967(A353500(n+1)+A005811(n))`
-/

namespace A340795.P201940888590311959
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324967 (A353500 (n + 1) + A005811 n).toNat

end

end A340795.P201940888590311959

/-! ## A340795.P14546605674268379704

`A056978(C(A047201(n+1), 2^val(n+1, 2)))`
-/

namespace A340795.P14546605674268379704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056978 (Nat.choose (A047201 (n + 1)).toNat (2 ^ SequenceMachineLib.valuation (n + 1) 2))

end

end A340795.P14546605674268379704

/-! ## A340795.P16480072596847903873

`A220136(lt[A000081(n), A224064(2*n+5)]+1)`
-/

namespace A340795.P16480072596847903873
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000081 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224064 (2 * n + 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220136 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1)

end

end A340795.P16480072596847903873

/-! ## A340795.P458419282411376213

`A320005(A049905(n+1))`
-/

namespace A340795.P458419282411376213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320005 (A049905 (n + 1)).toNat

end

end A340795.P458419282411376213

/-!
# A340796: a(n) is the smallest number with exactly n divisors that are Brazilian.

The programs for A340796, there is no canonical definition to state claims against.
-/

/-! ## A340796.P10526385046262916651

`fo[A340795(n+1)]+1`
-/

namespace A340796.P10526385046262916651
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340795 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A340796.P10526385046262916651

/-!
# A340797: Integers whose number of divisors that are Brazilian sets a new record.

The programs for A340797, there is no canonical definition to state claims against.
-/

/-! ## A340797.P1051749937770186668

`A340796(record[A340795(n+1)])`
-/

namespace A340797.P1051749937770186668
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340795 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340796 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A340797.P1051749937770186668

/-! ## A340797.P14999880660584698781

`record[A340796(n)%A341057(3*n+5)]`
-/

namespace A340797.P14999880660584698781
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A340796 n) (A341057 (3 * n + 5))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A340797.P14999880660584698781

/-!
# A340798: Square array read by descending antidiagonals. Let G be a simple labeled graph on n nodes. T(n,k) is the number of ways to give G an acyclic orientation and a coloring function C:V(G) -> {1,2,...,k} so that u->v implies C(u) >= C(v) for all u,v in V(G), n >= 0, k >= 0.

The programs for A340798, there is no canonical definition to state claims against.
-/

/-! ## A340798.P8925500948117065760

`A294046(n)+A083910(A153701(n+1))`
-/

namespace A340798.P8925500948117065760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294046 n + A083910 (A153701 (n + 1)).toNat

end

end A340798.P8925500948117065760

/-! ## A340798.P1075617549028492726

`A400671(A185213(n))+A265521(A340986(n))`
-/

namespace A340798.P1075617549028492726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400671 (A185213 n).toNat + A265521 (A340986 n).toNat

end

end A340798.P1075617549028492726

/-! ## A340798.P9602867086712206081

`A072088(A349971(n+1))+A004526(A185213(n))`
-/

namespace A340798.P9602867086712206081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072088 (A349971 (n + 1)).toNat + A004526 (A185213 n).toNat

end

end A340798.P9602867086712206081

/-!
# A340799: a(n) is the smallest prime p such that p + 1 has 2n divisors.

The programs for A340799, there is no canonical definition to state claims against.
-/

/-! ## A340799.P5687957071320072826

`A151800(xor(2, A080371(n+1)))`
-/

namespace A340799.P5687957071320072826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151800 (Int.xor 2 (A080371 (n + 1))).toNat

end

end A340799.P5687957071320072826

/-! ## A340799.P9751944761239140699

`A006530(A006530(n+4)*A080371(n+1))`
-/

namespace A340799.P9751944761239140699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A006530 (n + 4) * A080371 (n + 1)).toNat

end

end A340799.P9751944761239140699

/-! ## A340799.P14635981441432398261

`A272476(A080371(n+1))`
-/

namespace A340799.P14635981441432398261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272476 (A080371 (n + 1)).toNat

end

end A340799.P14635981441432398261

/-! ## A340799.P960321511223664597

`A030101(A132479(n))*A080371(n+1)`
-/

namespace A340799.P960321511223664597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030101 (A132479 n).toNat * A080371 (n + 1)

end

end A340799.P960321511223664597

