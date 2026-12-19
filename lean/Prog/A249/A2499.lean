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
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C047
import Seq.B000.C049
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C003
import Seq.B003.C004
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B005.C000
import Seq.B005.C002
import Seq.B006.C000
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
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A249900: Sequence which reappears when consecutive terms are erased iff they both are either prime or nonprime.

The programs for A249900, there is no canonical definition to state claims against.
-/

/-! ## A249900.P6508866621473743384

`A073846(A249484(n))`
-/

namespace A249900.P6508866621473743384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073846 (A249484 n).toNat

end

end A249900.P6508866621473743384

/-! ## A249900.P2769267923945140687

`A073898(A249484(n)%A122912(n+1))`
-/

namespace A249900.P2769267923945140687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073898 (Int.tmod (A249484 n) (A122912 (n + 1))).toNat

end

end A249900.P2769267923945140687

/-!
# A249901: a(n) = mu(n) + bigomega(n).

The programs for A249901, the canonical program `A249901.P14839296610955459653` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A249901 has offset 1).

The definition of A249901 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A008683(n+1)+A001222(n+1)` (program `A249901.P14839296610955459653`, by `A249901.P14839296610955459653.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A249901.P14839296610955459653

`A008683(n+1)+A001222(n+1)`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A249901

/-- `A008683(n+1)+A001222(n+1)` -/
def P14839296610955459653.Spec : Prop :=
  ∀ n, P14839296610955459653.a n = A249901 (n + 1)

theorem P14839296610955459653.correct : P14839296610955459653.Spec := by
  intro n
  simp only [A249901, Nat.add_sub_cancel]

end A249901

/-! ## A249901.P8667145108754886665

`∏{e}[n+1, -floor(1/#)]+∑{e}[n+1, #]`
-/

namespace A249901.P8667145108754886665
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), (-⌊1 / (Nat.factorization (f1 n) p : ℚ)⌋) + ((∑ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p : ℕ) : ℤ)

end

end A249901.P8667145108754886665

namespace A249901

/-- `∏{e}[n+1, -floor(1/#)]+∑{e}[n+1, #]` -/
def P8667145108754886665.Spec : Prop :=
  ∀ n, P8667145108754886665.a n = A249901 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8667145108754886665.correct : P8667145108754886665.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A249901] [A249901.P8667145108754886665.f1, A249901.P8667145108754886665.f2, A249901.P8667145108754886665.a, A249901.P14839296610955459653.a] [A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a]

end A249901

/-! ## A249901.P12674257104915611347

`∑{e}[n+1, #]+∏{e}[n+1, -#!]%2`
-/

namespace A249901.P12674257104915611347
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p : ℕ) : ℤ) + Int.tmod (∏ p ∈ Nat.primeFactors (f2 n), (-(Nat.factorial (Nat.factorization (f2 n) p) : ℤ))) 2

end

end A249901.P12674257104915611347

namespace A249901

/-- `∑{e}[n+1, #]+∏{e}[n+1, -#!]%2` -/
def P12674257104915611347.Spec : Prop :=
  ∀ n, P12674257104915611347.a n = A249901 (n + 1)

end A249901

/-! ## A249901.P8655963881435246185

`∑{e}[n+1, #]+round(∏{e}[n+1, -#^-2])`
-/

namespace A249901.P8655963881435246185
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p : ℕ) : ℤ) + SequenceMachineLib.roundAway (∏ p ∈ Nat.primeFactors (f2 n), (-((Nat.factorization (f2 n) p : ℚ) ^ (-2 : ℤ))))

end

end A249901.P8655963881435246185

namespace A249901

/-- `∑{e}[n+1, #]+round(∏{e}[n+1, -#^-2])` -/
def P8655963881435246185.Spec : Prop :=
  ∀ n, P8655963881435246185.a n = A249901 (n + 1)

end A249901

/-! ## A249901.P12217322399440038994

`round(∏{e}[n+1, -#^-2])+log2(∏{e}[n+1, 2^#])`
-/

namespace A249901.P12217322399440038994
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.roundAway (∏ p ∈ Nat.primeFactors (f1 n), (-((Nat.factorization (f1 n) p : ℚ) ^ (-2 : ℤ)))) : ℝ) + Real.logb 2 ((∏ p ∈ Nat.primeFactors (f2 n), 2 ^ Nat.factorization (f2 n) p : ℕ) : ℝ)

end

end A249901.P12217322399440038994

namespace A249901

/-- `round(∏{e}[n+1, -#^-2])+log2(∏{e}[n+1, 2^#])` -/
def P12217322399440038994.Spec : Prop :=
  ∀ n, P12217322399440038994.a n = (A249901 (n + 1) : ℝ)

end A249901

/-! ## A249901.P5506854575440711702

`A008683(1+n)+∑{e}[1+n, #]`
-/

namespace A249901.P5506854575440711702
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (1 + n) + ((∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p : ℕ) : ℤ)

end

end A249901.P5506854575440711702

namespace A249901

/-- `A008683(1+n)+∑{e}[1+n, #]` -/
def P5506854575440711702.Spec : Prop :=
  ∀ n, P5506854575440711702.a n = A249901 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5506854575440711702.correct : P5506854575440711702.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A249901] [A249901.P5506854575440711702.f1, A249901.P5506854575440711702.a, A249901.P14839296610955459653.a] [A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a]

end A249901

/-! ## A249901.P15733268929592758812

`xor(∑{e}[1+n, #], A008966(n+1))`
-/

namespace A249901.P15733268929592758812
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor ((∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p : ℕ) : ℤ) (A008966 (n + 1))

end

end A249901.P15733268929592758812

namespace A249901

/-- `xor(∑{e}[1+n, #], A008966(n+1))` -/
def P15733268929592758812.Spec : Prop :=
  ∀ n, P15733268929592758812.a n = A249901 (n + 1)

end A249901

/-! ## A249901.P15573508237469101648

`∑{e}[n+1, #]+A325891(n+1)%2`
-/

namespace A249901.P15573508237469101648
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p : ℕ) : ℤ) + Int.tmod (A325891 (n + 1)) 2

end

end A249901.P15573508237469101648

namespace A249901

/-- `∑{e}[n+1, #]+A325891(n+1)%2` -/
def P15573508237469101648.Spec : Prop :=
  ∀ n, P15573508237469101648.a n = A249901 (n + 1)

end A249901

/-! ## A249901.P12199489604245694671

`xor(∑{e}[n+1, #], A063524(∏{e}[1+n, #]))`
-/

namespace A249901.P12199489604245694671
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor ((∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p : ℕ) : ℤ) (A063524 (∏ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p))

end

end A249901.P12199489604245694671

namespace A249901

/-- `xor(∑{e}[n+1, #], A063524(∏{e}[1+n, #]))` -/
def P12199489604245694671.Spec : Prop :=
  ∀ n, P12199489604245694671.a n = A249901 (n + 1)

end A249901

/-! ## A249901.P2489936066618717676

`A001222(n+1)+∏{e}[n+1, -floor(1/#)]`
-/

namespace A249901.P2489936066618717676
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 1) + ∏ p ∈ Nat.primeFactors (f1 n), (-⌊1 / (Nat.factorization (f1 n) p : ℚ)⌋)

end

end A249901.P2489936066618717676

namespace A249901

/-- `A001222(n+1)+∏{e}[n+1, -floor(1/#)]` -/
def P2489936066618717676.Spec : Prop :=
  ∀ n, P2489936066618717676.a n = A249901 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2489936066618717676.correct : P2489936066618717676.Spec := by
  intro n
  simp only [A249901, Nat.add_sub_cancel, A249901.P2489936066618717676.f1, A249901.P2489936066618717676.a, A249901.P14839296610955459653.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A249901

/-! ## A249901.P2411835016798069089

`xor(∑{e}[n+1, #], A063524((n+1)/∏{p}[n+1, #]))`
-/

namespace A249901.P2411835016798069089
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor ((∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p : ℕ) : ℤ) (A063524 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f2 n), p : ℕ) : ℚ))).toNat)

end

end A249901.P2411835016798069089

namespace A249901

/-- `xor(∑{e}[n+1, #], A063524((n+1)/∏{p}[n+1, #]))` -/
def P2411835016798069089.Spec : Prop :=
  ∀ n, P2411835016798069089.a n = A249901 (n + 1)

end A249901

/-! ## A249901.P10218561640958079955

`A008683(n+1)+Δ[A022559(n)]`
-/

namespace A249901.P10218561640958079955
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022559 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (n + 1) + (f1 (n + 1) - f1 n)

end

end A249901.P10218561640958079955

namespace A249901

/-- `A008683(n+1)+Δ[A022559(n)]` -/
def P10218561640958079955.Spec : Prop :=
  ∀ n, P10218561640958079955.a n = A249901 (n + 1)

end A249901

/-! ## A249901.P17996893573193495991

`A249767(n+1)+A046660(n+1)`
-/

namespace A249901.P17996893573193495991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249767 (n + 1) + A046660 (n + 1)

end

end A249901.P17996893573193495991

namespace A249901

/-- `A249767(n+1)+A046660(n+1)` -/
def P17996893573193495991.Spec : Prop :=
  ∀ n, P17996893573193495991.a n = A249901 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17996893573193495991.correct : P17996893573193495991.Spec := by
  intro n
  simp only [A249901, Nat.add_sub_cancel, A249901.P17996893573193495991.a, A249901.P14839296610955459653.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A046660, A046660.P3614759855976580945.a, A249767, A249767.P12062249745912461612.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A249901

/-! ## A249901.P1654959481451618466

`A076369(n+1)-A069345(n+1)`
-/

namespace A249901.P1654959481451618466
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076369 (n + 1) - A069345 (n + 1)

end

end A249901.P1654959481451618466

namespace A249901

/-- `A076369(n+1)-A069345(n+1)` -/
def P1654959481451618466.Spec : Prop :=
  ∀ n, P1654959481451618466.a n = A249901 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1654959481451618466.correct : P1654959481451618466.Spec := by
  intro n
  simp only [A249901, Nat.add_sub_cancel, A249901.P1654959481451618466.a, A249901.P14839296610955459653.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A069345, A069345.P4010349656515474516.a, A076369, A076369.P8196715672845264258.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A249901

/-! ## A249901.P18339444127998310718

`A086436(n+1)-A157658(n+1)`
-/

namespace A249901.P18339444127998310718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086436 (n + 1) - A157658 (n + 1)

end

end A249901.P18339444127998310718

namespace A249901

/-- `A086436(n+1)-A157658(n+1)` -/
def P18339444127998310718.Spec : Prop :=
  ∀ n, P18339444127998310718.a n = A249901 (n + 1)

end A249901

/-! ## A249901.P9661342673106724008

`A255201(n+1)-A289641(n+1)`
-/

namespace A249901.P9661342673106724008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255201 (n + 1) - A289641 (n + 1)

end

end A249901.P9661342673106724008

namespace A249901

/-- `A255201(n+1)-A289641(n+1)` -/
def P9661342673106724008.Spec : Prop :=
  ∀ n, P9661342673106724008.a n = A249901 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9661342673106724008.correct : P9661342673106724008.Spec := by
  intro n
  simp only [A249901, Nat.add_sub_cancel, A249901.P9661342673106724008.a, A249901.P14839296610955459653.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A255201, A255201.P10260826747868353202.a, A289641, A289641.P3974398798159448761.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A249901

/-! ## A249901.P291825285083532551

`xor(A001222(n+1), A008966(n+1))`
-/

namespace A249901.P291825285083532551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A001222 (n + 1)) (A008966 (n + 1))

end

end A249901.P291825285083532551

namespace A249901

/-- `xor(A001222(n+1), A008966(n+1))` -/
def P291825285083532551.Spec : Prop :=
  ∀ n, P291825285083532551.a n = A249901 (n + 1)

end A249901

/-! ## A249901.P14557982909591180762

`xor(A144494(n+1), A354819(n+1))`
-/

namespace A249901.P14557982909591180762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A144494 (n + 1)) (A354819 (n + 1))

end

end A249901.P14557982909591180762

namespace A249901

/-- `xor(A144494(n+1), A354819(n+1))` -/
def P14557982909591180762.Spec : Prop :=
  ∀ n, P14557982909591180762.a n = A249901 (n + 1)

end A249901

/-! ## A249901.P8087658342816172609

`xor(and(1, A002033(n)), A001222(n+1))`
-/

namespace A249901.P8087658342816172609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (Int.land 1 (A002033 n)) (A001222 (n + 1))

end

end A249901.P8087658342816172609

namespace A249901

/-- `xor(and(1, A002033(n)), A001222(n+1))` -/
def P8087658342816172609.Spec : Prop :=
  ∀ n, P8087658342816172609.a n = A249901 (n + 1)

end A249901

/-! ## A249901.P9964789668285005269

`A001222(n+1)+A007423(n+1)-1`
-/

namespace A249901.P9964789668285005269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 1) + (A007423 (n + 1) - 1)

end

end A249901.P9964789668285005269

namespace A249901

/-- `A001222(n+1)+A007423(n+1)-1` -/
def P9964789668285005269.Spec : Prop :=
  ∀ n, P9964789668285005269.a n = A249901 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9964789668285005269.correct : P9964789668285005269.Spec := by
  intro n
  simp only [A249901, Nat.add_sub_cancel, A249901.P9964789668285005269.a, A249901.P14839296610955459653.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A007423, A007423.P17981127199039660822.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A249901

/-!
# A249902: Numbers n such that 2n-1 and sigma(n) are both primes.

The programs for A249902, there is no canonical definition to state claims against.
-/

/-! ## A249902.P14180136595864427674

`ceil(A292447(1+n)/2)`
-/

namespace A249902.P14180136595864427674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A292447 (1 + n) : ℚ) / 2⌉

end

end A249902.P14180136595864427674

/-! ## A249902.P10786175200732222902

`round(A292447(n+1)/2)`
-/

namespace A249902.P10786175200732222902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A292447 (n + 1) : ℚ) / 2)

end

end A249902.P10786175200732222902

/-! ## A249902.P5109702821098213697

`(or(A175253(n+1), A292447(n+1))+1)/2`
-/

namespace A249902.P5109702821098213697
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lor (A175253 (n + 1)) (A292447 (n + 1)) + 1 : ℚ) / 2

end

end A249902.P5109702821098213697

/-! ## A249902.P2784289635907701705

`(or(A292447(n+1), A294934(n+1))+1)/2`
-/

namespace A249902.P2784289635907701705
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lor (A292447 (n + 1)) (A294934 (n + 1)) + 1 : ℚ) / 2

end

end A249902.P2784289635907701705

/-! ## A249902.P16543323996509825163

`A000224(A292447(n+1))`
-/

namespace A249902.P16543323996509825163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000224 (A292447 (n + 1)).toNat

end

end A249902.P16543323996509825163

/-!
# A249904: a(n) = mu(n) + sigma(n) - n.

The programs for A249904, the canonical program `A249904.P16116295632790744900` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A249904 has offset 1).

The definition of A249904 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A008683(n+1)+A000203(n+1)-(n+1)` (program `A249904.P16116295632790744900`, by `A249904.P16116295632790744900.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A249904.P4447606016963055088

`A001065(n+1)+A008683(n+1)`
-/

namespace A249904.P4447606016963055088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001065 (n + 1) + A008683 (n + 1)

end

end A249904.P4447606016963055088

namespace A249904

/-- `A001065(n+1)+A008683(n+1)` -/
def P4447606016963055088.Spec : Prop :=
  ∀ n, P4447606016963055088.a n = A249904 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4447606016963055088.correct : P4447606016963055088.Spec := by
  intro n
  simp only [A249904, Nat.add_sub_cancel, A249904.P4447606016963055088.a, A249904.P16116295632790744900.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A001065, A001065.P4097147489331274860.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A249904

/-! ## A249904.P16116295632790744900

`A008683(n+1)+A000203(n+1)-(n+1)`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A249904

/-- `A008683(n+1)+A000203(n+1)-(n+1)` -/
def P16116295632790744900.Spec : Prop :=
  ∀ n, P16116295632790744900.a n = A249904 (n + 1)

theorem P16116295632790744900.correct : P16116295632790744900.Spec := by
  intro n
  simp only [A249904, Nat.add_sub_cancel]

end A249904

/-! ## A249904.P6422185755035941392

`∑{d}[n+1, #%(n+1)]+round(∏{p}[n+1, -#]/(n+2))`
-/

namespace A249904.P6422185755035941392
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n), d % (n + 1) : ℕ) : ℤ) + SequenceMachineLib.roundAway (((∏ p ∈ Nat.primeFactors (f2 n), (-(p : ℤ)) : ℤ) : ℚ) / (n + 2 : ℚ))

end

end A249904.P6422185755035941392

namespace A249904

/-- `∑{d}[n+1, #%(n+1)]+round(∏{p}[n+1, -#]/(n+2))` -/
def P6422185755035941392.Spec : Prop :=
  ∀ n, P6422185755035941392.a n = A249904 (n + 1)

end A249904

/-! ## A249904.P9529960298859831729

`A008683(n+1)+∑[Δ[∑{d}[n, #]]-1]`
-/

namespace A249904.P9529960298859831729
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f3 n), d

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A249904.P9529960298859831729

namespace A249904

/-- `A008683(n+1)+∑[Δ[∑{d}[n, #]]-1]` -/
def P9529960298859831729.Spec : Prop :=
  ∀ n, P9529960298859831729.a n = A249904 (n + 1)

end A249904

/-! ## A249904.P5137142270414413658

`∑{d}[n+1, #%(n+1)]+A325891(n+1)%2`
-/

namespace A249904.P5137142270414413658
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n), d % (n + 1) : ℕ) : ℤ) + Int.tmod (A325891 (n + 1)) 2

end

end A249904.P5137142270414413658

namespace A249904

/-- `∑{d}[n+1, #%(n+1)]+A325891(n+1)%2` -/
def P5137142270414413658.Spec : Prop :=
  ∀ n, P5137142270414413658.a n = A249904 (n + 1)

end A249904

/-! ## A249904.P12547450719619358716

`round(∏{p}[n+1, -#]/(n+2))+n-A235796(n+1)`
-/

namespace A249904.P12547450719619358716
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((∏ p ∈ Nat.primeFactors (f1 n), (-(p : ℤ)) : ℤ) : ℚ) / (n + 2 : ℚ)) + ((n : ℤ) - A235796 (n + 1))

end

end A249904.P12547450719619358716

namespace A249904

/-- `round(∏{p}[n+1, -#]/(n+2))+n-A235796(n+1)` -/
def P12547450719619358716.Spec : Prop :=
  ∀ n, P12547450719619358716.a n = A249904 (n + 1)

end A249904

/-! ## A249904.P9458263913264145361

`round(∏{p}[n+1, -#]/(n+2))+Δ[A160664(n)]-(n+1)`
-/

namespace A249904.P9458263913264145361
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160664 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((∏ p ∈ Nat.primeFactors (f1 n), (-(p : ℤ)) : ℤ) : ℚ) / (n + 2 : ℚ)) + (f2 (n + 1) - f2 n - (n + 1 : ℤ))

end

end A249904.P9458263913264145361

namespace A249904

/-- `round(∏{p}[n+1, -#]/(n+2))+Δ[A160664(n)]-(n+1)` -/
def P9458263913264145361.Spec : Prop :=
  ∀ n, P9458263913264145361.a n = A249904 (n + 1)

end A249904

/-! ## A249904.P1360749430920947445

`∑{d}[n+1, #]-(n+1)-A077912(∏{e}[n+1, -floor(1/#)]+1)`
-/

namespace A249904.P1360749430920947445
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ) - (n + 1 : ℤ) - A077912 (∏ p ∈ Nat.primeFactors (f2 n), (-⌊1 / (Nat.factorization (f2 n) p : ℚ)⌋) + 1).toNat

end

end A249904.P1360749430920947445

namespace A249904

/-- `∑{d}[n+1, #]-(n+1)-A077912(∏{e}[n+1, -floor(1/#)]+1)` -/
def P1360749430920947445.Spec : Prop :=
  ∀ n, P1360749430920947445.a n = A249904 (n + 1)

end A249904

/-! ## A249904.P2237044775759795617

`A076369(n+1)+A033880(n+1)`
-/

namespace A249904.P2237044775759795617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076369 (n + 1) + A033880 (n + 1)

end

end A249904.P2237044775759795617

namespace A249904

/-- `A076369(n+1)+A033880(n+1)` -/
def P2237044775759795617.Spec : Prop :=
  ∀ n, P2237044775759795617.a n = A249904 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2237044775759795617.correct : P2237044775759795617.Spec := by
  intro n
  simp only [A249904, Nat.add_sub_cancel, A249904.P2237044775759795617.a, A249904.P16116295632790744900.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A033880, A033880.P6005875780263802708.a, A076369, A076369.P8196715672845264258.a, A001065, A001065.P4097147489331274860.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A249904

/-! ## A249904.P17978301353005071738

`A228620(n+1)+A051709(n+1)`
-/

namespace A249904.P17978301353005071738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228620 (n + 1) + A051709 (n + 1)

end

end A249904.P17978301353005071738

namespace A249904

/-- `A228620(n+1)+A051709(n+1)` -/
def P17978301353005071738.Spec : Prop :=
  ∀ n, P17978301353005071738.a n = A249904 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17978301353005071738.correct : P17978301353005071738.Spec := by
  intro n
  simp only [A249904, Nat.add_sub_cancel, A249904.P17978301353005071738.a, A249904.P16116295632790744900.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A051709, A051709.P8066883811744733228.a, A228620, A228620.P18425281222964885815.a, A000010, A000010.P4673923239450215316.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A249904

/-! ## A249904.P13460778283032276786

`A076369(n+1)-A033879(n+1)`
-/

namespace A249904.P13460778283032276786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076369 (n + 1) - A033879 (n + 1)

end

end A249904.P13460778283032276786

namespace A249904

/-- `A076369(n+1)-A033879(n+1)` -/
def P13460778283032276786.Spec : Prop :=
  ∀ n, P13460778283032276786.a n = A249904 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13460778283032276786.correct : P13460778283032276786.Spec := by
  intro n
  simp only [A249904, Nat.add_sub_cancel, A249904.P13460778283032276786.a, A249904.P16116295632790744900.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A033879, A033879.P5965131822542929609.a, A076369, A076369.P8196715672845264258.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A249904

/-! ## A249904.P15098880148488868389

`A209187(n+1)-A053139(n+1)`
-/

namespace A249904.P15098880148488868389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209187 (n + 1) - A053139 (n + 1)

end

end A249904.P15098880148488868389

namespace A249904

/-- `A209187(n+1)-A053139(n+1)` -/
def P15098880148488868389.Spec : Prop :=
  ∀ n, P15098880148488868389.a n = A249904 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15098880148488868389.correct : P15098880148488868389.Spec := by
  intro n
  simp only [A249904, Nat.add_sub_cancel, A249904.P15098880148488868389.a, A249904.P16116295632790744900.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A053139, A053139.P14434493847918876096.a, A209187, A209187.P1822992089248699320.a, A000010, A000010.P4673923239450215316.a, A051953, A051953.P11179276897610979764.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A249904

/-! ## A249904.P2133956575548020306

`A173455(n+1)-A157658(n+1)`
-/

namespace A249904.P2133956575548020306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173455 (n + 1) - A157658 (n + 1)

end

end A249904.P2133956575548020306

namespace A249904

/-- `A173455(n+1)-A157658(n+1)` -/
def P2133956575548020306.Spec : Prop :=
  ∀ n, P2133956575548020306.a n = A249904 (n + 1)

end A249904

/-! ## A249904.P18203510849178121406

`∑[A340793(n+1)-1]+A008683(n+1)`
-/

namespace A249904.P18203510849178121406
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340793 (n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + A008683 (n + 1)

end

end A249904.P18203510849178121406

namespace A249904

/-- `∑[A340793(n+1)-1]+A008683(n+1)` -/
def P18203510849178121406.Spec : Prop :=
  ∀ n, P18203510849178121406.a n = A249904 (n + 1)

end A249904

/-! ## A249904.P14316030697661507603

`A008683(n+1)+1-A033879(n+1)+n`
-/

namespace A249904.P14316030697661507603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (n + 1) + 1 - A033879 (n + 1) + (n : ℤ)

end

end A249904.P14316030697661507603

namespace A249904

/-- `A008683(n+1)+1-A033879(n+1)+n` -/
def P14316030697661507603.Spec : Prop :=
  ∀ n, P14316030697661507603.a n = A249904 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14316030697661507603.correct : P14316030697661507603.Spec := by
  intro n
  simp only [A249904, Nat.add_sub_cancel, A249904.P14316030697661507603.a, A249904.P16116295632790744900.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A033879, A033879.P5965131822542929609.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A249904

/-! ## A249904.P3495246925385349814

`A245092(2*n+1)+A008683(n+1)-(n+1)`
-/

namespace A249904.P3495246925385349814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245092 (2 * n + 1) + A008683 (n + 1) - (n + 1 : ℤ)

end

end A249904.P3495246925385349814

namespace A249904

/-- `A245092(2*n+1)+A008683(n+1)-(n+1)` -/
def P3495246925385349814.Spec : Prop :=
  ∀ n, P3495246925385349814.a n = A249904 (n + 1)

end A249904

/-! ## A249904.P17773448330784999005

`((A007814(n+1)+1)*A092673(n+1))%3+∑{d}[n+1, #]-(n+1)`
-/

namespace A249904.P17773448330784999005
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((A007814 (n + 1) + 1) * A092673 (n + 1)) 3 + (((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ) - (n + 1 : ℤ))

end

end A249904.P17773448330784999005

namespace A249904

/-- `((A007814(n+1)+1)*A092673(n+1))%3+∑{d}[n+1, #]-(n+1)` -/
def P17773448330784999005.Spec : Prop :=
  ∀ n, P17773448330784999005.a n = A249904 (n + 1)

end A249904

/-! ## A249904.P2143810149972594227

`A008683(n+1)+A000217(n)-A024816(n+1)`
-/

namespace A249904.P2143810149972594227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (n + 1) + A000217 n - A024816 (n + 1)

end

end A249904.P2143810149972594227

namespace A249904

/-- `A008683(n+1)+A000217(n)-A024816(n+1)` -/
def P2143810149972594227.Spec : Prop :=
  ∀ n, P2143810149972594227.a n = A249904 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2143810149972594227.correct : P2143810149972594227.Spec := by
  intro n
  simp only [A249904, Nat.add_sub_cancel, A249904.P2143810149972594227.a, A249904.P16116295632790744900.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A000217, A000217.P10269402890581615239.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A024816, A024816.P7425508905437877161.f1, A024816.P7425508905437877161.f2, A024816.P7425508905437877161.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A249904

/-! ## A249904.P5879964100989457408

`A008683(n+1)+A111490(n)-A004125(n+1)`
-/

namespace A249904.P5879964100989457408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (n + 1) + (A111490 n - A004125 (n + 1))

end

end A249904.P5879964100989457408

namespace A249904

/-- `A008683(n+1)+A111490(n)-A004125(n+1)` -/
def P5879964100989457408.Spec : Prop :=
  ∀ n, P5879964100989457408.a n = A249904 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P5879964100989457408.correct : P5879964100989457408.Spec := by
  sequence_tactic Tactics.window7_closers_references [A249904] [A249904.P5879964100989457408.a, A249904.P16116295632790744900.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A004125, A004125.P17154347137318566864.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A111490, A111490.P12273219940558635463.f2, A111490.P12273219940558635463.f1, A111490.P12273219940558635463.a]

end A249904

/-!
# A249905: Smallest number of vertices supporting a graph with exactly n Hamiltonian cycles up to direction.

The programs for A249905, there is no canonical definition to state claims against.
-/

/-! ## A249905.P4925276828601224300

`A352631(n+1)+A326702(A052330(2*(n+1)))`
-/

namespace A249905.P4925276828601224300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352631 (n + 1) + A326702 (A052330 (2 * (n + 1))).toNat

end

end A249905.P4925276828601224300

/-!
# A249908: G.f. (1-x)/(2*sqrt(5*x^2 + 2*x + 1)) - 1/2.

The programs for A249908, the canonical program `A249908.P11149735627571001488` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A249908 has offset 1).

The definition of A249908 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 289 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A249908.P11149735627571001488

`Δ[A098331(n)/(2*(-1)^n)]`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A249908

/-- `Δ[A098331(n)/(2*(-1)^n)]` -/
def P11149735627571001488.Spec : Prop :=
  ∀ n, P11149735627571001488.a n = (A249908 (n + 1) : ℚ)

end A249908

/-! ## A249908.P15656541998104858850

`Δ[A033999(n)/2*A098331(n)]`
-/

namespace A249908.P15656541998104858850
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A033999 n : ℚ) / 2 * (A098331 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A249908.P15656541998104858850

namespace A249908

/-- `Δ[A033999(n)/2*A098331(n)]` -/
def P15656541998104858850.Spec : Prop :=
  ∀ n, P15656541998104858850.a n = (A249908 (n + 1) : ℚ)

end A249908

/-! ## A249908.P11452055969239093358

`-((A104506(n)+A098331(n))/(-1)^n)`
-/

namespace A249908.P11452055969239093358
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  -((A104506 n + A098331 n : ℚ) / ((-1) ^ n : ℚ))

end

end A249908.P11452055969239093358

namespace A249908

/-- `-((A104506(n)+A098331(n))/(-1)^n)` -/
def P11452055969239093358.Spec : Prop :=
  ∀ n, P11452055969239093358.a n = (A249908 (n + 1) : ℚ)

end A249908

/-! ## A249908.P10370930754150570549

`(-1)^(n+1)*Δ[A098331(n)-A104507(n)]`
-/

namespace A249908.P10370930754150570549
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098331 n - A104507 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ (n + 1) * (f1 (n + 1) - f1 n)

end

end A249908.P10370930754150570549

namespace A249908

/-- `(-1)^(n+1)*Δ[A098331(n)-A104507(n)]` -/
def P10370930754150570549.Spec : Prop :=
  ∀ n, P10370930754150570549.a n = A249908 (n + 1)

end A249908

/-! ## A249908.P8803837145618767158

`Δ[A307819(A034856(n+1))/2]`
-/

namespace A249908.P8803837145618767158
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A307819 (A034856 (n + 1)).toNat : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A249908.P8803837145618767158

namespace A249908

/-- `Δ[A307819(A034856(n+1))/2]` -/
def P8803837145618767158.Spec : Prop :=
  ∀ n, P8803837145618767158.a n = (A249908 (n + 1) : ℚ)

end A249908

/-!
# A249909: Smallest prime factor of A241601(n), or 1 if A241601(n) = 1.

The programs for A249909, there is no canonical definition to state claims against.
-/

/-! ## A249909.P5633100634983697721

`A020639(A131685(n+1)*A241601(n))`
-/

namespace A249909.P5633100634983697721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A131685 (n + 1) * A241601 n).toNat

end

end A249909.P5633100634983697721

/-!
# A249910: Digital root of A003500(n).

The programs for A249910, the canonical program `A249910.P2603273969739878277` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A249910 has offset 0).

The definition of A249910 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A249910.P2603273969739878277

`9-a(n-3)` with `a(0)=2, a(1)=4, a(2)=5`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A249910

/-- `9-a(n-3)` -/
def P2603273969739878277.Spec : Prop :=
  ∀ n, P2603273969739878277.a n = A249910 n

theorem P2603273969739878277.correct : P2603273969739878277.Spec := by
  intro n
  simp only [A249910]

end A249910

/-!
# A249911: 60-gonal (hexacontagonal) numbers: a(n) = n(29n - 28).

The programs for A249911, the canonical program `A249911.P17963082718810515922` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A249911 has offset 0).

The definition of A249911 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(29*n-28)` (program `A249911.P17963082718810515922`, by `A249911.P17963082718810515922.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A249911.P17963082718810515922

`n*(29*n-28)`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A249911

/-- `n*(29*n-28)` -/
def P17963082718810515922.Spec : Prop :=
  ∀ n, P17963082718810515922.a n = A249911 n

theorem P17963082718810515922.correct : P17963082718810515922.Spec := by
  intro n
  simp only [A249911]

end A249911

/-! ## A249911.P9264409980682457425

`58*C(n, 2)+n`
-/

namespace A249911.P9264409980682457425
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  58 * Nat.choose n 2 + n

end

end A249911.P9264409980682457425

namespace A249911

/-- `58*C(n, 2)+n` -/
def P9264409980682457425.Spec : Prop :=
  ∀ n, (P9264409980682457425.a n : ℤ) = A249911 n

/-- Found by the tactic `unfold_references`. -/
theorem P9264409980682457425.correct : P9264409980682457425.Spec := by
  intro n
  simp only [A249911, Nat.add_sub_cancel, A249911.P9264409980682457425.a, A249911.P17963082718810515922.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A249911

/-! ## A249911.P3613969478653676155

`∑[58+a(n-1)]` with `a(0)=0, a(1)=1`
-/

namespace A249911.P3613969478653676155
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  58 + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A249911.P3613969478653676155

namespace A249911

/-- `∑[58+a(n-1)]` -/
def P3613969478653676155.Spec : Prop :=
  ∀ n, (P3613969478653676155.a n : ℤ) = A249911 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3613969478653676155.correct : P3613969478653676155.Spec := by
  sequence_tactic Tactics.keepers_merged [A249911] [A249911.P3613969478653676155.f1, A249911.P3613969478653676155.a, A249911.P17963082718810515922.a] []

end A249911

/-! ## A249911.P8273910344330041275

`29*n*(2*n)%(n+1)+n`
-/

namespace A249911.P8273910344330041275
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  29 * n * (2 * n % (n + 1)) + n

end

end A249911.P8273910344330041275

namespace A249911

/-- `29*n*(2*n)%(n+1)+n` -/
def P8273910344330041275.Spec : Prop :=
  ∀ n, (P8273910344330041275.a n : ℤ) = A249911 n

end A249911

/-! ## A249911.P17348366309533061651

`2*A360488(n)-n`
-/

namespace A249911.P17348366309533061651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A360488 n - (n : ℤ)

end

end A249911.P17348366309533061651

namespace A249911

/-- `2*A360488(n)-n` -/
def P17348366309533061651.Spec : Prop :=
  ∀ n, P17348366309533061651.a n = A249911 n

/-- Found by the tactic `unfold_references`. -/
theorem P17348366309533061651.correct : P17348366309533061651.Spec := by
  intro n
  simp only [A249911, Nat.add_sub_cancel, A249911.P17348366309533061651.a, A249911.P17963082718810515922.a, A360488, A360488.P16627206225299801977.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A249911

/-! ## A249911.P4451296324397717659

`A282853(n)+A064200(n)`
-/

namespace A249911.P4451296324397717659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282853 n + A064200 n

end

end A249911.P4451296324397717659

namespace A249911

/-- `A282853(n)+A064200(n)` -/
def P4451296324397717659.Spec : Prop :=
  ∀ n, P4451296324397717659.a n = A249911 n

/-- Found by the tactic `unfold_references`. -/
theorem P4451296324397717659.correct : P4451296324397717659.Spec := by
  intro n
  simp only [A249911, Nat.add_sub_cancel, A249911.P4451296324397717659.a, A249911.P17963082718810515922.a, A064200, A064200.P18272209519029569283.a, A282853, A282853.P10274591526643661106.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A249911

/-! ## A249911.P11070519965258312359

`A263228(n)-A045944(n)`
-/

namespace A249911.P11070519965258312359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263228 n - A045944 n

end

end A249911.P11070519965258312359

namespace A249911

/-- `A263228(n)-A045944(n)` -/
def P11070519965258312359.Spec : Prop :=
  ∀ n, P11070519965258312359.a n = A249911 n

/-- Found by the tactic `unfold_references`. -/
theorem P11070519965258312359.correct : P11070519965258312359.Spec := by
  intro n
  simp only [A249911, Nat.add_sub_cancel, A249911.P11070519965258312359.a, A249911.P17963082718810515922.a, A045944, A045944.P1947840734344051753.a, A263228, A263228.P10959549478456600720.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A249911

/-! ## A249911.P919256868109976323

`A244636(n)-A132770(n)`
-/

namespace A249911.P919256868109976323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244636 n - A132770 n

end

end A249911.P919256868109976323

namespace A249911

/-- `A244636(n)-A132770(n)` -/
def P919256868109976323.Spec : Prop :=
  ∀ n, P919256868109976323.a n = A249911 n

/-- Found by the tactic `unfold_references`. -/
theorem P919256868109976323.correct : P919256868109976323.Spec := by
  intro n
  simp only [A249911, Nat.add_sub_cancel, A249911.P919256868109976323.a, A249911.P17963082718810515922.a, A132770, A132770.P12357990989208412572.a, A244636, A244636.P15245594885132756061.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A249911

/-! ## A249911.P3268319924206271894

`A244635(n)-A135628(n)`
-/

namespace A249911.P3268319924206271894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244635 n - A135628 n

end

end A249911.P3268319924206271894

namespace A249911

/-- `A244635(n)-A135628(n)` -/
def P3268319924206271894.Spec : Prop :=
  ∀ n, P3268319924206271894.a n = A249911 n

/-- Found by the tactic `unfold_references`. -/
theorem P3268319924206271894.correct : P3268319924206271894.Spec := by
  intro n
  simp only [A249911, Nat.add_sub_cancel, A249911.P3268319924206271894.a, A249911.P17963082718810515922.a, A135628, A135628.P7718528101982605374.a, A244635, A244635.P2108405721463693193.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A249911

/-! ## A249911.P10244676885304254456

`A051624(n)+2*A064200(n)`
-/

namespace A249911.P10244676885304254456
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051624 n + 2 * A064200 n

end

end A249911.P10244676885304254456

namespace A249911

/-- `A051624(n)+2*A064200(n)` -/
def P10244676885304254456.Spec : Prop :=
  ∀ n, P10244676885304254456.a n = A249911 n

/-- Found by the tactic `unfold_references`. -/
theorem P10244676885304254456.correct : P10244676885304254456.Spec := by
  intro n
  simp only [A249911, Nat.add_sub_cancel, A249911.P10244676885304254456.a, A249911.P17963082718810515922.a, A051624, A051624.P2353499915457724243.a, A064200, A064200.P18272209519029569283.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A249911

/-! ## A249911.P17294948095765324127

`A244635(n)+n-A195819(n)`
-/

namespace A249911.P17294948095765324127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244635 n + ((n : ℤ) - A195819 n)

end

end A249911.P17294948095765324127

namespace A249911

/-- `A244635(n)+n-A195819(n)` -/
def P17294948095765324127.Spec : Prop :=
  ∀ n, P17294948095765324127.a n = A249911 n

/-- Found by the tactic `unfold_references`. -/
theorem P17294948095765324127.correct : P17294948095765324127.Spec := by
  intro n
  simp only [A249911, Nat.add_sub_cancel, A249911.P17294948095765324127.a, A249911.P17963082718810515922.a, A195819, A195819.P17425551630920011679.a, A244635, A244635.P2108405721463693193.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A249911

/-! ## A249911.P3280934740293277442

`A254474(n)+A282854(n)-n²`
-/

namespace A249911.P3280934740293277442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254474 n + (A282854 n - (n ^ 2 : ℤ))

end

end A249911.P3280934740293277442

namespace A249911

/-- `A254474(n)+A282854(n)-n²` -/
def P3280934740293277442.Spec : Prop :=
  ∀ n, P3280934740293277442.a n = A249911 n

/-- Found by the tactic `unfold_references`. -/
theorem P3280934740293277442.correct : P3280934740293277442.Spec := by
  intro n
  simp only [A249911, Nat.add_sub_cancel, A249911.P3280934740293277442.a, A249911.P17963082718810515922.a, A254474, A254474.P15703138997127178640.a, A282854, A282854.P10479849519924556517.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A249911

/-! ## A249911.P12473105164350248459

`A000290(n)+A064763(n)-A135628(n)`
-/

namespace A249911.P12473105164350248459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 n + (A064763 n - A135628 n)

end

end A249911.P12473105164350248459

namespace A249911

/-- `A000290(n)+A064763(n)-A135628(n)` -/
def P12473105164350248459.Spec : Prop :=
  ∀ n, P12473105164350248459.a n = A249911 n

/-- Found by the tactic `unfold_references`. -/
theorem P12473105164350248459.correct : P12473105164350248459.Spec := by
  intro n
  simp only [A249911, Nat.add_sub_cancel, A249911.P12473105164350248459.a, A249911.P17963082718810515922.a, A000290, A000290.P12206242496348924484.a, A064763, A064763.P5638320516339495305.a, A135628, A135628.P7718528101982605374.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A249911

/-! ## A249911.P1987004492322256021

`A051872(n)+A261343(n)-A001107(n)`
-/

namespace A249911.P1987004492322256021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051872 n + (A261343 n - A001107 n)

end

end A249911.P1987004492322256021

namespace A249911

/-- `A051872(n)+A261343(n)-A001107(n)` -/
def P1987004492322256021.Spec : Prop :=
  ∀ n, P1987004492322256021.a n = A249911 n

/-- Found by the tactic `unfold_references`. -/
theorem P1987004492322256021.correct : P1987004492322256021.Spec := by
  intro n
  simp only [A249911, Nat.add_sub_cancel, A249911.P1987004492322256021.a, A249911.P17963082718810515922.a, A001107, A001107.P15766833630772781234.a, A051872, A051872.P14981514250328426150.a, A261343, A261343.P1195641689784462972.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A249911

/-! ## A249911.P6001211949320933657

`A051867(n)+A098230(n)-A254474(n)`
-/

namespace A249911.P6001211949320933657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051867 n + (A098230 n - A254474 n)

end

end A249911.P6001211949320933657

namespace A249911

/-- `A051867(n)+A098230(n)-A254474(n)` -/
def P6001211949320933657.Spec : Prop :=
  ∀ n, P6001211949320933657.a n = A249911 n

end A249911

/-! ## A249911.P12838563771854102866

`A254474(n)+A261191(n)-A001107(n)`
-/

namespace A249911.P12838563771854102866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254474 n + (A261191 n - A001107 n)

end

end A249911.P12838563771854102866

namespace A249911

/-- `A254474(n)+A261191(n)-A001107(n)` -/
def P12838563771854102866.Spec : Prop :=
  ∀ n, P12838563771854102866.a n = A249911 n

/-- Found by the tactic `unfold_references`. -/
theorem P12838563771854102866.correct : P12838563771854102866.Spec := by
  intro n
  simp only [A249911, Nat.add_sub_cancel, A249911.P12838563771854102866.a, A249911.P17963082718810515922.a, A001107, A001107.P15766833630772781234.a, A254474, A254474.P15703138997127178640.a, A261191, A261191.P14259318423697160448.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A249911

/-! ## A249911.P4052353067628796897

`A254474(n)+A282852(n)-A000566(n)`
-/

namespace A249911.P4052353067628796897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254474 n + (A282852 n - A000566 n)

end

end A249911.P4052353067628796897

namespace A249911

/-- `A254474(n)+A282852(n)-A000566(n)` -/
def P4052353067628796897.Spec : Prop :=
  ∀ n, P4052353067628796897.a n = A249911 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4052353067628796897.correct : P4052353067628796897.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A249911] [A249911.P4052353067628796897.a, A249911.P17963082718810515922.a] [A000566, A000566.P16729495925051193587.a, A254474, A254474.P15703138997127178640.a, A282852, A282852.P10787036325409188800.a]

end A249911

/-! ## A249911.P1051446025909836497

`A255184(n)+A282850(n)-A000217(n)`
-/

namespace A249911.P1051446025909836497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255184 n + (A282850 n - A000217 n)

end

end A249911.P1051446025909836497

namespace A249911

/-- `A255184(n)+A282850(n)-A000217(n)` -/
def P1051446025909836497.Spec : Prop :=
  ∀ n, P1051446025909836497.a n = A249911 n

end A249911

/-! ## A249911.P13373553580810022048

`A282851(n)+A282851(n)-A001107(n)`
-/

namespace A249911.P13373553580810022048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282851 n + (A282851 n - A001107 n)

end

end A249911.P13373553580810022048

namespace A249911

/-- `A282851(n)+A282851(n)-A001107(n)` -/
def P13373553580810022048.Spec : Prop :=
  ∀ n, P13373553580810022048.a n = A249911 n

/-- Found by the tactic `unfold_references`. -/
theorem P13373553580810022048.correct : P13373553580810022048.Spec := by
  intro n
  simp only [A249911, Nat.add_sub_cancel, A249911.P13373553580810022048.a, A249911.P17963082718810515922.a, A001107, A001107.P15766833630772781234.a, A282851, A282851.P14785479597947437260.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A249911

/-! ## A249911.P12106936624559969345

`A254474(n)+A261343(n)-A051872(n)`
-/

namespace A249911.P12106936624559969345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254474 n + (A261343 n - A051872 n)

end

end A249911.P12106936624559969345

namespace A249911

/-- `A254474(n)+A261343(n)-A051872(n)` -/
def P12106936624559969345.Spec : Prop :=
  ∀ n, P12106936624559969345.a n = A249911 n

/-- Found by the tactic `unfold_references`. -/
theorem P12106936624559969345.correct : P12106936624559969345.Spec := by
  intro n
  simp only [A249911, Nat.add_sub_cancel, A249911.P12106936624559969345.a, A249911.P17963082718810515922.a, A051872, A051872.P14981514250328426150.a, A254474, A254474.P15703138997127178640.a, A261343, A261343.P1195641689784462972.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A249911

/-!
# A249914: Number of partitions of 4n with equal sums of odd and even parts.

The programs for A249914, there is no canonical definition to state claims against.
-/

/-! ## A249914.P7604407900625662602

`A000041(n)*A035294(n)`
-/

namespace A249914.P7604407900625662602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n * A035294 n

end

end A249914.P7604407900625662602

/-! ## A249914.P12017256803778559201

`A000041(n)*A000009(2*n)`
-/

namespace A249914.P12017256803778559201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n * A000009 (2 * n)

end

end A249914.P12017256803778559201

/-! ## A249914.P7009438410809892153

`sqrt(A001255(n))*A035294(n)`
-/

namespace A249914.P7009438410809892153
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A001255 n : ℝ) * (A035294 n : ℝ)

end

end A249914.P7009438410809892153

/-! ## A249914.P3776483173543498985

`A035294(n)*A035363(2*n)`
-/

namespace A249914.P3776483173543498985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035294 n * A035363 (2 * n)

end

end A249914.P3776483173543498985

/-! ## A249914.P7244563723247837595

`A000041(n)*A081360(2*n)`
-/

namespace A249914.P7244563723247837595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n * A081360 (2 * n)

end

end A249914.P7244563723247837595

/-! ## A249914.P122876805170149972

`A000041(n)*A035457(4*n)`
-/

namespace A249914.P122876805170149972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n * A035457 (4 * n)

end

end A249914.P122876805170149972

/-! ## A249914.P1951940195747190763

`∑[A002865(n)]*A000009(2*n)`
-/

namespace A249914.P1951940195747190763
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002865 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A000009 (2 * n)

end

end A249914.P1951940195747190763

/-! ## A249914.P13994243300471216572

`∑[A002865(n)]*A081360(2*n)`
-/

namespace A249914.P13994243300471216572
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002865 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A081360 (2 * n)

end

end A249914.P13994243300471216572

/-! ## A249914.P12713362390050956898

`A000009(2*n)*A035363(2*n)`
-/

namespace A249914.P12713362390050956898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000009 (2 * n) * A035363 (2 * n)

end

end A249914.P12713362390050956898

/-! ## A249914.P12330078766353217756

`A035363(2*n)*A081360(2*n)`
-/

namespace A249914.P12330078766353217756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035363 (2 * n) * A081360 (2 * n)

end

end A249914.P12330078766353217756

/-! ## A249914.P17627340520114294830

`A000009(2*n)*A119620(2*n)`
-/

namespace A249914.P17627340520114294830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000009 (2 * n) * A119620 (2 * n)

end

end A249914.P17627340520114294830

/-! ## A249914.P2188700387988824937

`A000009(2*n)*A035377(3*n)`
-/

namespace A249914.P2188700387988824937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000009 (2 * n) * A035377 (3 * n)

end

end A249914.P2188700387988824937

/-! ## A249914.P18376942988940716461

`A139582(n)/2*A000009(2*n)`
-/

namespace A249914.P18376942988940716461
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A139582 n : ℚ) / 2 * (A000009 (2 * n) : ℚ)

end

end A249914.P18376942988940716461

/-! ## A249914.P3416466806560711112

`A000009(2*n)*A035444(4*n)`
-/

namespace A249914.P3416466806560711112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000009 (2 * n) * A035444 (4 * n)

end

end A249914.P3416466806560711112

/-! ## A249914.P12046317716699555337

`(A027193(n)+A027187(n))*A035294(n)`
-/

namespace A249914.P12046317716699555337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A027193 n + A027187 n) * A035294 n

end

end A249914.P12046317716699555337

/-! ## A249914.P8124478125068671692

`(A282893(n)+A000041(n))*A000041(n)`
-/

namespace A249914.P8124478125068671692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A282893 n + A000041 n) * A000041 n

end

end A249914.P8124478125068671692

/-! ## A249914.P2324005480507295254

`(A035294(n)-A282893(n))*A035294(n)`
-/

namespace A249914.P2324005480507295254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A035294 n - A282893 n) * A035294 n

end

end A249914.P2324005480507295254

/-! ## A249914.P2545925327275288691

`(A047967(n)+A000009(n))*A000009(2*n)`
-/

namespace A249914.P2545925327275288691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A047967 n + A000009 n) * A000009 (2 * n)

end

end A249914.P2545925327275288691

/-! ## A249914.P9009743234777824051

`(A000070(n+1)-A120452(n+2))*A000009(2*n)`
-/

namespace A249914.P9009743234777824051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000070 (n + 1) - A120452 (n + 2)) * A000009 (2 * n)

end

end A249914.P9009743234777824051

/-! ## A249914.P15450043159927691211

`A000009(2*n)*A100824(2*n)`
-/

namespace A249914.P15450043159927691211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000009 (2 * n) * A100824 (2 * n)

end

end A249914.P15450043159927691211

/-!
# A249916: a(n) = 4*(n - 1) - a(n-3), n >= 3, a(0) = a(1) = 1, a(2) = 5.

The programs for A249916, the canonical program `A249916.P3008151745061053159` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A249916 has offset 0).

The definition of A249916 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `4*(n-1)-a(n-3)` (program `A249916.P3008151745061053159`, by `A249916.P3008151745061053159.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A249916.P3008151745061053159

`4*(n-1)-a(n-3)` with `a(0)=1, a(1)=1, a(2)=5`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A249916

/-- `4*(n-1)-a(n-3)` -/
def P3008151745061053159.Spec : Prop :=
  ∀ n, P3008151745061053159.a n = A249916 n

theorem P3008151745061053159.correct : P3008151745061053159.Spec := by
  intro n
  simp only [A249916]

end A249916

/-! ## A249916.P13896022298749689474

`ogf((1-x+4x^2-x^3+x^4)/(1-2x+x^2+x^3-2x^4+x^5))`
-/

namespace A249916.P13896022298749689474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, 4, -1, 1] [1, -2, 1, 1, -2, 1] n

end

end A249916.P13896022298749689474

namespace A249916

/-- `ogf((1-x+4x^2-x^3+x^4)/(1-2x+x^2+x^3-2x^4+x^5))` -/
def P13896022298749689474.Spec : Prop :=
  ∀ n, P13896022298749689474.a n = A249916 n

/-- Found by the tactic `generating_function`. -/
theorem P13896022298749689474.correct : P13896022298749689474.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A249916, Nat.add_sub_cancel, A249916.P13896022298749689474.a, A249916.P3008151745061053159.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A249916

/-! ## A249916.P4325789888169986584

`xor(2*n, gcd(3, 1-n))`
-/

namespace A249916.P4325789888169986584
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (2 * n) (Int.gcd 3 (1 - (n : ℤ)))

end

end A249916.P4325789888169986584

namespace A249916

/-- `xor(2*n, gcd(3, 1-n))` -/
def P4325789888169986584.Spec : Prop :=
  ∀ n, (P4325789888169986584.a n : ℤ) = A249916 n

end A249916

/-! ## A249916.P5267242695836938983

`2*xor(n, ∑[n]%3)+1`
-/

namespace A249916.P5267242695836938983
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * Nat.xor n ((∑ j ∈ Finset.range (n + 1), f1 j) % 3) + 1

end

end A249916.P5267242695836938983

namespace A249916

/-- `2*xor(n, ∑[n]%3)+1` -/
def P5267242695836938983.Spec : Prop :=
  ∀ n, (P5267242695836938983.a n : ℤ) = A249916 n

end A249916

/-! ## A249916.P13432942336271758432

`xor(∑[2*n]%3, Δ[n²])`
-/

namespace A249916.P13432942336271758432
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (((∑ j ∈ Finset.range (n + 1), f1 j) % 3 : ℕ) : ℤ) ((f2 (n + 1) : ℤ) - (f2 n : ℤ))

end

end A249916.P13432942336271758432

namespace A249916

/-- `xor(∑[2*n]%3, Δ[n²])` -/
def P13432942336271758432.Spec : Prop :=
  ∀ n, P13432942336271758432.a n = A249916 n

end A249916

/-! ## A249916.P5266332442386132079

`∑[4-a(n-3)]` with `a(0)=1, a(1)=0, a(2)=4, a(3)=2`
-/

namespace A249916.P5266332442386132079
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 4, 2] fun n f1 =>
  4 - f1 (n - 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A249916.P5266332442386132079

namespace A249916

/-- `∑[4-a(n-3)]` -/
def P5266332442386132079.Spec : Prop :=
  ∀ n, P5266332442386132079.a n = A249916 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5266332442386132079.correct : P5266332442386132079.Spec := by
  sequence_tactic Tactics.keepers_merged [A249916] [A249916.P5266332442386132079.f1, A249916.P5266332442386132079.a, A249916.P3008151745061053159.a] []

end A249916

/-! ## A249916.P3353698703291488329

`xor(gcd(6, 2*n+1), 2*n)`
-/

namespace A249916.P3353698703291488329
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (Nat.gcd 6 (2 * n + 1)) (2 * n)

end

end A249916.P3353698703291488329

namespace A249916

/-- `xor(gcd(6, 2*n+1), 2*n)` -/
def P3353698703291488329.Spec : Prop :=
  ∀ n, (P3353698703291488329.a n : ℤ) = A249916 n

end A249916

/-! ## A249916.P8291038600324657255

`or(1, xor(2*n, (n+1)%3))`
-/

namespace A249916.P8291038600324657255
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (Nat.xor (2 * n) ((n + 1) % 3))

end

end A249916.P8291038600324657255

namespace A249916

/-- `or(1, xor(2*n, (n+1)%3))` -/
def P8291038600324657255.Spec : Prop :=
  ∀ n, (P8291038600324657255.a n : ℤ) = A249916 n

end A249916

/-! ## A249916.P12959527964208905305

`xor(2*n, or(1, (2*n)%3))`
-/

namespace A249916.P12959527964208905305
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (2 * n) (Nat.lor 1 (2 * n % 3))

end

end A249916.P12959527964208905305

namespace A249916

/-- `xor(2*n, or(1, (2*n)%3))` -/
def P12959527964208905305.Spec : Prop :=
  ∀ n, (P12959527964208905305.a n : ℤ) = A249916 n

end A249916

/-! ## A249916.P11012004584313686174

`xor(2*n, (2*n+1)²%6)`
-/

namespace A249916.P11012004584313686174
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (2 * n) ((2 * n + 1) ^ 2 % 6)

end

end A249916.P11012004584313686174

namespace A249916

/-- `xor(2*n, (2*n+1)²%6)` -/
def P11012004584313686174.Spec : Prop :=
  ∀ n, (P11012004584313686174.a n : ℤ) = A249916 n

end A249916

/-! ## A249916.P17293414830399187823

`2*xor(n, char[3*n+1])+1`
-/

namespace A249916.P17293414830399187823
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * Nat.xor n (if ∃ j, f1 j = n then 1 else 0) + 1

end

end A249916.P17293414830399187823

namespace A249916

/-- `2*xor(n, char[3*n+1])+1` -/
def P17293414830399187823.Spec : Prop :=
  ∀ n, (P17293414830399187823.a n : ℤ) = A249916 n

end A249916

/-! ## A249916.P6745785876688350537

`xor(2*n, and(3, (2*n+1)%6))`
-/

namespace A249916.P6745785876688350537
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (2 * n) (Nat.land 3 ((2 * n + 1) % 6))

end

end A249916.P6745785876688350537

namespace A249916

/-- `xor(2*n, and(3, (2*n+1)%6))` -/
def P6745785876688350537.Spec : Prop :=
  ∀ n, (P6745785876688350537.a n : ℤ) = A249916 n

end A249916

/-! ## A249916.P15633102173548008275

`2*n+1-A131723(n)%3`
-/

namespace A249916.P15633102173548008275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n + 1 : ℤ) - Int.tmod (A131723 n) 3

end

end A249916.P15633102173548008275

namespace A249916

/-- `2*n+1-A131723(n)%3` -/
def P15633102173548008275.Spec : Prop :=
  ∀ n, P15633102173548008275.a n = A249916 n

end A249916

/-! ## A249916.P1419081918468559931

`xor(2*n, A164848(2*n+1))`
-/

namespace A249916.P1419081918468559931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (2 * n : ℤ) (A164848 (2 * n + 1))

end

end A249916.P1419081918468559931

namespace A249916

/-- `xor(2*n, A164848(2*n+1))` -/
def P1419081918468559931.Spec : Prop :=
  ∀ n, P1419081918468559931.a n = A249916 n

end A249916

/-! ## A249916.P13819330584358086620

`Δ[n²-A008683(gcd(n+3, 2*n))]`
-/

namespace A249916.P13819330584358086620
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - A008683 (Nat.gcd (n + 3) (2 * n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A249916.P13819330584358086620

namespace A249916

/-- `Δ[n²-A008683(gcd(n+3, 2*n))]` -/
def P13819330584358086620.Spec : Prop :=
  ∀ n, P13819330584358086620.a n = A249916 n

end A249916

/-! ## A249916.P2539016824789223446

`xor(2*n+1, 5-A020639(5*(2*n+1)))`
-/

namespace A249916.P2539016824789223446
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (2 * n + 1 : ℤ) (5 - A020639 (5 * (2 * n + 1)))

end

end A249916.P2539016824789223446

namespace A249916

/-- `xor(2*n+1, 5-A020639(5*(2*n+1)))` -/
def P2539016824789223446.Spec : Prop :=
  ∀ n, P2539016824789223446.a n = A249916 n

end A249916

/-! ## A249916.P11059307008831929892

`A028357(n)-A030451(n)`
-/

namespace A249916.P11059307008831929892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028357 n - A030451 n

end

end A249916.P11059307008831929892

namespace A249916

/-- `A028357(n)-A030451(n)` -/
def P11059307008831929892.Spec : Prop :=
  ∀ n, P11059307008831929892.a n = A249916 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11059307008831929892.correct : P11059307008831929892.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A249916] [A249916.P11059307008831929892.a, A249916.P3008151745061053159.a] [A028357, A028357.P7497398478503854181.a, A030451, A030451.P7052687886994460928.a]

end A249916

/-! ## A249916.P6790585369649906794

`A007310(∑[A093719(n+3)])`
-/

namespace A249916.P6790585369649906794
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093719 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007310 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A249916.P6790585369649906794

namespace A249916

/-- `A007310(∑[A093719(n+3)])` -/
def P6790585369649906794.Spec : Prop :=
  ∀ n, P6790585369649906794.a n = A249916 n

end A249916

/-! ## A249916.P17972894694997863688

`A108118(A108118(n+1)-n)`
-/

namespace A249916.P17972894694997863688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108118 (A108118 (n + 1) - (n : ℤ)).toNat

end

end A249916.P17972894694997863688

namespace A249916

/-- `A108118(A108118(n+1)-n)` -/
def P17972894694997863688.Spec : Prop :=
  ∀ n, P17972894694997863688.a n = A249916 n

end A249916

/-! ## A249916.P13647519427326726031

`A168276(n+1)-A130151(n)`
-/

namespace A249916.P13647519427326726031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168276 (n + 1) - A130151 n

end

end A249916.P13647519427326726031

namespace A249916

/-- `A168276(n+1)-A130151(n)` -/
def P13647519427326726031.Spec : Prop :=
  ∀ n, P13647519427326726031.a n = A249916 n

end A249916

/-!
# A249918: Inverse permutation to A203069.

The programs for A249918, there is no canonical definition to state claims against.
-/

/-! ## A249918.P10057970291164189037

`fo[A203069(n+1)-1]+1`
-/

namespace A249918.P10057970291164189037
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203069 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A249918.P10057970291164189037

/-!
# A249919: Number of LCD (liquid-crystal display) segments needed to display n in binary.

The programs for A249919, the canonical program `A249919.P15917977027172728127` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A249919 has offset 0).

The definition of A249919 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007088, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A249919.P15917977027172728127

`A010371(A007088(n))`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A249919

/-- `A010371(A007088(n))` -/
def P15917977027172728127.Spec : Prop :=
  ∀ n, P15917977027172728127.a n = A249919 n

theorem P15917977027172728127.correct : P15917977027172728127.Spec := by
  intro n
  simp only [A249919]

end A249919

/-! ## A249919.P9766054398298117375

`a(floor(n/2))+a(n%2)` with `a(0)=6, a(1)=2`
-/

namespace A249919.P9766054398298117375
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [6, 2] fun n a =>
  a ⌊(n : ℚ) / 2⌋.toNat + a (n % 2)

end

end A249919.P9766054398298117375

namespace A249919

/-- `a(floor(n/2))+a(n%2)` -/
def P9766054398298117375.Spec : Prop :=
  ∀ n, (P9766054398298117375.a n : ℤ) = A249919 n

end A249919

/-! ## A249919.P5654298694799494964

`∑{digits}[A007088(n), A002378(2-#)]`
-/

namespace A249919.P5654298694799494964
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A002378 (2 - x)).sum

end

end A249919.P5654298694799494964

namespace A249919

/-- `∑{digits}[A007088(n), A002378(2-#)]` -/
def P5654298694799494964.Spec : Prop :=
  ∀ n, P5654298694799494964.a n = A249919 n

end A249919

/-! ## A249919.P11495487948835360248

`∑{digits}[A007088(n), A326300(2-#)]`
-/

namespace A249919.P11495487948835360248
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A326300 (2 - x)).sum

end

end A249919.P11495487948835360248

namespace A249919

/-- `∑{digits}[A007088(n), A326300(2-#)]` -/
def P11495487948835360248.Spec : Prop :=
  ∀ n, P11495487948835360248.a n = A249919 n

end A249919

/-! ## A249919.P6992351773563132782

`∑{digits}[A007088(n), A000010(7-#)]`
-/

namespace A249919.P6992351773563132782
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A000010 (7 - x)).sum

end

end A249919.P6992351773563132782

namespace A249919

/-- `∑{digits}[A007088(n), A000010(7-#)]` -/
def P6992351773563132782.Spec : Prop :=
  ∀ n, P6992351773563132782.a n = A249919 n

end A249919

/-! ## A249919.P13252025330998746844

`2*(A008585(A023416(n))+A000120(n))`
-/

namespace A249919.P13252025330998746844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A008585 (A023416 n).toNat + A000120 n)

end

end A249919.P13252025330998746844

namespace A249919

/-- `2*(A008585(A023416(n))+A000120(n))` -/
def P13252025330998746844.Spec : Prop :=
  ∀ n, P13252025330998746844.a n = A249919 n

end A249919

/-! ## A249919.P8039897573195351624

`2*(A322131(A023416(n))+A070939(n))`
-/

namespace A249919.P8039897573195351624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A322131 (A023416 n).toNat + A070939 n)

end

end A249919.P8039897573195351624

namespace A249919

/-- `2*(A322131(A023416(n))+A070939(n))` -/
def P8039897573195351624.Spec : Prop :=
  ∀ n, P8039897573195351624.a n = A249919 n

end A249919

/-! ## A249919.P11723422514707816217

`∑{digits}[A007088(n), A194626(A023607(2-#))]`
-/

namespace A249919.P11723422514707816217
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A194626 (A023607 (2 - x)).toNat).sum

end

end A249919.P11723422514707816217

namespace A249919

/-- `∑{digits}[A007088(n), A194626(A023607(2-#))]` -/
def P11723422514707816217.Spec : Prop :=
  ∀ n, P11723422514707816217.a n = A249919 n

end A249919

/-! ## A249919.P16753969090259139517

`2*∑{digits}[A007088(n), A058695(A212804(#))]`
-/

namespace A249919.P16753969090259139517
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A058695 (A212804 x).toNat).sum

end

end A249919.P16753969090259139517

namespace A249919

/-- `2*∑{digits}[A007088(n), A058695(A212804(#))]` -/
def P16753969090259139517.Spec : Prop :=
  ∀ n, P16753969090259139517.a n = A249919 n

end A249919

/-! ## A249919.P5795091180852524997

`∑{digits}[A007088(n), A342802(A244544(#))+5]`
-/

namespace A249919.P5795091180852524997
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A342802 (A244544 x).toNat + 5).sum

end

end A249919.P5795091180852524997

namespace A249919

/-- `∑{digits}[A007088(n), A342802(A244544(#))+5]` -/
def P5795091180852524997.Spec : Prop :=
  ∀ n, P5795091180852524997.a n = A249919 n

end A249919

/-!
# A249920: Inverse permutation to A055266.

The programs for A249920, there is no canonical definition to state claims against.
-/

/-! ## A249920.P8595578142218370890

`fo[A055266(n+1)-1]+1`
-/

namespace A249920.P8595578142218370890
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055266 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A249920.P8595578142218370890

/-! ## A249920.P6248580014770326807

`A055266(A055266(A055266(A055266(A055266(n+1)))))`
-/

namespace A249920.P6248580014770326807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055266 (A055266 (A055266 (A055266 (A055266 (n + 1)).toNat).toNat).toNat).toNat

end

end A249920.P6248580014770326807

/-! ## A249920.P15506711673395091024

`fo[A253074(n+1)-1]`
-/

namespace A249920.P15506711673395091024
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253074 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A249920.P15506711673395091024

/-! ## A249920.P8080786266379572330

`A253074(A253074(A253074(A253074(A253074(n+2)+1)+1)+1)+1)`
-/

namespace A249920.P8080786266379572330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253074 (A253074 (A253074 (A253074 (A253074 (n + 2) + 1).toNat + 1).toNat + 1).toNat + 1).toNat

end

end A249920.P8080786266379572330

/-!
# A249921: G.f.: Sum_{n>=0} x^n / (1-2*x)^(2*n+1) * [Sum_{k=0..n} C(n,k)^2 * 2^k * x^k] * [Sum_{k=0..n} C(n,k)^2 * 4^k * x^k].

The programs for A249921, there is no canonical definition to state claims against.
-/

/-! ## A249921.P8607009639755002482

`A020497(∑[A060905(n)])`
-/

namespace A249921.P8607009639755002482
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060905 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020497 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A249921.P8607009639755002482

/-!
# A249922: E.g.f. satisfies: A(x) = x + 4*A(x)^5/5.

The programs for A249922, there is no canonical definition to state claims against.
-/

/-! ## A249922.P12767394143207679573

`record[A249787(n)]`
-/

namespace A249922.P12767394143207679573
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249787 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A249922.P12767394143207679573

/-! ## A249922.P5742351985370329850

`A249787(4*n+1)`
-/

namespace A249922.P5742351985370329850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249787 (4 * n + 1)

end

end A249922.P5742351985370329850

/-! ## A249922.P1947826799203033823

`(4/5)^n*(5*n)!/n!`
-/

namespace A249922.P1947826799203033823
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((4 : ℚ) / 5) ^ n * (Nat.factorial (5 * n) : ℚ) / (Nat.factorial n : ℚ)

end

end A249922.P1947826799203033823

/-!
# A249924: G.f. A(x) satisfies: x = A(x) - 3*A(x)^2 + A(x)^3.

The programs for A249924, the canonical program `A249924.P4732614307003141816` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A249924 has offset 1).

The definition of A249924 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A249924.P4732614307003141816

`∑{#}[n, C(n+1+#-1, #)*C(3*(n+1)+#-2, n+1-#-1)]/(n+1)`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A249924

/-- `∑{#}[n, C(n+1+#-1, #)*C(3*(n+1)+#-2, n+1-#-1)]/(n+1)` -/
def P4732614307003141816.Spec : Prop :=
  ∀ n, P4732614307003141816.a n = (A249924 (n + 1) : ℚ)

end A249924

/-! ## A249924.P13817690959206829137

`A125662(∑[4*n])/(n+1)`
-/

namespace A249924.P13817690959206829137
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A125662 (∑ j ∈ Finset.range (n + 1), f1 j) : ℚ) / (n + 1 : ℚ)

end

end A249924.P13817690959206829137

namespace A249924

/-- `A125662(∑[4*n])/(n+1)` -/
def P13817690959206829137.Spec : Prop :=
  ∀ n, P13817690959206829137.a n = (A249924 (n + 1) : ℚ)

end A249924

/-! ## A249924.P11642372413042595473

`A172249(A062728(n))/(n+1)`
-/

namespace A249924.P11642372413042595473
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A172249 (A062728 n).toNat : ℚ) / (n + 1 : ℚ)

end

end A249924.P11642372413042595473

namespace A249924

/-- `A172249(A062728(n))/(n+1)` -/
def P11642372413042595473.Spec : Prop :=
  ∀ n, P11642372413042595473.a n = (A249924 (n + 1) : ℚ)

end A249924

/-!
# A249925: G.f. satisfies: A(x) = 1 + 2*x*A(x) + 5*x^2*A(x)^2.

The programs for A249925, the canonical program `A249925.P5354419124726506676` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A249925 has offset 0).

The definition of A249925 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A249925.P5354419124726506676

`∑{#}[n, A000045(#+1)*A000045(n-#+1)*A000108(#)*A000108(n-#)]`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A249925

/-- `∑{#}[n, A000045(#+1)*A000045(n-#+1)*A000108(#)*A000108(n-#)]` -/
def P5354419124726506676.Spec : Prop :=
  ∀ n, P5354419124726506676.a n = A249925 n

theorem P5354419124726506676.correct : P5354419124726506676.Spec := by
  intro n
  simp only [A249925]

end A249925

/-! ## A249925.P12935070842437827154

`∑{#}[n, C(n, #)*A091148(#)]`
-/

namespace A249925.P12935070842437827154
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A091148 k

end

end A249925.P12935070842437827154

namespace A249925

/-- `∑{#}[n, C(n, #)*A091148(#)]` -/
def P12935070842437827154.Spec : Prop :=
  ∀ n, P12935070842437827154.a n = A249925 n

end A249925

/-! ## A249925.P5100646927245483579

`∑{#}[n, A098614(#)*A098614(n-#)]`
-/

namespace A249925.P5100646927245483579
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A098614 k * A098614 (n - k)

end

end A249925.P5100646927245483579

namespace A249925

/-- `∑{#}[n, A098614(#)*A098614(n-#)]` -/
def P5100646927245483579.Spec : Prop :=
  ∀ n, P5100646927245483579.a n = A249925 n

end A249925

/-! ## A249925.P11873671879325342633

`A103971(n+1)/5`
-/

namespace A249925.P11873671879325342633
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A103971 (n + 1) : ℚ) / 5

end

end A249925.P11873671879325342633

namespace A249925

/-- `A103971(n+1)/5` -/
def P11873671879325342633.Spec : Prop :=
  ∀ n, P11873671879325342633.a n = (A249925 n : ℚ)

end A249925

/-! ## A249925.P10287578049490224034

`Δ[∑[A103971(n)]/5]`
-/

namespace A249925.P10287578049490224034
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103971 n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℤ) : ℚ) / 5

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A249925.P10287578049490224034

namespace A249925

/-- `Δ[∑[A103971(n)]/5]` -/
def P10287578049490224034.Spec : Prop :=
  ∀ n, P10287578049490224034.a n = (A249925 n : ℚ)

end A249925

/-!
# A249926: G.f. A(x) satisfies: 1+x = A(x)^2 + A(x)^4 - A(x)^5.

The programs for A249926, there is no canonical definition to state claims against.
-/

/-! ## A249926.P10084865732762183904

`A023605(A350906(n)+A308946(n))`
-/

namespace A249926.P10084865732762183904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023605 (A350906 n + A308946 n).toNat

end

end A249926.P10084865732762183904

/-!
# A249927: G.f. A(x) satisfies: 1+x = 2*A(x)^3 - A(x)^5.

The programs for A249927, there is no canonical definition to state claims against.
-/

/-! ## A249927.P8916617243812284590

`xor(A111333(A111343(n)), A241414(n))`
-/

namespace A249927.P8916617243812284590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A111333 (A111343 n).toNat) (A241414 n)

end

end A249927.P8916617243812284590

/-!
# A249928: G.f. A(x) satisfies: 1+x = A(x)^2 + A(x)^5 - A(x)^6.

The programs for A249928, there is no canonical definition to state claims against.
-/

/-! ## A249928.P9826667629862741288

`A161822(Δ[n²]^n)`
-/

namespace A249928.P9826667629862741288
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161822 (((f1 (n + 1) : ℤ) - (f1 n : ℤ)) ^ n).toNat

end

end A249928.P9826667629862741288

/-!
# A249929: G.f. A(x) satisfies: 1+x = A(x)^3 + A(x)^4 - A(x)^6.

The programs for A249929, there is no canonical definition to state claims against.
-/

/-! ## A249929.P15379440290328253667

`A118103(A083355(n))`
-/

namespace A249929.P15379440290328253667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118103 (A083355 n).toNat

end

end A249929.P15379440290328253667

/-!
# A249930: G.f. A(x) satisfies: 1+x = A(x)^2 + A(x)^6 - A(x)^7.

The programs for A249930, there is no canonical definition to state claims against.
-/

/-! ## A249930.P5994592119920045792

`A038770(Δ[n²]^(n-1))`
-/

namespace A249930.P5994592119920045792
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038770 (SequenceMachineLib.roundAway (((f1 (n + 1) : ℤ) - (f1 n : ℤ) : ℚ) ^ ((n : ℤ) - 1 : ℤ))).toNat

end

end A249930.P5994592119920045792

/-!
# A249931: G.f. A(x) satisfies: 1+x = A(x)^3 + A(x)^5 - A(x)^7.

The programs for A249931, there is no canonical definition to state claims against.
-/

/-! ## A249931.P16788111079449960675

`A025044(A054272(n!))`
-/

namespace A249931.P16788111079449960675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025044 (A054272 (Nat.factorial n)).toNat

end

end A249931.P16788111079449960675

/-!
# A249932: G.f. A(x) satisfies: 1+x = 2*A(x)^4 - A(x)^7.

The programs for A249932, there is no canonical definition to state claims against.
-/

/-! ## A249932.P8601316636488855309

`A187212(A007564(n))`
-/

namespace A249932.P8601316636488855309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187212 (A007564 n).toNat

end

end A249932.P8601316636488855309

/-!
# A249933: G.f. A(x) satisfies: 3*A(x) - 2*(1+x) = Series_Reversion( x/(2*A(x) - (1+x)) )/x.

The programs for A249933, there is no canonical definition to state claims against.
-/

/-! ## A249933.P5838612708535013853

`ceil(A326604(n)/3)`
-/

namespace A249933.P5838612708535013853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A326604 n : ℚ) / 3⌉

end

end A249933.P5838612708535013853

/-! ## A249933.P15193727257547453559

`A326604(A233583(n+1))/3`
-/

namespace A249933.P15193727257547453559
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A326604 (A233583 (n + 1)).toNat : ℚ) / 3

end

end A249933.P15193727257547453559

/-! ## A249933.P11604188288267930856

`A326604(n)/A193592(A027379(n))`
-/

namespace A249933.P11604188288267930856
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A326604 n : ℚ) / (A193592 (A027379 n).toNat : ℚ)

end

end A249933.P11604188288267930856

/-! ## A249933.P15263595018078146866

`A326604(n)/A193592(A055998(n))`
-/

namespace A249933.P15263595018078146866
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A326604 n : ℚ) / (A193592 (A055998 n).toNat : ℚ)

end

end A249933.P15263595018078146866

/-! ## A249933.P2195340669019648293

`A326604(n)/A153284(A008578(n+1))`
-/

namespace A249933.P2195340669019648293
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A326604 n : ℚ) / (A153284 (A008578 (n + 1)).toNat : ℚ)

end

end A249933.P2195340669019648293

/-!
# A249934: G.f. A(x) satisfies: x = Sum_{n>=1} 1/A(x)^(3*n) * Product_{k=1..n} (1 - 1/A(x)^(2*k-1)).

The programs for A249934, there is no canonical definition to state claims against.
-/

/-! ## A249934.P16228910049309916375

`A110656(∑[A168598(n)])`
-/

namespace A249934.P16228910049309916375
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168598 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110656 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A249934.P16228910049309916375

/-! ## A249934.P16817657216909416854

`A002266(or(7, A255397(n)))`
-/

namespace A249934.P16817657216909416854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002266 (Int.lor 7 (A255397 n)).toNat

end

end A249934.P16817657216909416854

/-! ## A249934.P11099760156112473031

`A008620(A184511(n)-n)`
-/

namespace A249934.P11099760156112473031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008620 (A184511 n - (n : ℤ)).toNat

end

end A249934.P11099760156112473031

/-!
# A249935: G.f. satisfies: A(x) = Sum_{n>=0} x^n * Sum_{k=0..n} x^k * {[x^k] A(x)^(2*n)}.

The programs for A249935, there is no canonical definition to state claims against.
-/

/-! ## A249935.P12916644377607435530

`A333753(n+1)+A333752(A002293(n))`
-/

namespace A249935.P12916644377607435530
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333753 (n + 1) + A333752 (A002293 n).toNat

end

end A249935.P12916644377607435530

/-! ## A249935.P18002162806973829654

`A370061(n+1)-A051903(A213507(n))`
-/

namespace A249935.P18002162806973829654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370061 (n + 1) - A051903 (A213507 n).toNat

end

end A249935.P18002162806973829654

/-! ## A249935.P182583594529330627

`A162235(A331846(2*n+1)+A000045(2*(n+1)))`
-/

namespace A249935.P182583594529330627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162235 (A331846 (2 * n + 1) + A000045 (2 * (n + 1))).toNat

end

end A249935.P182583594529330627

/-!
# A249937: G.f. satisfies: A(x) = Sum_{n>=0} x^n * Sum_{k=0..n} x^k * {[x^k] A(x)^(4*n)}.

The programs for A249937, there is no canonical definition to state claims against.
-/

/-! ## A249937.P11624130936962422414

`A264798(floor((n/2)²)*lt[0, ∑{p}[2*n, 4-#]])`
-/

namespace A249937.P11624130936962422414
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n), (4 - (p : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264798 (⌊((n : ℚ) / 2) ^ 2⌋ * (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n : ℤ)).toNat

end

end A249937.P11624130936962422414

/-! ## A249937.P365130244399942539

`A130353(C(A000096(n), floor(n/2)))`
-/

namespace A249937.P365130244399942539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130353 (Nat.choose (A000096 n).toNat ⌊(n : ℚ) / 2⌋.toNat)

end

end A249937.P365130244399942539

/-!
# A249938: E.g.f.: Sum_{n>=0} exp(n^2*x) / 2^(n+1).

The programs for A249938, the canonical program `A249938.P10057604904992564897` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A249938 has offset 0).

The definition of A249938 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A249938.P10057604904992564897

`A000670(2*n)`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A249938

/-- `A000670(2*n)` -/
def P10057604904992564897.Spec : Prop :=
  ∀ n, P10057604904992564897.a n = A249938 n

theorem P10057604904992564897.correct : P10057604904992564897.Spec := by
  intro n
  simp only [A249938]

end A249938

/-! ## A249938.P2027758245855446472

`ceil(A227044(n)/2)`
-/

namespace A249938.P2027758245855446472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A227044 n : ℚ) / 2⌉

end

end A249938.P2027758245855446472

namespace A249938

/-- `ceil(A227044(n)/2)` -/
def P2027758245855446472.Spec : Prop :=
  ∀ n, P2027758245855446472.a n = A249938 n

end A249938

/-! ## A249938.P4783366181863815807

`round(A249940(n)/4)`
-/

namespace A249938.P4783366181863815807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A249940 n : ℚ) / 4)

end

end A249938.P4783366181863815807

namespace A249938

/-- `round(A249940(n)/4)` -/
def P4783366181863815807.Spec : Prop :=
  ∀ n, P4783366181863815807.a n = A249938 n

end A249938

/-! ## A249938.P8002172947367299242

`A052875(2*n)+1`
-/

namespace A249938.P8002172947367299242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052875 (2 * n) + 1

end

end A249938.P8002172947367299242

namespace A249938

/-- `A052875(2*n)+1` -/
def P8002172947367299242.Spec : Prop :=
  ∀ n, P8002172947367299242.a n = A249938 n

/-- Found by the tactic `unfold_references`. -/
theorem P8002172947367299242.correct : P8002172947367299242.Spec := by
  intro n
  simp only [A249938, Nat.add_sub_cancel, A249938.P8002172947367299242.a, A249938.P10057604904992564897.a, A000670, A000670.P17492951284329218794.f1, A000670.P17492951284329218794.a, A052875, A052875.P13790807169799948261.a, A131689, A131689.P17350910327035141777.a, A000142, A000142.P3272619076580183195.a, A048993, A048993.P5967751111624356245.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A249938

/-! ## A249938.P16444908491689771635

`A076726(2*n)/2`
-/

namespace A249938.P16444908491689771635
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A076726 (2 * n) : ℚ) / 2

end

end A249938.P16444908491689771635

namespace A249938

/-- `A076726(2*n)/2` -/
def P16444908491689771635.Spec : Prop :=
  ∀ n, P16444908491689771635.a n = (A249938 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P16444908491689771635.correct : P16444908491689771635.Spec := by
  intro n
  simp only [A249938, Nat.add_sub_cancel, A249938.P16444908491689771635.a, A249938.P10057604904992564897.a, A000670, A000670.P17492951284329218794.f1, A000670.P17492951284329218794.a, A076726, A076726.P5480586448839911507.a, A131689, A131689.P17350910327035141777.a, A000142, A000142.P3272619076580183195.a, A048993, A048993.P5967751111624356245.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A249938

/-!
# A249939: Expansion of e.g.f. 1/(5 - 4*cosh(x)).

The programs for A249939, there is no canonical definition to state claims against.
-/

/-! ## A249939.P18074731650143570752

`A249940(n)/3`
-/

namespace A249939.P18074731650143570752
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A249940 n : ℚ) / 3

end

end A249939.P18074731650143570752

/-! ## A249939.P13479241819068890120

`ceil(A007047(2*n)/3)`
-/

namespace A249939.P13479241819068890120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A007047 (2 * n) : ℚ) / 3⌉

end

end A249939.P13479241819068890120

/-! ## A249939.P18277819383317198220

`(A076726(2*n)+A000629(2*n))/3`
-/

namespace A249939.P18277819383317198220
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A076726 (2 * n) + A000629 (2 * n) : ℚ) / 3

end

end A249939.P18277819383317198220

/-! ## A249939.P7586008157069320110

`A000670(2*n)+floor(A000670(2*n)/3)`
-/

namespace A249939.P7586008157069320110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000670 (2 * n) + ⌊(A000670 (2 * n) : ℚ) / 3⌋

end

end A249939.P7586008157069320110

/-! ## A249939.P12610130280280742187

`A000005(A001747(n+2))*A000670(2*n)/3`
-/

namespace A249939.P12610130280280742187
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000005 (A001747 (n + 2)).toNat * A000670 (2 * n) : ℚ) / 3

end

end A249939.P12610130280280742187

/-!
# A249940: E.g.f.: 1 + Sum_{n>=1} 2*exp(n^2*x) / 2^n.

The programs for A249940, there is no canonical definition to state claims against.
-/

/-! ## A249940.P12563721451204845814

`3*A249939(n)`
-/

namespace A249940.P12563721451204845814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A249939 n

end

end A249940.P12563721451204845814

/-! ## A249940.P14808427253919234041

`3*ceil(A007047(2*n)/3)`
-/

namespace A249940.P14808427253919234041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * ⌈(A007047 (2 * n) : ℚ) / 3⌉

end

end A249940.P14808427253919234041

/-! ## A249940.P1098201906680239331

`A249938(n)*A255176(n)`
-/

namespace A249940.P1098201906680239331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249938 n * A255176 n

end

end A249940.P1098201906680239331

/-! ## A249940.P3509026496876925340

`A227044(n)+A076726(2*n)`
-/

namespace A249940.P3509026496876925340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227044 n + A076726 (2 * n)

end

end A249940.P3509026496876925340

/-! ## A249940.P11892769175065693799

`A007047(2*n)+A000007(n)+1`
-/

namespace A249940.P11892769175065693799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007047 (2 * n) + (A000007 n + 1)

end

end A249940.P11892769175065693799

/-!
# A249941: E.g.f.: Sum_{n>=0} exp(n^3*x) / 2^(n+1).

The programs for A249941, the canonical program `A249941.P2042853783516491643` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A249941 has offset 0).

The definition of A249941 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A249941.P2042853783516491643

`A000670(3*n)`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A249941

/-- `A000670(3*n)` -/
def P2042853783516491643.Spec : Prop :=
  ∀ n, P2042853783516491643.a n = A249941 n

theorem P2042853783516491643.correct : P2042853783516491643.Spec := by
  intro n
  simp only [A249941]

end A249941

/-! ## A249941.P6230018737443730853

`A226513(9*∑[n])`
-/

namespace A249941.P6230018737443730853
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226513 (9 * (∑ j ∈ Finset.range (n + 1), f1 j))

end

end A249941.P6230018737443730853

namespace A249941

/-- `A226513(9*∑[n])` -/
def P6230018737443730853.Spec : Prop :=
  ∀ n, P6230018737443730853.a n = A249941 n

end A249941

/-! ## A249941.P3103027969117104517

`A052875(3*n)+1`
-/

namespace A249941.P3103027969117104517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052875 (3 * n) + 1

end

end A249941.P3103027969117104517

namespace A249941

/-- `A052875(3*n)+1` -/
def P3103027969117104517.Spec : Prop :=
  ∀ n, P3103027969117104517.a n = A249941 n

/-- Found by the tactic `unfold_references`. -/
theorem P3103027969117104517.correct : P3103027969117104517.Spec := by
  intro n
  simp only [A249941, Nat.add_sub_cancel, A249941.P3103027969117104517.a, A249941.P2042853783516491643.a, A000670, A000670.P17492951284329218794.f1, A000670.P17492951284329218794.a, A052875, A052875.P13790807169799948261.a, A131689, A131689.P17350910327035141777.a, A000142, A000142.P3272619076580183195.a, A048993, A048993.P5967751111624356245.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A249941

/-! ## A249941.P3060671799179618463

`A076726(3*n)/2`
-/

namespace A249941.P3060671799179618463
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A076726 (3 * n) : ℚ) / 2

end

end A249941.P3060671799179618463

namespace A249941

/-- `A076726(3*n)/2` -/
def P3060671799179618463.Spec : Prop :=
  ∀ n, P3060671799179618463.a n = (A249941 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P3060671799179618463.correct : P3060671799179618463.Spec := by
  intro n
  simp only [A249941, Nat.add_sub_cancel, A249941.P3060671799179618463.a, A249941.P2042853783516491643.a, A000670, A000670.P17492951284329218794.f1, A000670.P17492951284329218794.a, A076726, A076726.P5480586448839911507.a, A131689, A131689.P17350910327035141777.a, A000142, A000142.P3272619076580183195.a, A048993, A048993.P5967751111624356245.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A249941

/-! ## A249941.P4844867199198708539

`ceil(A000629(3*n)/2)`
-/

namespace A249941.P4844867199198708539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A000629 (3 * n) : ℚ) / 2⌉

end

end A249941.P4844867199198708539

namespace A249941

/-- `ceil(A000629(3*n)/2)` -/
def P4844867199198708539.Spec : Prop :=
  ∀ n, P4844867199198708539.a n = A249941 n

end A249941

/-!
# A249942: Ranks of single 1's in the Kolakoski sequence A000002.

The programs for A249942, the canonical program `A249942.P9237157470274512187` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A249942 has offset 1).

The definition of A249942 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5005 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A249942.P13699806279553956656

`∑[A249948(1+n)]+1`
-/

namespace A249942.P13699806279553956656
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249948 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A249942.P13699806279553956656

namespace A249942

/-- `∑[A249948(1+n)]+1` -/
def P13699806279553956656.Spec : Prop :=
  ∀ n, P13699806279553956656.a n = A249942 (n + 1)

end A249942

/-! ## A249942.P10053260847615796490

`A249948(n+1)+a(n-1)` with `a(0)=7`
-/

namespace A249942.P10053260847615796490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [7] fun n a =>
  A249948 (n + 1) + a (n - 1)

end

end A249942.P10053260847615796490

namespace A249942

/-- `A249948(n+1)+a(n-1)` -/
def P10053260847615796490.Spec : Prop :=
  ∀ n, P10053260847615796490.a n = A249942 (n + 1)

end A249942

/-! ## A249942.P9237157470274512187

`∩[A156242(n+1)+1, A156243(n+1)]`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A249942

/-- `∩[A156242(n+1)+1, A156243(n+1)]` -/
def P9237157470274512187.Spec : Prop :=
  ∀ n, (P9237157470274512187.a n : ℤ) = A249942 (n + 1)

theorem P9237157470274512187.correct : P9237157470274512187.Spec := by
  intro n
  simp only [A249942, Nat.add_sub_cancel]

end A249942

/-! ## A249942.P15686285337426272047

`∩[2*A022297(n+2)-n, A156243(n+1)]`
-/

namespace A249942.P15686285337426272047
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A022297 (n + 2) - (n : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156243 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A249942.P15686285337426272047

namespace A249942

/-- `∩[2*A022297(n+2)-n, A156243(n+1)]` -/
def P15686285337426272047.Spec : Prop :=
  ∀ n, (P15686285337426272047.a n : ℤ) = A249942 (n + 1)

end A249942

/-! ## A249942.P63796578506324856

`∩[2*A013947(n+2)-(n+2), A156243(n+1)]`
-/

namespace A249942.P63796578506324856
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A013947 (n + 2) - (n + 2 : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156243 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A249942.P63796578506324856

namespace A249942

/-- `∩[2*A013947(n+2)-(n+2), A156243(n+1)]` -/
def P63796578506324856.Spec : Prop :=
  ∀ n, (P63796578506324856.a n : ℤ) = A249942 (n + 1)

end A249942

/-! ## A249942.P6658229203037523627

`∩[2*A022297(n+2)-n, A156242(n+1)-A100429(n+1)]`
-/

namespace A249942.P6658229203037523627
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A022297 (n + 2) - (n : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156242 (n + 1) - A100429 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A249942.P6658229203037523627

namespace A249942

/-- `∩[2*A022297(n+2)-n, A156242(n+1)-A100429(n+1)]` -/
def P6658229203037523627.Spec : Prop :=
  ∀ n, (P6658229203037523627.a n : ℤ) = A249942 (n + 1)

end A249942

/-! ## A249942.P8642763177750220586

`∩[2*A013947(n+2)-(n+2), A156242(n+1)-A100429(n+1)]`
-/

namespace A249942.P8642763177750220586
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A013947 (n + 2) - (n + 2 : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156242 (n + 1) - A100429 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A249942.P8642763177750220586

namespace A249942

/-- `∩[2*A013947(n+2)-(n+2), A156242(n+1)-A100429(n+1)]` -/
def P8642763177750220586.Spec : Prop :=
  ∀ n, (P8642763177750220586.a n : ℤ) = A249942 (n + 1)

end A249942

/-! ## A249942.P7617301931307514718

`∩[2*A022297(n+2)-n, A013947(n+1)]`
-/

namespace A249942.P7617301931307514718
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A022297 (n + 2) - (n : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013947 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A249942.P7617301931307514718

namespace A249942

/-- `∩[2*A022297(n+2)-n, A013947(n+1)]` -/
def P7617301931307514718.Spec : Prop :=
  ∀ n, (P7617301931307514718.a n : ℤ) = A249942 (n + 1)

end A249942

/-! ## A249942.P16492661130795062287

`∩[2*A013947(n+2)-(n+2), A013947(n+1)]`
-/

namespace A249942.P16492661130795062287
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A013947 (n + 2) - (n + 2 : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013947 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A249942.P16492661130795062287

namespace A249942

/-- `∩[2*A013947(n+2)-(n+2), A013947(n+1)]` -/
def P16492661130795062287.Spec : Prop :=
  ∀ n, (P16492661130795062287.a n : ℤ) = A249942 (n + 1)

end A249942

/-! ## A249942.P16701701505667504714

`∩[A013948(n+1)+1, A025505(n+1)]`
-/

namespace A249942.P16701701505667504714
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013948 (n + 1) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025505 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A249942.P16701701505667504714

namespace A249942

/-- `∩[A013948(n+1)+1, A025505(n+1)]` -/
def P16701701505667504714.Spec : Prop :=
  ∀ n, (P16701701505667504714.a n : ℤ) = A249942 (n + 1)

end A249942

/-! ## A249942.P15446610686431509542

`∩[A013948(n+1)+1, A156243(n+1)]`
-/

namespace A249942.P15446610686431509542
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013948 (n + 1) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156243 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A249942.P15446610686431509542

namespace A249942

/-- `∩[A013948(n+1)+1, A156243(n+1)]` -/
def P15446610686431509542.Spec : Prop :=
  ∀ n, (P15446610686431509542.a n : ℤ) = A249942 (n + 1)

end A249942

/-! ## A249942.P10407767872630975329

`∩[A025505(n+2)+2, A025505(n+2)]`
-/

namespace A249942.P10407767872630975329
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025505 (n + 2) + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025505 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A249942.P10407767872630975329

namespace A249942

/-- `∩[A025505(n+2)+2, A025505(n+2)]` -/
def P10407767872630975329.Spec : Prop :=
  ∀ n, (P10407767872630975329.a n : ℤ) = A249942 (n + 1)

end A249942

/-! ## A249942.P2482339233874197768

`∩[A156243(n+1), A216345(n+2)]`
-/

namespace A249942.P2482339233874197768
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156243 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216345 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A249942.P2482339233874197768

namespace A249942

/-- `∩[A156243(n+1), A216345(n+2)]` -/
def P2482339233874197768.Spec : Prop :=
  ∀ n, (P2482339233874197768.a n : ℤ) = A249942 (n + 1)

end A249942

/-! ## A249942.P15058384564735930042

`record[A054353(n+5)/A088570(n+5)]`
-/

namespace A249942.P15058384564735930042
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A054353 (n + 5) : ℚ) / (A088570 (n + 5) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A249942.P15058384564735930042

namespace A249942

/-- `record[A054353(n+5)/A088570(n+5)]` -/
def P15058384564735930042.Spec : Prop :=
  ∀ n, P15058384564735930042.a n = (A249942 (n + 1) : ℚ)

end A249942

/-! ## A249942.P2581960985498243150

`record[A054353(2*n+5)/A078880(2*(n+2))]`
-/

namespace A249942.P2581960985498243150
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A054353 (2 * n + 5) : ℚ) / (A078880 (2 * (n + 2)) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A249942.P2581960985498243150

namespace A249942

/-- `record[A054353(2*n+5)/A078880(2*(n+2))]` -/
def P2581960985498243150.Spec : Prop :=
  ∀ n, P2581960985498243150.a n = (A249942 (n + 1) : ℚ)

end A249942

/-! ## A249942.P6156195314046009341

`record[A216345(2*n+5)/A006928(2*(n+2))]`
-/

namespace A249942.P6156195314046009341
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A216345 (2 * n + 5) : ℚ) / (A006928 (2 * (n + 2)) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A249942.P6156195314046009341

namespace A249942

/-- `record[A216345(2*n+5)/A006928(2*(n+2))]` -/
def P6156195314046009341.Spec : Prop :=
  ∀ n, P6156195314046009341.a n = (A249942 (n + 1) : ℚ)

end A249942

/-! ## A249942.P15838519639802347200

`record[A054353(2*n+5)/A000002(2*n+5)]`
-/

namespace A249942.P15838519639802347200
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A054353 (2 * n + 5) : ℚ) / (A000002 (2 * n + 5) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A249942.P15838519639802347200

namespace A249942

/-- `record[A054353(2*n+5)/A000002(2*n+5)]` -/
def P15838519639802347200.Spec : Prop :=
  ∀ n, P15838519639802347200.a n = (A249942 (n + 1) : ℚ)

end A249942

/-! ## A249942.P17382502542823473205

`record[A216345(2*n+5)/A088570(2*n+5)]`
-/

namespace A249942.P17382502542823473205
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A216345 (2 * n + 5) : ℚ) / (A088570 (2 * n + 5) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A249942.P17382502542823473205

namespace A249942

/-- `record[A216345(2*n+5)/A088570(2*n+5)]` -/
def P17382502542823473205.Spec : Prop :=
  ∀ n, P17382502542823473205.a n = (A249942 (n + 1) : ℚ)

end A249942

/-! ## A249942.P15093598982730917992

`record[gcd(A054353(2*n+5), A216345(2*n+5))]`
-/

namespace A249942.P15093598982730917992
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A054353 (2 * n + 5)) (A216345 (2 * n + 5))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A249942.P15093598982730917992

namespace A249942

/-- `record[gcd(A054353(2*n+5), A216345(2*n+5))]` -/
def P15093598982730917992.Spec : Prop :=
  ∀ n, (P15093598982730917992.a n : ℤ) = A249942 (n + 1)

end A249942

/-! ## A249942.P14567210947331495015

`eq[2, A000002(n+1)-A000120(a(n-1))]` with `a(0)=1`
-/

namespace A249942.P14567210947331495015
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f2 =>
  A000002 (n + 1) - A000120 (f2 (n - 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A249942.P14567210947331495015

namespace A249942

/-- `eq[2, A000002(n+1)-A000120(a(n-1))]` -/
def P14567210947331495015.Spec : Prop :=
  ∀ n, (P14567210947331495015.a n : ℤ) = A249942 (n + 1)

end A249942

/-!
# A249943: a(n) = smallest k such that the numbers 1..n appear among A098550(1), ..., A098550(k), or a(n) = 0 if there is no such k.

The programs for A249943, there is no canonical definition to state claims against.
-/

/-! ## A249943.P7133893789859316893

`fp[A251416(n+1)-1]+1`
-/

namespace A249943.P7133893789859316893
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A251416 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A249943.P7133893789859316893

/-! ## A249943.P17744357677842858920

`max(A098551(n+1), a(n-1))` with `a(0)=1`
-/

namespace A249943.P17744357677842858920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  max (A098551 (n + 1)) (a (n - 1))

end

end A249943.P17744357677842858920

/-! ## A249943.P15574198488513777255

`fp[fp[A098551(n+1)]]`
-/

namespace A249943.P15574198488513777255
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098551 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A249943.P15574198488513777255

/-!
# A249945: a(n) = n! + 3^n.

The programs for A249945, the canonical program `A249945.P16160618209850357982` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A249945 has offset 0).

The definition of A249945 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n!+3^n` (program `A249945.P16160618209850357982`, by `A249945.P16160618209850357982.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A249945.P13348085534610556956

`3^n+n!`
-/

namespace A249945.P13348085534610556956
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ n + Nat.factorial n

end

end A249945.P13348085534610556956

namespace A249945

/-- `3^n+n!` -/
def P13348085534610556956.Spec : Prop :=
  ∀ n, (P13348085534610556956.a n : ℤ) = A249945 n

/-- Found by the tactic `unfold_ring`. -/
theorem P13348085534610556956.correct : P13348085534610556956.Spec := by
  intro n
  simp only [A249945, Nat.add_sub_cancel, A249945.P13348085534610556956.a, A249945.P16160618209850357982.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A249945

/-! ## A249945.P16160618209850357982

`n!+3^n`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A249945

/-- `n!+3^n` -/
def P16160618209850357982.Spec : Prop :=
  ∀ n, (P16160618209850357982.a n : ℤ) = A249945 n

theorem P16160618209850357982.correct : P16160618209850357982.Spec := by
  intro n
  simp only [A249945]

end A249945

/-! ## A249945.P15048101321117356378

`A000142(n)+A000244(n)`
-/

namespace A249945.P15048101321117356378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 n + A000244 n

end

end A249945.P15048101321117356378

namespace A249945

/-- `A000142(n)+A000244(n)` -/
def P15048101321117356378.Spec : Prop :=
  ∀ n, P15048101321117356378.a n = A249945 n

/-- Found by the tactic `unfold_references`. -/
theorem P15048101321117356378.correct : P15048101321117356378.Spec := by
  intro n
  simp only [A249945, Nat.add_sub_cancel, A249945.P15048101321117356378.a, A249945.P16160618209850357982.a, A000142, A000142.P3272619076580183195.a, A000244, A000244.P17162167222172810417.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A249945

/-! ## A249945.P17371564219166932416

`3^n+A000142(n)`
-/

namespace A249945.P17371564219166932416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ n : ℤ) + A000142 n

end

end A249945.P17371564219166932416

namespace A249945

/-- `3^n+A000142(n)` -/
def P17371564219166932416.Spec : Prop :=
  ∀ n, P17371564219166932416.a n = A249945 n

/-- Found by the tactic `unfold_references`. -/
theorem P17371564219166932416.correct : P17371564219166932416.Spec := by
  intro n
  simp only [A249945, Nat.add_sub_cancel, A249945.P17371564219166932416.a, A249945.P16160618209850357982.a, A000142, A000142.P3272619076580183195.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A249945

/-! ## A249945.P3286239706027776599

`A024023(n)+n!+1`
-/

namespace A249945.P3286239706027776599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024023 n + (Nat.factorial n + 1 : ℤ)

end

end A249945.P3286239706027776599

namespace A249945

/-- `A024023(n)+n!+1` -/
def P3286239706027776599.Spec : Prop :=
  ∀ n, P3286239706027776599.a n = A249945 n

/-- Found by the tactic `unfold_references`. -/
theorem P3286239706027776599.correct : P3286239706027776599.Spec := by
  intro n
  simp only [A249945, Nat.add_sub_cancel, A249945.P3286239706027776599.a, A249945.P16160618209850357982.a, A024023, A024023.P3457506902639293536.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A249945

/-! ## A249945.P735192380139956862

`Δ[A003422(n)]+3^n`
-/

namespace A249945.P735192380139956862
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003422 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + (3 ^ n : ℤ)

end

end A249945.P735192380139956862

namespace A249945

/-- `Δ[A003422(n)]+3^n` -/
def P735192380139956862.Spec : Prop :=
  ∀ n, P735192380139956862.a n = A249945 n

end A249945

/-! ## A249945.P9202882070152944412

`A038507(n)+A024023(n)`
-/

namespace A249945.P9202882070152944412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038507 n + A024023 n

end

end A249945.P9202882070152944412

namespace A249945

/-- `A038507(n)+A024023(n)` -/
def P9202882070152944412.Spec : Prop :=
  ∀ n, P9202882070152944412.a n = A249945 n

/-- Found by the tactic `unfold_references`. -/
theorem P9202882070152944412.correct : P9202882070152944412.Spec := by
  intro n
  simp only [A249945, Nat.add_sub_cancel, A249945.P9202882070152944412.a, A249945.P16160618209850357982.a, A024023, A024023.P3457506902639293536.a, A038507, A038507.P6297172410669872132.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A249945

/-! ## A249945.P10952972709939859108

`record[A098361(n)+A098355(n)]`
-/

namespace A249945.P10952972709939859108
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098361 n + A098355 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A249945.P10952972709939859108

namespace A249945

/-- `record[A098361(n)+A098355(n)]` -/
def P10952972709939859108.Spec : Prop :=
  ∀ n, P10952972709939859108.a n = A249945 n

end A249945

/-! ## A249945.P18299720511985056050

`Δ[A124302(n+1)+A003422(n)]`
-/

namespace A249945.P18299720511985056050
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124302 (n + 1) + A003422 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A249945.P18299720511985056050

namespace A249945

/-- `Δ[A124302(n+1)+A003422(n)]` -/
def P18299720511985056050.Spec : Prop :=
  ∀ n, P18299720511985056050.a n = A249945 n

end A249945

/-!
# A249946: G.f.: Sum_{n>=0} x^n/(1-x)^(3*n) * Sum_{k=0..n} C(n,k)^2 * x^k.

The programs for A249946, there is no canonical definition to state claims against.
-/

/-! ## A249946.P2604920187697169741

`A187187(Δ[(1-2^n)²]+1)`
-/

namespace A249946.P2604920187697169741
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - (2 ^ n : ℤ)) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187187 (f1 (n + 1) - f1 n + 1).toNat

end

end A249946.P2604920187697169741

/-! ## A249946.P5230956555560390028

`A076885(A263582(n+1))`
-/

namespace A249946.P5230956555560390028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076885 (A263582 (n + 1)).toNat

end

end A249946.P5230956555560390028

/-!
# A249947: Number of available orbitals at increasing subshells in multi-electron atoms.

The programs for A249947, there is no canonical definition to state claims against.
-/

/-! ## A249947.P14231258338163536549

`filter[row(n)-col(n), #%2]`
-/

namespace A249947.P14231258338163536549
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => Int.tmod (f1 j) 2 = 1) n)

end

end A249947.P14231258338163536549

/-! ## A249947.P16254016196417208352

`filter[row(n)-col(n), gcd(2, #)]`
-/

namespace A249947.P16254016196417208352
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => Int.gcd 2 (f1 j) = 1) n)

end

end A249947.P16254016196417208352

/-! ## A249947.P13258399807054525945

`filter[row(n)-col(n), and(1, #)]`
-/

namespace A249947.P13258399807054525945
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => Int.land 1 (f1 j) = 1) n)

end

end A249947.P13258399807054525945

/-! ## A249947.P9963908925865579916

`filter[row(n)-col(n), -(-1)^#]`
-/

namespace A249947.P9963908925865579916
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => -((-1 : ℚ) ^ (f1 j : ℤ)) = 1) n)

end

end A249947.P9963908925865579916

/-! ## A249947.P15946555027990850247

`filter[row(n)-col(n)+1, val(#, 2)+1]`
-/

namespace A249947.P15946555027990850247
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => SequenceMachineLib.valuation (f1 j).toNat 2 + 1 = 1) n)

end

end A249947.P15946555027990850247

/-!
# A249948: Gaps between single 1's in the Kolakoski sequence A000002.

The programs for A249948, the canonical program `A249948.P1807570156630475926` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A249948 has offset 1).

The definition of A249948 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A249948.P1807570156630475926

`Δ[A249942(n)/a(A000038(n))]` with `a(0)=1`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A249948

/-- `Δ[A249942(n)/a(A000038(n))]` -/
def P1807570156630475926.Spec : Prop :=
  ∀ n, P1807570156630475926.a n = (A249948 (n + 1) : ℚ)

end A249948

/-! ## A249948.P15738423664566196069

`A249942(n+1)-A054353(eq[1, A088570(n+1)]+1)`
-/

namespace A249948.P15738423664566196069
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088570 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249942 (n + 1) - A054353 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A249948.P15738423664566196069

namespace A249948

/-- `A249942(n+1)-A054353(eq[1, A088570(n+1)]+1)` -/
def P15738423664566196069.Spec : Prop :=
  ∀ n, P15738423664566196069.a n = A249948 (n + 1)

end A249948

/-! ## A249948.P10684090836888888310

`A249942(n+1)-A074288(eq[1, A088570(n+1)]+1)`
-/

namespace A249948.P10684090836888888310
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088570 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249942 (n + 1) - A074288 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A249948.P10684090836888888310

namespace A249948

/-- `A249942(n+1)-A074288(eq[1, A088570(n+1)]+1)` -/
def P10684090836888888310.Spec : Prop :=
  ∀ n, P10684090836888888310.a n = A249948 (n + 1)

end A249948

/-! ## A249948.P6506114621228095790

`A249942(n+1)-A216345(eq[1, A088570(n+1)]+1)`
-/

namespace A249948.P6506114621228095790
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088570 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249942 (n + 1) - A216345 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A249948.P6506114621228095790

namespace A249948

/-- `A249942(n+1)-A216345(eq[1, A088570(n+1)]+1)` -/
def P6506114621228095790.Spec : Prop :=
  ∀ n, P6506114621228095790.a n = A249948 (n + 1)

end A249948

/-! ## A249948.P15107102389680687465

`A249942(n+1)-A054353(∩[2*n+1, A013947(n+1)])`
-/

namespace A249948.P15107102389680687465
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013947 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249942 (n + 1) - A054353 (SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n)

end

end A249948.P15107102389680687465

namespace A249948

/-- `A249942(n+1)-A054353(∩[2*n+1, A013947(n+1)])` -/
def P15107102389680687465.Spec : Prop :=
  ∀ n, P15107102389680687465.a n = A249948 (n + 1)

end A249948

/-! ## A249948.P15788483915797946594

`A249942(n+1)-A054353(eq[(-1)^n, A000002(n+1)]+1)`
-/

namespace A249948.P15788483915797946594
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000002 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249942 (n + 1) - A054353 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1)

end

end A249948.P15788483915797946594

namespace A249948

/-- `A249942(n+1)-A054353(eq[(-1)^n, A000002(n+1)]+1)` -/
def P15788483915797946594.Spec : Prop :=
  ∀ n, P15788483915797946594.a n = A249948 (n + 1)

end A249948

/-! ## A249948.P1121836895072750133

`A249942(n+1)-A054353(2*eq[1, A000002(2*n+1)]+1)`
-/

namespace A249948.P1121836895072750133
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000002 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249942 (n + 1) - A054353 (2 * SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A249948.P1121836895072750133

namespace A249948

/-- `A249942(n+1)-A054353(2*eq[1, A000002(2*n+1)]+1)` -/
def P1121836895072750133.Spec : Prop :=
  ∀ n, P1121836895072750133.a n = A249948 (n + 1)

end A249948

/-! ## A249948.P14168203596025895367

`Δ[∩[A156243(n+1), A216345(n+1)]]`
-/

namespace A249948.P14168203596025895367
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156243 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216345 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∧ ∃ j, f3 j = (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A249948.P14168203596025895367

namespace A249948

/-- `Δ[∩[A156243(n+1), A216345(n+1)]]` -/
def P14168203596025895367.Spec : Prop :=
  ∀ n, P14168203596025895367.a n = A249948 (n + 1)

end A249948

/-! ## A249948.P1852321415013193926

`Δ[A249942(n)^A000002(a(n-1))]` with `a(0)=1`
-/

namespace A249948.P1852321415013193926
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f1 =>
  (A249942 n : ℚ) ^ (A000002 (SequenceMachineLib.roundAway (f1 (n - 1))).toNat : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A249948.P1852321415013193926

namespace A249948

/-- `Δ[A249942(n)^A000002(a(n-1))]` -/
def P1852321415013193926.Spec : Prop :=
  ∀ n, P1852321415013193926.a n = (A249948 (n + 1) : ℚ)

end A249948

/-! ## A249948.P15273000284964903809

`Δ[A249942(n)/A000002(a(n-1)+3)]` with `a(0)=1`
-/

namespace A249948.P15273000284964903809
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f1 =>
  (A249942 n : ℚ) / (A000002 (SequenceMachineLib.roundAway (f1 (n - 1) + 3)).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A249948.P15273000284964903809

namespace A249948

/-- `Δ[A249942(n)/A000002(a(n-1)+3)]` -/
def P15273000284964903809.Spec : Prop :=
  ∀ n, P15273000284964903809.a n = (A249948 (n + 1) : ℚ)

end A249948

/-! ## A249948.P170470051748080716

`Δ[eq[A049705(n+1), A123594(n+1)]]`
-/

namespace A249948.P170470051748080716
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049705 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123594 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A249948.P170470051748080716

namespace A249948

/-- `Δ[eq[A049705(n+1), A123594(n+1)]]` -/
def P170470051748080716.Spec : Prop :=
  ∀ n, P170470051748080716.a n = A249948 (n + 1)

end A249948

/-! ## A249948.P4177962149536780207

`Δ[lt[A249093(n+2), A123594(n+2)]]`
-/

namespace A249948.P4177962149536780207
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249093 (n + 2)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123594 (n + 2)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A249948.P4177962149536780207

namespace A249948

/-- `Δ[lt[A249093(n+2), A123594(n+2)]]` -/
def P4177962149536780207.Spec : Prop :=
  ∀ n, P4177962149536780207.a n = A249948 (n + 1)

end A249948

/-! ## A249948.P14231579233455564011

`Δ[lt[A249094(n+2), A123594(n+2)]]`
-/

namespace A249948.P14231579233455564011
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249094 (n + 2)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123594 (n + 2)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A249948.P14231579233455564011

namespace A249948

/-- `Δ[lt[A249094(n+2), A123594(n+2)]]` -/
def P14231579233455564011.Spec : Prop :=
  ∀ n, P14231579233455564011.a n = A249948 (n + 1)

end A249948

/-!
# A249949: Number of generations between each single 1 in the Kolakoski sequence A000002 and its nearest double 1 ancestor.

The programs for A249949, there is no canonical definition to state claims against.
-/

/-! ## A249949.P259760430079428391

`A276949(A075162(n+1))`
-/

namespace A249949.P259760430079428391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276949 (A075162 (n + 1)).toNat

end

end A249949.P259760430079428391

/-! ## A249949.P1797397102116781151

`A076259(record[A020639(A283733(n))])`
-/

namespace A249949.P1797397102116781151
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A283733 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076259 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A249949.P1797397102116781151

/-! ## A249949.P12171999905715801886

`A057550(n)%A074274(A001611(n))`
-/

namespace A249949.P12171999905715801886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A057550 n) (A074274 (A001611 n).toNat)

end

end A249949.P12171999905715801886

/-! ## A249949.P5622109254580700408

`gcd(A057550(n), A101248(A054352(n)))`
-/

namespace A249949.P5622109254580700408
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A057550 n) (A101248 (A054352 n).toNat)

end

end A249949.P5622109254580700408

/-! ## A249949.P5003878742035027019

`A211270(A085192(n)%A109802(3*n+2))`
-/

namespace A249949.P5003878742035027019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211270 (Int.tmod (A085192 n) (A109802 (3 * n + 2))).toNat

end

end A249949.P5003878742035027019

/-!
# A249950: Numerator of the harmonic mean of the first n cubes.

The programs for A249950, there is no canonical definition to state claims against.
-/

/-! ## A249950.P11154048005009701186

`(1+n)*A007409(1+n)`
-/

namespace A249950.P11154048005009701186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) * A007409 (1 + n)

end

end A249950.P11154048005009701186

/-! ## A249950.P17256571896155803303

`(n+1)/A007409(n+1)^(-1)`
-/

namespace A249950.P17256571896155803303
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A007409 (n + 1) : ℚ) ^ (-1 : ℤ)

end

end A249950.P17256571896155803303

/-! ## A249950.P2616271376200778275

`(n+1)*A002805(n+1)*A068589(n+1)`
-/

namespace A249950.P2616271376200778275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (A002805 (n + 1) * A068589 (n + 1))

end

end A249950.P2616271376200778275

/-! ## A249950.P44449624929790832

`A068589(n+1)*A213999(A034856(n+1))*(n+1)`
-/

namespace A249950.P44449624929790832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068589 (n + 1) * A213999 (A034856 (n + 1)).toNat * (n + 1 : ℤ)

end

end A249950.P44449624929790832

/-! ## A249950.P11826006427456254246

`((n+1)*A002805(A242474(n+1)))²*A002944(n+1)`
-/

namespace A249950.P11826006427456254246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℤ) * A002805 (A242474 (n + 1)).toNat) ^ 2 * A002944 (n + 1)

end

end A249950.P11826006427456254246

/-!
# A249952: Rank of first single 1 in A000002 such that A249949 takes the value n.

The programs for A249952, there is no canonical definition to state claims against.
-/

/-! ## A249952.P16544415664542628309

`xor(A214269(2*n+3)+A005843(n), A374962(3*n+4))`
-/

namespace A249952.P16544415664542628309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A214269 (2 * n + 3) + A005843 n) (A374962 (3 * n + 4))

end

end A249952.P16544415664542628309

/-!
# A249954: Number of length n+5 0..2 arrays with no six consecutive terms having the maximum of any two terms equal to the minimum of the remaining four terms.

The programs for A249954, there is no canonical definition to state claims against.
-/

/-! ## A249954.P14878974006726513879

`A249960(∑[n+2])`
-/

namespace A249954.P14878974006726513879
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249960 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A249954.P14878974006726513879

/-! ## A249954.P6194802842864997662

`record[A249960(A000096(A126759(n)))]`
-/

namespace A249954.P6194802842864997662
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249960 (A000096 (A126759 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A249954.P6194802842864997662

/-! ## A249954.P2160126692707486723

`record[A249960(A000096(A193739(n)))]`
-/

namespace A249954.P2160126692707486723
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249960 (A000096 (A193739 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A249954.P2160126692707486723

/-! ## A249954.P2782854284413057227

`record[A249960(A000096(A000188(n+1)))]`
-/

namespace A249954.P2782854284413057227
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249960 (A000096 (A000188 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A249954.P2782854284413057227

/-! ## A249954.P7959551861511351

`record[A249960(A000096(A003602(n+1)))]`
-/

namespace A249954.P7959551861511351
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249960 (A000096 (A003602 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A249954.P7959551861511351

/-!
# A249955: Number of length n+5 0..3 arrays with no six consecutive terms having the maximum of any two terms equal to the minimum of the remaining four terms.

The programs for A249955, there is no canonical definition to state claims against.
-/

/-! ## A249955.P398564640785391629

`A249960(∑[n+3]+1)`
-/

namespace A249955.P398564640785391629
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249960 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A249955.P398564640785391629

/-!
# A249956: Number of length n+5 0..4 arrays with no six consecutive terms having the maximum of any two terms equal to the minimum of the remaining four terms.

The programs for A249956, there is no canonical definition to state claims against.
-/

/-! ## A249956.P15079324792678195377

`A249960(A027379(n+2))`
-/

namespace A249956.P15079324792678195377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249960 (A027379 (n + 2)).toNat

end

end A249956.P15079324792678195377

/-!
# A249957: Number of length n+5 0..5 arrays with no six consecutive terms having the maximum of any two terms equal to the minimum of the remaining four terms.

The programs for A249957, there is no canonical definition to state claims against.
-/

/-! ## A249957.P14591456832038347752

`A249960(∑[n+5]+6)`
-/

namespace A249957.P14591456832038347752
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249960 (∑ j ∈ Finset.range (n + 1), f1 j + 6)

end

end A249957.P14591456832038347752

/-!
# A249958: Number of length n+5 0..6 arrays with no six consecutive terms having the maximum of any two terms equal to the minimum of the remaining four terms.

The programs for A249958, there is no canonical definition to state claims against.
-/

/-! ## A249958.P16568950669874676972

`A249960(A052905(n+3))`
-/

namespace A249958.P16568950669874676972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249960 (A052905 (n + 3)).toNat

end

end A249958.P16568950669874676972

/-!
# A249959: Number of length n+5 0..7 arrays with no six consecutive terms having the maximum of any two terms equal to the minimum of the remaining four terms.

The programs for A249959, there is no canonical definition to state claims against.
-/

/-! ## A249959.P8284940420145571404

`A249960(A055999(n+4))`
-/

namespace A249959.P8284940420145571404
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249960 (A055999 (n + 4)).toNat

end

end A249959.P8284940420145571404

/-!
# A249961: Number of length 1+5 0..n arrays with no six consecutive terms having the maximum of any two terms equal to the minimum of the remaining four terms.

The programs for A249961, the canonical program `A249961.P15568809874548241448` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A249961 has offset 1).

The definition of A249961 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A249961.P14003879248918838469

`ogf((15+180x+330x^2+180x^3+15x^4)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`
-/

namespace A249961.P14003879248918838469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [15, 180, 330, 180, 15] [1, -7, 21, -35, 35, -21, 7, -1] n

end

end A249961.P14003879248918838469

namespace A249961

/-- `ogf((15+180x+330x^2+180x^3+15x^4)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P14003879248918838469.Spec : Prop :=
  ∀ n, P14003879248918838469.a n = A249961 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P14003879248918838469.correct : P14003879248918838469.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A249961, Nat.add_sub_cancel, A249961.P14003879248918838469.a, A249961.P15568809874548241448.f2, A249961.P15568809874548241448.f1, A249961.P15568809874548241448.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 7) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      try simp only [Finset.sum_range_succ]
      try push_cast
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A249961

/-! ## A249961.P15568809874548241448

`3*5*∑[∑[(n+1)^4+n^4]]`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A249961

/-- `3*5*∑[∑[(n+1)^4+n^4]]` -/
def P15568809874548241448.Spec : Prop :=
  ∀ n, (P15568809874548241448.a n : ℤ) = A249961 (n + 1)

theorem P15568809874548241448.correct : P15568809874548241448.Spec := by
  intro n
  simp only [A249961, Nat.add_sub_cancel]

end A249961

/-! ## A249961.P17417289254783052444

`∑[∑[15*A008514(n)]]`
-/

namespace A249961.P17417289254783052444
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  15 * A008514 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A249961.P17417289254783052444

namespace A249961

/-- `∑[∑[15*A008514(n)]]` -/
def P17417289254783052444.Spec : Prop :=
  ∀ n, P17417289254783052444.a n = A249961 (n + 1)

end A249961

/-! ## A249961.P1113256569544174063

`∑[15*A061803(n+1)]`
-/

namespace A249961.P1113256569544174063
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  15 * A061803 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A249961.P1113256569544174063

namespace A249961

/-- `∑[15*A061803(n+1)]` -/
def P1113256569544174063.Spec : Prop :=
  ∀ n, P1113256569544174063.a n = A249961 (n + 1)

end A249961

/-! ## A249961.P11369158054128043046

`(n+2)^6-A250082(n+1)`
-/

namespace A249961.P11369158054128043046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 2) ^ 6 : ℤ) - A250082 (n + 1)

end

end A249961.P11369158054128043046

namespace A249961

/-- `(n+2)^6-A250082(n+1)` -/
def P11369158054128043046.Spec : Prop :=
  ∀ n, P11369158054128043046.a n = A249961 (n + 1)

end A249961

/-! ## A249961.P10694922563085390296

`A000217(n+1)*A008514(n+1)-A002378(n+1)`
-/

namespace A249961.P10694922563085390296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (n + 1) * A008514 (n + 1) - A002378 (n + 1)

end

end A249961.P10694922563085390296

namespace A249961

/-- `A000217(n+1)*A008514(n+1)-A002378(n+1)` -/
def P10694922563085390296.Spec : Prop :=
  ∀ n, P10694922563085390296.a n = A249961 (n + 1)

end A249961

/-! ## A249961.P3125507764867798486

`A046092(∑[n+1])*A046092(n+1)-∑[n+1]`
-/

namespace A249961.P3125507764867798486
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046092 (∑ j ∈ Finset.range (n + 1), f1 j) * A046092 (n + 1) - ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

end

end A249961.P3125507764867798486

namespace A249961

/-- `A046092(∑[n+1])*A046092(n+1)-∑[n+1]` -/
def P3125507764867798486.Spec : Prop :=
  ∀ n, P3125507764867798486.a n = A249961 (n + 1)

end A249961

/-! ## A249961.P1049582077491550422

`A213502(A002378(n+1))-A002378(n+1)`
-/

namespace A249961.P1049582077491550422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213502 (A002378 (n + 1)).toNat - A002378 (n + 1)

end

end A249961.P1049582077491550422

namespace A249961

/-- `A213502(A002378(n+1))-A002378(n+1)` -/
def P1049582077491550422.Spec : Prop :=
  ∀ n, P1049582077491550422.a n = A249961 (n + 1)

end A249961

/-!
# A249962: Number of length 2+5 0..n arrays with no six consecutive terms having the maximum of any two terms equal to the minimum of the remaining four terms.

The programs for A249962, there is no canonical definition to state claims against.
-/

/-! ## A249962.P15346639975106563624

`A249960(∑[n+1]+2)`
-/

namespace A249962.P15346639975106563624
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249960 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A249962.P15346639975106563624

/-!
# A249963: Number of length 3+5 0..n arrays with no six consecutive terms having the maximum of any two terms equal to the minimum of the remaining four terms.

The programs for A249963, there is no canonical definition to state claims against.
-/

/-! ## A249963.P8948468468124597995

`A249960(∑[n+2]+4)`
-/

namespace A249963.P8948468468124597995
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249960 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A249963.P8948468468124597995

/-!
# A249964: Number of length 4+5 0..n arrays with no six consecutive terms having the maximum of any two terms equal to the minimum of the remaining four terms.

The programs for A249964, there is no canonical definition to state claims against.
-/

/-! ## A249964.P17642891844311313731

`A249960(A052905(n)+9)`
-/

namespace A249964.P17642891844311313731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249960 (A052905 n + 9).toNat

end

end A249964.P17642891844311313731

/-!
# A249965: Number of length 5+5 0..n arrays with no six consecutive terms having the maximum of any two terms equal to the minimum of the remaining four terms.

The programs for A249965, there is no canonical definition to state claims against.
-/

/-! ## A249965.P17842741603206533781

`A249960(A077169(n+5))`
-/

namespace A249965.P17842741603206533781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249960 (A077169 (n + 5)).toNat

end

end A249965.P17842741603206533781

/-!
# A249966: Number of length 6+5 0..n arrays with no six consecutive terms having the maximum of any two terms equal to the minimum of the remaining four terms.

The programs for A249966, there is no canonical definition to state claims against.
-/

/-! ## A249966.P17358407526768115234

`A249960(Δ[A264443(n)]+10)`
-/

namespace A249966.P17358407526768115234
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249960 (f1 (n + 1) - f1 n + 10).toNat

end

end A249966.P17358407526768115234

/-!
# A249967: Number of length 7+5 0..n arrays with no six consecutive terms having the maximum of any two terms equal to the minimum of the remaining four terms.

The programs for A249967, there is no canonical definition to state claims against.
-/

/-! ## A249967.P4209017126132608563

`A249960(eq[11, A066657(n)])`
-/

namespace A249967.P4209017126132608563
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  11

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066657 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249960 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A249967.P4209017126132608563

/-!
# A249973: Positive integers A when the positive roots of r^2 = Ar + B are listed in increasing order.

The programs for A249973, there is no canonical definition to state claims against.
-/

/-! ## A249973.P9032667050773259053

`gcd(record[A166493(n)], A060130(n))`
-/

namespace A249973.P9032667050773259053
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166493 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) (A060130 n)

end

end A249973.P9032667050773259053

/-! ## A249973.P17969618847731824756

`gcd(A001222(A061602(5*n+2)), A060130(4*n+2))`
-/

namespace A249973.P17969618847731824756
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A001222 (A061602 (5 * n + 2)).toNat) (A060130 (4 * n + 2))

end

end A249973.P17969618847731824756

/-! ## A249973.P8016506770608115155

`A290257(A059885(n+1))`
-/

namespace A249973.P8016506770608115155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290257 (A059885 (n + 1)).toNat

end

end A249973.P8016506770608115155

/-! ## A249973.P13646599025820925670

`A001221(A283139(n)+3)`
-/

namespace A249973.P13646599025820925670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A283139 n + 3).toNat

end

end A249973.P13646599025820925670

/-! ## A249973.P2279047249027814624

`A124765(A285774(n+3)+A117925(n+4))`
-/

namespace A249973.P2279047249027814624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124765 (A285774 (n + 3) + A117925 (n + 4)).toNat

end

end A249973.P2279047249027814624

/-!
# A249975: Number of length n+1 0..2*1 arrays with the sum of the absolute values of adjacent differences equal to n*1.

The programs for A249975, there is no canonical definition to state claims against.
-/

/-! ## A249975.P3904327603695169771

`A249982(∑[n+1])`
-/

namespace A249975.P3904327603695169771
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249982 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A249975.P3904327603695169771

/-! ## A249975.P11071593195629300823

`record[A249982(A000217(A109785(n)))]`
-/

namespace A249975.P11071593195629300823
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249982 (A000217 (A109785 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A249975.P11071593195629300823

/-! ## A249975.P2307573886794181863

`record[A249982(A000217(A134478(n)))]`
-/

namespace A249975.P2307573886794181863
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249982 (A000217 (A134478 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A249975.P2307573886794181863

/-! ## A249975.P6057143216009608963

`record[A249982(A000217(A263111(n)))]`
-/

namespace A249975.P6057143216009608963
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249982 (A000217 (A263111 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A249975.P6057143216009608963

/-! ## A249975.P17628815010139934068

`record[A249982(A000217(A344180(n)))]`
-/

namespace A249975.P17628815010139934068
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249982 (A000217 (A344180 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A249975.P17628815010139934068

/-! ## A249975.P4734313457339128054

`record[A249982(A000217(A032742(n+1)))]`
-/

namespace A249975.P4734313457339128054
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249982 (A000217 (A032742 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A249975.P4734313457339128054

/-! ## A249975.P2444812333856913338

`record[A249982(A000217(A103391(n+1)))]`
-/

namespace A249975.P2444812333856913338
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249982 (A000217 (A103391 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A249975.P2444812333856913338

/-! ## A249975.P6866684196118959689

`record[A249982(A000217(A237448(n+1)))]`
-/

namespace A249975.P6866684196118959689
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249982 (A000217 (A237448 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A249975.P6866684196118959689

/-! ## A249975.P221435529787807787

`record[(2-A004736(n+1))*A249982(n+1)]`
-/

namespace A249975.P221435529787807787
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - A004736 (n + 1)) * A249982 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A249975.P221435529787807787

/-! ## A249975.P16526946984709734162

`record[(2-A054531(n+1))*A249982(n+1)]`
-/

namespace A249975.P16526946984709734162
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - A054531 (n + 1)) * A249982 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A249975.P16526946984709734162

/-!
# A249976: Number of length n+1 0..2*2 arrays with the sum of the absolute values of adjacent differences equal to n*2.

The programs for A249976, there is no canonical definition to state claims against.
-/

/-! ## A249976.P15693819252613428978

`A249982(∑[n+2])`
-/

namespace A249976.P15693819252613428978
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249982 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A249976.P15693819252613428978

/-! ## A249976.P7815794954386296760

`record[A249982(A000096(A109785(n)))]`
-/

namespace A249976.P7815794954386296760
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249982 (A000096 (A109785 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A249976.P7815794954386296760

/-! ## A249976.P8013781412442260427

`record[A249982(A000096(A344180(n)))]`
-/

namespace A249976.P8013781412442260427
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249982 (A000096 (A344180 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A249976.P8013781412442260427

/-! ## A249976.P13693485412636027143

`record[A249982(A000096(A003963(n+1)))]`
-/

namespace A249976.P13693485412636027143
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249982 (A000096 (A003963 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A249976.P13693485412636027143

/-! ## A249976.P18195046747350204967

`record[A249982(A000096(A004736(n+1)))]`
-/

namespace A249976.P18195046747350204967
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249982 (A000096 (A004736 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A249976.P18195046747350204967

/-! ## A249976.P5349857399034487403

`record[A249982(A000096(A054531(n+1)))]`
-/

namespace A249976.P5349857399034487403
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249982 (A000096 (A054531 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A249976.P5349857399034487403

/-! ## A249976.P11047859901331581825

`record[A249982(A000096(A237448(n+1)))]`
-/

namespace A249976.P11047859901331581825
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249982 (A000096 (A237448 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A249976.P11047859901331581825

/-!
# A249977: Number of length n+1 0..2*3 arrays with the sum of the absolute values of adjacent differences equal to n*3.

The programs for A249977, there is no canonical definition to state claims against.
-/

/-! ## A249977.P13472584972289631007

`A249982(∑[n+3]+1)`
-/

namespace A249977.P13472584972289631007
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249982 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A249977.P13472584972289631007

/-!
# A249978: Number of length n+1 0..2 X 4 arrays with the sum of the absolute values of adjacent differences equal to n*4.

The programs for A249978, there is no canonical definition to state claims against.
-/

/-! ## A249978.P2767341671383409123

`A249982(A027379(n+2))`
-/

namespace A249978.P2767341671383409123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249982 (A027379 (n + 2)).toNat

end

end A249978.P2767341671383409123

/-! ## A249978.P16268312754077748773

`record[A249982(A027379(A008612(n)))]`
-/

namespace A249978.P16268312754077748773
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249982 (A027379 (A008612 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A249978.P16268312754077748773

/-! ## A249978.P13939319629896268732

`record[A249982(A027379(A028242(n)))]`
-/

namespace A249978.P13939319629896268732
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249982 (A027379 (A028242 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A249978.P13939319629896268732

/-!
# A249979: Number of length n+1 0..2*5 arrays with the sum of the absolute values of adjacent differences equal to n*5.

The programs for A249979, there is no canonical definition to state claims against.
-/

/-! ## A249979.P18366381051137280293

`A249982(∑[6+abs(n-1)]+4)`
-/

namespace A249979.P18366381051137280293
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 + |(n : ℤ) - 1|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249982 (∑ j ∈ Finset.range (n + 1), f1 j + 4).toNat

end

end A249979.P18366381051137280293

/-! ## A249979.P9730121838783414885

`record[A249982(A056115(col(n))+11)]`
-/

namespace A249979.P9730121838783414885
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249982 (A056115 (SequenceMachineLib.triCol n) + 11).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A249979.P9730121838783414885

/-!
# A249980: Number of length n+1 0..2*6 arrays with the sum of the absolute values of adjacent differences equal to n*6.

The programs for A249980, there is no canonical definition to state claims against.
-/

/-! ## A249980.P6152840025216088011

`A249982(A052905(3+n))`
-/

namespace A249980.P6152840025216088011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249982 (A052905 (3 + n)).toNat

end

end A249980.P6152840025216088011

/-!
# A249981: Number of length n+1 0..2*7 arrays with the sum of the absolute values of adjacent differences equal to n*7.

The programs for A249981, there is no canonical definition to state claims against.
-/

/-! ## A249981.P18146396512873566277

`A249982(A055999(n+4))`
-/

namespace A249981.P18146396512873566277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249982 (A055999 (n + 4)).toNat

end

end A249981.P18146396512873566277

/-!
# A249983: Number of length 3+1 0..2*n arrays with the sum of the absolute values of adjacent differences equal to 3*n.

The programs for A249983, the canonical program `A249983.P1572406553100611782` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A249983 has offset 1).

The definition of A249983 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A249983.P1572406553100611782

`ogf((20+48x+12x^2+2x^3)/(1-2x-x^2+4x^3-x^4-2x^5+x^6))`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A249983

/-- `ogf((20+48x+12x^2+2x^3)/(1-2x-x^2+4x^3-x^4-2x^5+x^6))` -/
def P1572406553100611782.Spec : Prop :=
  ∀ n, P1572406553100611782.a n = A249983 (n + 1)

theorem P1572406553100611782.correct : P1572406553100611782.Spec := by
  intro n
  simp only [A249983, Nat.add_sub_cancel]

end A249983

/-! ## A249983.P15227593778296999424

`A249982(∑[n+2]+4)`
-/

namespace A249983.P15227593778296999424
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249982 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A249983.P15227593778296999424

namespace A249983

/-- `A249982(∑[n+2]+4)` -/
def P15227593778296999424.Spec : Prop :=
  ∀ n, P15227593778296999424.a n = A249983 (n + 1)

end A249983

/-!
# A249984: Number of length 4+1 0..2*n arrays with the sum of the absolute values of adjacent differences equal to 4*n.

The programs for A249984, the canonical program `A249984.P5239846844430612843` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A249984 has offset 1).

The definition of A249984 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A249984.P4149165712455189377

`ogf((64+64x-38x^2+20x^3+2x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A249984.P4149165712455189377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [64, 64, -38, 20, 2] [1, -5, 10, -10, 5, -1] n

end

end A249984.P4149165712455189377

namespace A249984

/-- `ogf((64+64x-38x^2+20x^3+2x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P4149165712455189377.Spec : Prop :=
  ∀ n, P4149165712455189377.a n = A249984 (n + 1)

end A249984

/-! ## A249984.P5239846844430612843

`14/3*(n+1)^4+56/3*(n+1)^3+121/3*(n+1)²-5/3*(n+1)+2`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A249984

/-- `14/3*(n+1)^4+56/3*(n+1)^3+121/3*(n+1)²-5/3*(n+1)+2` -/
def P5239846844430612843.Spec : Prop :=
  ∀ n, P5239846844430612843.a n = (A249984 (n + 1) : ℚ)

end A249984

/-! ## A249984.P15533516533026064634

`A249982(A052905(n)+9)`
-/

namespace A249984.P15533516533026064634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249982 (A052905 n + 9).toNat

end

end A249984.P15533516533026064634

namespace A249984

/-- `A249982(A052905(n)+9)` -/
def P15533516533026064634.Spec : Prop :=
  ∀ n, P15533516533026064634.a n = A249984 (n + 1)

end A249984

/-!
# A249985: Number of length 5+1 0..2*n arrays with the sum of the absolute values of adjacent differences equal to 5*n.

The programs for A249985, there is no canonical definition to state claims against.
-/

/-! ## A249985.P8600498246061491426

`A249982(A167499(n+3))`
-/

namespace A249985.P8600498246061491426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249982 (A167499 (n + 3)).toNat

end

end A249985.P8600498246061491426

/-!
# A249986: Number of length 6+1 0..2*n arrays with the sum of the absolute values of adjacent differences equal to 6*n.

The programs for A249986, there is no canonical definition to state claims against.
-/

/-! ## A249986.P4438786910997851350

`A249982(A167499(n+4)+1)`
-/

namespace A249986.P4438786910997851350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249982 (A167499 (n + 4) + 1).toNat

end

end A249986.P4438786910997851350

/-!
# A249987: Number of length 7+1 0..2*n arrays with the sum of the absolute values of adjacent differences equal to 7*n.

The programs for A249987, there is no canonical definition to state claims against.
-/

/-! ## A249987.P16184840806483715329

`A249982(A167499(n+5)+2)`
-/

namespace A249987.P16184840806483715329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249982 (A167499 (n + 5) + 2).toNat

end

end A249987.P16184840806483715329

/-!
# A249988: Integer part of sine of n degrees multiplied by 1000.

The programs for A249988, there is no canonical definition to state claims against.
-/

/-! ## A249988.P6778890726266395501

`A127321(A007588(n))+16*n`
-/

namespace A249988.P6778890726266395501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127321 (A007588 n).toNat + (16 * n : ℤ)

end

end A249988.P6778890726266395501

/-! ## A249988.P5872749276604696834

`A008599(n)+A004216(A119108(n+1))`
-/

namespace A249988.P5872749276604696834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008599 n + A004216 (A119108 (n + 1)).toNat

end

end A249988.P5872749276604696834

/-! ## A249988.P6078805278058414236

`A004216(ceil(17^(n/3)))+17*n`
-/

namespace A249988.P6078805278058414236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004216 ⌈(17 : ℝ) ^ ((n : ℚ) / 3 : ℝ)⌉.toNat + (17 * n : ℤ)

end

end A249988.P6078805278058414236

/-! ## A249988.P17586631918215750825

`A057355(29*A004904(n+1))`
-/

namespace A249988.P17586631918215750825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057355 (29 * A004904 (n + 1)).toNat

end

end A249988.P17586631918215750825

/-!
# A249990: Start with the natural numbers, reverse the order in each pair, skip one pair, reverse the order in each triple, skip one triple, and so on.

The programs for A249990, there is no canonical definition to state claims against.
-/

/-! ## A249990.P12624662858413822739

`A277679(2+n)-1`
-/

namespace A249990.P12624662858413822739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277679 (2 + n) - 1

end

end A249990.P12624662858413822739

/-! ## A249990.P4295915504071804931

`xor(-1, -A277679(n+2))`
-/

namespace A249990.P4295915504071804931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (-1) (-A277679 (n + 2))

end

end A249990.P4295915504071804931

/-! ## A249990.P4022299350703725973

`∑[-Δ[-A277679(1+n)]]`
-/

namespace A249990.P4022299350703725973
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A277679 (1 + n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A249990.P4022299350703725973

/-! ## A249990.P6290516375553629016

`∑[Δ[A277679(1+n)]%A017497(n)]`
-/

namespace A249990.P6290516375553629016
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277679 (1 + n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f2 (n + 1) - f2 n) (A017497 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A249990.P6290516375553629016

/-! ## A249990.P2298257389048024643

`fo[A277680(n+1)-2]`
-/

namespace A249990.P2298257389048024643
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277680 (n + 1) - 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A249990.P2298257389048024643

/-! ## A249990.P3339271132082118340

`fo[A252448(n+1)-1]+1`
-/

namespace A249990.P3339271132082118340
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252448 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A249990.P3339271132082118340

/-! ## A249990.P11327662214741918110

`A023443(A277679(n+2))`
-/

namespace A249990.P11327662214741918110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A277679 (n + 2)).toNat

end

end A249990.P11327662214741918110

/-! ## A249990.P4036934363795005817

`A025581(C(A277679(n+2), 2))`
-/

namespace A249990.P4036934363795005817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 (Nat.choose (A277679 (n + 2)).toNat 2)

end

end A249990.P4036934363795005817

/-!
# A249991: Start with the natural numbers, reverse the order in each pair, skip one number, reverse the order in each triple, skip one number, and so on.

The programs for A249991, there is no canonical definition to state claims against.
-/

/-! ## A249991.P9063821777931778737

`∑[A057031(1+n)]`
-/

namespace A249991.P9063821777931778737
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057031 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A249991.P9063821777931778737

/-! ## A249991.P13842130938588947113

`A057030(2+n)-1`
-/

namespace A249991.P13842130938588947113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057030 (2 + n) - 1

end

end A249991.P13842130938588947113

/-! ## A249991.P12851183822403054223

`A007062(n+3)-2`
-/

namespace A249991.P12851183822403054223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007062 (n + 3) - 2

end

end A249991.P12851183822403054223

/-! ## A249991.P175598206019170628

`∑[abs(Δ[A007062(n+2)])]`
-/

namespace A249991.P175598206019170628
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007062 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A249991.P175598206019170628

/-! ## A249991.P499243655584430357

`∑[A000027(Δ[A007062(n+2)])]`
-/

namespace A249991.P499243655584430357
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007062 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A249991.P499243655584430357

/-! ## A249991.P1316865676622965243

`∑[Δ[A007062(n+2)]%A000032(n+2)]`
-/

namespace A249991.P1316865676622965243
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007062 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f2 (n + 1) - f2 n) (A000032 (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A249991.P1316865676622965243

/-! ## A249991.P566508712116214013

`A023443(A057030(n+2))`
-/

namespace A249991.P566508712116214013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A057030 (n + 2)).toNat

end

end A249991.P566508712116214013

/-!
# A249992: Expansion of 1/((1+x)*(1+2*x)*(1-3*x)).

The programs for A249992, the canonical program `A249992.P4391758213108865951` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A249992 has offset 0).

The definition of A249992 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-7x^2-6x^3))` (program `A249992.P4391758213108865951`, by `A249992.P4391758213108865951.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A249992.P4391758213108865951

`ogf(1/(1-7x^2-6x^3))`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A249992

/-- `ogf(1/(1-7x^2-6x^3))` -/
def P4391758213108865951.Spec : Prop :=
  ∀ n, P4391758213108865951.a n = A249992 n

theorem P4391758213108865951.correct : P4391758213108865951.Spec := by
  intro n
  simp only [A249992]

end A249992

/-! ## A249992.P12845505170044942546

`7*a(n-2)+6*a(n-3)` with `a(0)=1, a(1)=0, a(2)=7`
-/

namespace A249992.P12845505170044942546
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 7] fun n a =>
  7 * a (n - 2) + 6 * a (n - 3)

end

end A249992.P12845505170044942546

namespace A249992

/-- `7*a(n-2)+6*a(n-3)` -/
def P12845505170044942546.Spec : Prop :=
  ∀ n, (P12845505170044942546.a n : ℤ) = A249992 n

/-- Found by the tactic `generating_function`. -/
theorem P12845505170044942546.correct : P12845505170044942546.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A249992, Nat.add_sub_cancel, A249992.P12845505170044942546.a, A249992.P4391758213108865951.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A249992

/-! ## A249992.P2356014915895826706

`9/20*3^n+4/5*(-2)^n-1/4*(-1)^n`
-/

namespace A249992.P2356014915895826706
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (9 : ℚ) / 20 * (3 ^ n : ℚ) + (4 : ℚ) / 5 * ((-2) ^ n : ℚ) - (1 : ℚ) / 4 * ((-1) ^ n : ℚ)

end

end A249992.P2356014915895826706

namespace A249992

/-- `9/20*3^n+4/5*(-2)^n-1/4*(-1)^n` -/
def P2356014915895826706.Spec : Prop :=
  ∀ n, P2356014915895826706.a n = (A249992 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P2356014915895826706.correct : P2356014915895826706.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A249992, Nat.add_sub_cancel, A249992.P2356014915895826706.a, A249992.P4391758213108865951.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A249992

/-! ## A249992.P2525052079373479289

`abs(∑[A091005(n+2)])`
-/

namespace A249992.P2525052079373479289
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091005 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j|

end

end A249992.P2525052079373479289

namespace A249992

/-- `abs(∑[A091005(n+2)])` -/
def P2525052079373479289.Spec : Prop :=
  ∀ n, P2525052079373479289.a n = A249992 n

end A249992

/-! ## A249992.P8527305191067416257

`A015441(n+1)-a(n-1)` with `a(0)=1`
-/

namespace A249992.P8527305191067416257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A015441 (n + 1) - a (n - 1)

end

end A249992.P8527305191067416257

namespace A249992

/-- `A015441(n+1)-a(n-1)` -/
def P8527305191067416257.Spec : Prop :=
  ∀ n, P8527305191067416257.a n = A249992 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8527305191067416257.correct : P8527305191067416257.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A249992] [A249992.P8527305191067416257.a, A249992.P4391758213108865951.a] [A015441, A015441.P2265288869096009654.a]

end A249992

/-! ## A249992.P12098105027259496497

`abs(∑[∑[A091004(n+1)]])`
-/

namespace A249992.P12098105027259496497
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091004 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j|

end

end A249992.P12098105027259496497

namespace A249992

/-- `abs(∑[∑[A091004(n+1)]])` -/
def P12098105027259496497.Spec : Prop :=
  ∀ n, P12098105027259496497.a n = A249992 n

end A249992

/-!
# A249993: Expansion of 1/((1+x)*(1+2*x)*(1-4*x)).

The programs for A249993, the canonical program `A249993.P14487882113328572272` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A249993 has offset 0).

The definition of A249993 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-x-10x^2-8x^3))` (program `A249993.P14487882113328572272`, by `A249993.P14487882113328572272.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A249993.P14487882113328572272

`ogf(1/(1-x-10x^2-8x^3))`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A249993

/-- `ogf(1/(1-x-10x^2-8x^3))` -/
def P14487882113328572272.Spec : Prop :=
  ∀ n, P14487882113328572272.a n = A249993 n

theorem P14487882113328572272.correct : P14487882113328572272.Spec := by
  intro n
  simp only [A249993]

end A249993

/-! ## A249993.P5372362285523738775

`a(n-1)+10*a(n-2)+8*a(n-3)` with `a(0)=1, a(1)=1, a(2)=11`
-/

namespace A249993.P5372362285523738775
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 11] fun n a =>
  a (n - 1) + 10 * a (n - 2) + 8 * a (n - 3)

end

end A249993.P5372362285523738775

namespace A249993

/-- `a(n-1)+10*a(n-2)+8*a(n-3)` -/
def P5372362285523738775.Spec : Prop :=
  ∀ n, (P5372362285523738775.a n : ℤ) = A249993 n

/-- Found by the tactic `generating_function`. -/
theorem P5372362285523738775.correct : P5372362285523738775.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A249993, Nat.add_sub_cancel, A249993.P5372362285523738775.a, A249993.P14487882113328572272.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A249993

/-! ## A249993.P10379849292517397718

`(2^(2*n+3)+(-1)^n*(5*2^(n+1)-3))/15`
-/

namespace A249993.P10379849292517397718
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 ^ (2 * n + 3) : ℤ) + (-1) ^ n * ((5 * 2 ^ (n + 1) : ℤ) - 3) : ℚ) / 15

end

end A249993.P10379849292517397718

namespace A249993

/-- `(2^(2*n+3)+(-1)^n*(5*2^(n+1)-3))/15` -/
def P10379849292517397718.Spec : Prop :=
  ∀ n, P10379849292517397718.a n = (A249993 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P10379849292517397718.correct : P10379849292517397718.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A249993, Nat.add_sub_cancel, A249993.P10379849292517397718.a, A249993.P14487882113328572272.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A249993

/-! ## A249993.P1222151434047145613

`A110953(n)-a(n-1)` with `a(0)=1`
-/

namespace A249993.P1222151434047145613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A110953 n - a (n - 1)

end

end A249993.P1222151434047145613

namespace A249993

/-- `A110953(n)-a(n-1)` -/
def P1222151434047145613.Spec : Prop :=
  ∀ n, P1222151434047145613.a n = A249993 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1222151434047145613.correct : P1222151434047145613.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A249993] [A249993.P1222151434047145613.a, A249993.P14487882113328572272.a] [A110953, A110953.P7812547546989050084.a]

end A249993

/-! ## A249993.P1142469074566555918

`abs(∑[2^n*A077925(n)])`
-/

namespace A249993.P1142469074566555918
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A077925 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j|

end

end A249993.P1142469074566555918

namespace A249993

/-- `abs(∑[2^n*A077925(n)])` -/
def P1142469074566555918.Spec : Prop :=
  ∀ n, P1142469074566555918.a n = A249993 n

end A249993

/-! ## A249993.P1487177798791425654

`∑[A003665(n)-a(n-1)]` with `a(0)=1`
-/

namespace A249993.P1487177798791425654
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A003665 n - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A249993.P1487177798791425654

namespace A249993

/-- `∑[A003665(n)-a(n-1)]` -/
def P1487177798791425654.Spec : Prop :=
  ∀ n, P1487177798791425654.a n = A249993 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1487177798791425654.correct : P1487177798791425654.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A249993] [A249993.P1487177798791425654.f1, A249993.P1487177798791425654.a, A249993.P14487882113328572272.a] [A003665, A003665.P2110433556491732309.a]

end A249993

/-! ## A249993.P5037852341945123610

`A003683(n+1)-a(n-1)` with `a(0)=1`
-/

namespace A249993.P5037852341945123610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A003683 (n + 1) - a (n - 1)

end

end A249993.P5037852341945123610

namespace A249993

/-- `A003683(n+1)-a(n-1)` -/
def P5037852341945123610.Spec : Prop :=
  ∀ n, P5037852341945123610.a n = A249993 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5037852341945123610.correct : P5037852341945123610.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A249993] [A249993.P5037852341945123610.a, A249993.P14487882113328572272.a] [A003683, A003683.P2129763581421799269.a]

end A249993

/-! ## A249993.P667793478699572333

`A117616(n)+A077925(n)`
-/

namespace A249993.P667793478699572333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117616 n + A077925 n

end

end A249993.P667793478699572333

namespace A249993

/-- `A117616(n)+A077925(n)` -/
def P667793478699572333.Spec : Prop :=
  ∀ n, P667793478699572333.a n = A249993 n

/-- Found by the tactic `common_recurrence`. -/
theorem P667793478699572333.correct : P667793478699572333.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A249993, Nat.add_sub_cancel, A249993.P667793478699572333.a, A249993.P14487882113328572272.a, A077925, A077925.P10800266129172453191.a, A117616, A117616.P2459962589629549018.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -1, -10, -8] [1, 1, -2] [1, 0, -13, -16, 12, 16] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, 1, -2] [1, -1, -10, -8] [1, 0, -13, -16, 12, 16] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A249993

/-! ## A249993.P2455858793127201206

`A117616(n)+A117576(2*n)`
-/

namespace A249993.P2455858793127201206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117616 n + A117576 (2 * n)

end

end A249993.P2455858793127201206

namespace A249993

/-- `A117616(n)+A117576(2*n)` -/
def P2455858793127201206.Spec : Prop :=
  ∀ n, P2455858793127201206.a n = A249993 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2455858793127201206.correct : P2455858793127201206.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A249993] [A249993.P2455858793127201206.a, A249993.P14487882113328572272.a] [A117576, A117576.P15788069879778431007.a, A117616, A117616.P2459962589629549018.a]

end A249993

/-! ## A249993.P7065227265250923589

`A037576(n+1)-A279260(n)`
-/

namespace A249993.P7065227265250923589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037576 (n + 1) - A279260 n

end

end A249993.P7065227265250923589

namespace A249993

/-- `A037576(n+1)-A279260(n)` -/
def P7065227265250923589.Spec : Prop :=
  ∀ n, P7065227265250923589.a n = A249993 n

end A249993

/-! ## A249993.P9662970028496637528

`A255490(2*n+3)%Δ[A255471(n+1)]`
-/

namespace A249993.P9662970028496637528
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255471 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A255490 (2 * n + 3)) (f1 (n + 1) - f1 n)

end

end A249993.P9662970028496637528

namespace A249993

/-- `A255490(2*n+3)%Δ[A255471(n+1)]` -/
def P9662970028496637528.Spec : Prop :=
  ∀ n, P9662970028496637528.a n = A249993 n

end A249993

/-!
# A249994: Expansion of 1/((1-2*x)*(1+3*x)*(1-4*x)).

The programs for A249994, the canonical program `A249994.P11226273220697675733` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A249994 has offset 0).

The definition of A249994 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-3x-10x^2+24x^3))` (program `A249994.P11226273220697675733`, by `A249994.P11226273220697675733.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A249994.P11226273220697675733

`ogf(1/(1-3x-10x^2+24x^3))`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A249994

/-- `ogf(1/(1-3x-10x^2+24x^3))` -/
def P11226273220697675733.Spec : Prop :=
  ∀ n, P11226273220697675733.a n = A249994 n

theorem P11226273220697675733.correct : P11226273220697675733.Spec := by
  intro n
  simp only [A249994]

end A249994

/-! ## A249994.P16017921583295858351

`3*a(n-1)+10*a(n-2)-24*a(n-3)` with `a(0)=1, a(1)=3, a(2)=19`
-/

namespace A249994.P16017921583295858351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 19] fun n a =>
  3 * a (n - 1) + 10 * a (n - 2) - 24 * a (n - 3)

end

end A249994.P16017921583295858351

namespace A249994

/-- `3*a(n-1)+10*a(n-2)-24*a(n-3)` -/
def P16017921583295858351.Spec : Prop :=
  ∀ n, P16017921583295858351.a n = A249994 n

/-- Found by the tactic `generating_function`. -/
theorem P16017921583295858351.correct : P16017921583295858351.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A249994, Nat.add_sub_cancel, A249994.P16017921583295858351.a, A249994.P11226273220697675733.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A249994

/-! ## A249994.P7161944490604655967

`(5*2^(2*n+3)-7*2^(n+1)+(-1)^n*3^(n+2))/35`
-/

namespace A249994.P7161944490604655967
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((5 * 2 ^ (2 * n + 3) : ℤ) - (7 * 2 ^ (n + 1) : ℤ) + (-1) ^ n * (3 ^ (n + 2) : ℤ) : ℚ) / 35

end

end A249994.P7161944490604655967

namespace A249994

/-- `(5*2^(2*n+3)-7*2^(n+1)+(-1)^n*3^(n+2))/35` -/
def P7161944490604655967.Spec : Prop :=
  ∀ n, P7161944490604655967.a n = (A249994 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P7161944490604655967.correct : P7161944490604655967.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A249994, Nat.add_sub_cancel, A249994.P7161944490604655967.a, A249994.P11226273220697675733.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A249994

/-! ## A249994.P15718269594094344891

`A053404(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A249994.P15718269594094344891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A053404 n + 2 * a (n - 1)

end

end A249994.P15718269594094344891

namespace A249994

/-- `A053404(n)+2*a(n-1)` -/
def P15718269594094344891.Spec : Prop :=
  ∀ n, P15718269594094344891.a n = A249994 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15718269594094344891.correct : P15718269594094344891.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A249994] [A249994.P15718269594094344891.a, A249994.P11226273220697675733.a] [A053404, A053404.P16423225031199862519.a]

end A249994

/-! ## A249994.P12715937738783015252

`A171476(n)-3*a(n-1)` with `a(0)=1`
-/

namespace A249994.P12715937738783015252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A171476 n - 3 * a (n - 1)

end

end A249994.P12715937738783015252

namespace A249994

/-- `A171476(n)-3*a(n-1)` -/
def P12715937738783015252.Spec : Prop :=
  ∀ n, P12715937738783015252.a n = A249994 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12715937738783015252.correct : P12715937738783015252.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A249994] [A249994.P12715937738783015252.a, A249994.P11226273220697675733.a] [A171476, A171476.P12288369302507439789.a]

end A249994

/-! ## A249994.P16992995639664241865

`∑[A010036(n)-3*a(n-1)]` with `a(0)=1`
-/

namespace A249994.P16992995639664241865
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A010036 n - 3 * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A249994.P16992995639664241865

namespace A249994

/-- `∑[A010036(n)-3*a(n-1)]` -/
def P16992995639664241865.Spec : Prop :=
  ∀ n, P16992995639664241865.a n = A249994 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16992995639664241865.correct : P16992995639664241865.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A249994] [A249994.P16992995639664241865.f1, A249994.P16992995639664241865.a, A249994.P11226273220697675733.a] [A010036, A010036.P12538248890259366078.a]

end A249994

/-! ## A249994.P2483837485448183751

`A006516(n+1)-3*a(n-1)` with `a(0)=1`
-/

namespace A249994.P2483837485448183751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A006516 (n + 1) - 3 * a (n - 1)

end

end A249994.P2483837485448183751

namespace A249994

/-- `A006516(n+1)-3*a(n-1)` -/
def P2483837485448183751.Spec : Prop :=
  ∀ n, P2483837485448183751.a n = A249994 n

end A249994

/-! ## A249994.P11560136107162400341

`A122746(2*n)-3*a(n-1)` with `a(0)=1`
-/

namespace A249994.P11560136107162400341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A122746 (2 * n) - 3 * a (n - 1)

end

end A249994.P11560136107162400341

namespace A249994

/-- `A122746(2*n)-3*a(n-1)` -/
def P11560136107162400341.Spec : Prop :=
  ∀ n, P11560136107162400341.a n = A249994 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11560136107162400341.correct : P11560136107162400341.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A249994] [A249994.P11560136107162400341.a, A249994.P11226273220697675733.a] [A122746, A122746.P12132296288740603717.a]

end A249994

/-!
# A249995: Expansion of 1/((1+2*x)*(1-3*x)*(1-4*x)).

The programs for A249995, the canonical program `A249995.P12399448772844435424` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A249995 has offset 0).

The definition of A249995 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-5x-2x^2+24x^3))` (program `A249995.P12399448772844435424`, by `A249995.P12399448772844435424.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A249995.P12399448772844435424

`ogf(1/(1-5x-2x^2+24x^3))`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A249995

/-- `ogf(1/(1-5x-2x^2+24x^3))` -/
def P12399448772844435424.Spec : Prop :=
  ∀ n, P12399448772844435424.a n = A249995 n

theorem P12399448772844435424.correct : P12399448772844435424.Spec := by
  intro n
  simp only [A249995]

end A249995

/-! ## A249995.P11307572053670373038

`5*a(n-1)+2*a(n-2)-24*a(n-3)` with `a(0)=1, a(1)=5, a(2)=27`
-/

namespace A249995.P11307572053670373038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 5, 27] fun n a =>
  5 * a (n - 1) + 2 * a (n - 2) - 24 * a (n - 3)

end

end A249995.P11307572053670373038

namespace A249995

/-- `5*a(n-1)+2*a(n-2)-24*a(n-3)` -/
def P11307572053670373038.Spec : Prop :=
  ∀ n, P11307572053670373038.a n = A249995 n

/-- Found by the tactic `generating_function`. -/
theorem P11307572053670373038.correct : P11307572053670373038.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A249995, Nat.add_sub_cancel, A249995.P11307572053670373038.a, A249995.P12399448772844435424.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A249995

/-! ## A249995.P6108058140901099364

`((-1)^n*2^(n+1)+5*2^(2*n+3)-3^(n+3))/15`
-/

namespace A249995.P6108058140901099364
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((-1) ^ n * (2 ^ (n + 1) : ℤ) + (5 * 2 ^ (2 * n + 3) : ℤ) - (3 ^ (n + 3) : ℤ) : ℚ) / 15

end

end A249995.P6108058140901099364

namespace A249995

/-- `((-1)^n*2^(n+1)+5*2^(2*n+3)-3^(n+3))/15` -/
def P6108058140901099364.Spec : Prop :=
  ∀ n, P6108058140901099364.a n = (A249995 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P6108058140901099364.correct : P6108058140901099364.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A249995, Nat.add_sub_cancel, A249995.P6108058140901099364.a, A249995.P12399448772844435424.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A249995

/-! ## A249995.P9260262074029507154

`A005061(n+1)-a(n-1)-a(n-1)` with `a(0)=1`
-/

namespace A249995.P9260262074029507154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A005061 (n + 1) - a (n - 1) - a (n - 1)

end

end A249995.P9260262074029507154

namespace A249995

/-- `A005061(n+1)-a(n-1)-a(n-1)` -/
def P9260262074029507154.Spec : Prop :=
  ∀ n, P9260262074029507154.a n = A249995 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9260262074029507154.correct : P9260262074029507154.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A249995] [A249995.P9260262074029507154.a, A249995.P12399448772844435424.a] [A005061, A005061.P16496871994776631977.a]

end A249995

/-! ## A249995.P7488455161491037659

`∑[A085350(n)-A015441(n)]`
-/

namespace A249995.P7488455161491037659
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085350 n - A015441 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A249995.P7488455161491037659

namespace A249995

/-- `∑[A085350(n)-A015441(n)]` -/
def P7488455161491037659.Spec : Prop :=
  ∀ n, P7488455161491037659.a n = A249995 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7488455161491037659.correct : P7488455161491037659.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A249995] [A249995.P7488455161491037659.f1, A249995.P7488455161491037659.a, A249995.P12399448772844435424.a] [A015441, A015441.P2265288869096009654.a, A085350, A085350.P14273173048243709078.a]

end A249995

/-! ## A249995.P18344663491669503542

`∑[A085350(n)]-A091002(n+1)`
-/

namespace A249995.P18344663491669503542
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085350 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A091002 (n + 1)

end

end A249995.P18344663491669503542

namespace A249995

/-- `∑[A085350(n)]-A091002(n+1)` -/
def P18344663491669503542.Spec : Prop :=
  ∀ n, P18344663491669503542.a n = A249995 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18344663491669503542.correct : P18344663491669503542.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A249995] [A249995.P18344663491669503542.f1, A249995.P18344663491669503542.a, A249995.P12399448772844435424.a] [A085350, A085350.P14273173048243709078.a, A091002, A091002.P8193252226754690831.a]

end A249995

/-! ## A249995.P17242190507847081356

`A003683(n+2)-abs(A091005(n+3))`
-/

namespace A249995.P17242190507847081356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003683 (n + 2) - |A091005 (n + 3)|

end

end A249995.P17242190507847081356

namespace A249995

/-- `A003683(n+2)-abs(A091005(n+3))` -/
def P17242190507847081356.Spec : Prop :=
  ∀ n, P17242190507847081356.a n = A249995 n

end A249995

/-! ## A249995.P13200953978765357045

`∑[A003665(n+1)-A102901(n+1)]`
-/

namespace A249995.P13200953978765357045
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003665 (n + 1) - A102901 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A249995.P13200953978765357045

namespace A249995

/-- `∑[A003665(n+1)-A102901(n+1)]` -/
def P13200953978765357045.Spec : Prop :=
  ∀ n, P13200953978765357045.a n = A249995 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13200953978765357045.correct : P13200953978765357045.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A249995] [A249995.P13200953978765357045.f1, A249995.P13200953978765357045.a, A249995.P12399448772844435424.a] [A003665, A003665.P2110433556491732309.a, A102901, A102901.P7368539146466770005.a]

end A249995

/-! ## A249995.P17028242693820679919

`Δ[A084175(n+1)]-A015441(n+2)`
-/

namespace A249995.P17028242693820679919
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084175 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A015441 (n + 2)

end

end A249995.P17028242693820679919

namespace A249995

/-- `Δ[A084175(n+1)]-A015441(n+2)` -/
def P17028242693820679919.Spec : Prop :=
  ∀ n, P17028242693820679919.a n = A249995 n

end A249995

/-! ## A249995.P410919272444886320

`A003683(n+2)-Δ[A091002(n+2)]`
-/

namespace A249995.P410919272444886320
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091002 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003683 (n + 2) - (f1 (n + 1) - f1 n)

end

end A249995.P410919272444886320

namespace A249995

/-- `A003683(n+2)-Δ[A091002(n+2)]` -/
def P410919272444886320.Spec : Prop :=
  ∀ n, P410919272444886320.a n = A249995 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P410919272444886320.correct : P410919272444886320.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A249995] [A249995.P410919272444886320.f1, A249995.P410919272444886320.a, A249995.P12399448772844435424.a] [A003683, A003683.P2129763581421799269.a, A091002, A091002.P8193252226754690831.a]

end A249995

/-!
# A249996: Expansion of 1/((1+2*x)*(1+3*x)*(1-4*x)).

The programs for A249996, the canonical program `A249996.P2765517203297981140` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A249996 has offset 0).

The definition of A249996 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1+x-14x^2-24x^3))` (program `A249996.P2765517203297981140`, by `A249996.P2765517203297981140.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A249996.P2765517203297981140

`ogf(1/(1+x-14x^2-24x^3))`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A249996

/-- `ogf(1/(1+x-14x^2-24x^3))` -/
def P2765517203297981140.Spec : Prop :=
  ∀ n, P2765517203297981140.a n = A249996 n

theorem P2765517203297981140.correct : P2765517203297981140.Spec := by
  intro n
  simp only [A249996]

end A249996

/-! ## A249996.P4295262461818215957

`(2^(2*n+3)+(-1)^n*(3^(n+3)-7*2^(n+1)))/21`
-/

namespace A249996.P4295262461818215957
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 ^ (2 * n + 3) : ℤ) + (-1) ^ n * ((3 ^ (n + 3) : ℤ) - (7 * 2 ^ (n + 1) : ℤ)) : ℚ) / 21

end

end A249996.P4295262461818215957

namespace A249996

/-- `(2^(2*n+3)+(-1)^n*(3^(n+3)-7*2^(n+1)))/21` -/
def P4295262461818215957.Spec : Prop :=
  ∀ n, P4295262461818215957.a n = (A249996 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P4295262461818215957.correct : P4295262461818215957.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A249996, Nat.add_sub_cancel, A249996.P4295262461818215957.a, A249996.P2765517203297981140.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A249996

/-! ## A249996.P3528468394797323155

`A053404(n)-2*a(n-1)` with `a(0)=1`
-/

namespace A249996.P3528468394797323155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A053404 n - 2 * a (n - 1)

end

end A249996.P3528468394797323155

namespace A249996

/-- `A053404(n)-2*a(n-1)` -/
def P3528468394797323155.Spec : Prop :=
  ∀ n, P3528468394797323155.a n = A249996 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3528468394797323155.correct : P3528468394797323155.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A249996] [A249996.P3528468394797323155.a, A249996.P2765517203297981140.a] [A053404, A053404.P16423225031199862519.a]

end A249996

/-! ## A249996.P8470335287943026204

`∑[A003665(n)-3*a(n-1)]` with `a(0)=1`
-/

namespace A249996.P8470335287943026204
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A003665 n - 3 * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A249996.P8470335287943026204

namespace A249996

/-- `∑[A003665(n)-3*a(n-1)]` -/
def P8470335287943026204.Spec : Prop :=
  ∀ n, P8470335287943026204.a n = A249996 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8470335287943026204.correct : P8470335287943026204.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A249996] [A249996.P8470335287943026204.f1, A249996.P8470335287943026204.a, A249996.P2765517203297981140.a] [A003665, A003665.P2110433556491732309.a]

end A249996

/-! ## A249996.P13518906376569376162

`A003683(n+1)-3*a(n-1)` with `a(0)=1`
-/

namespace A249996.P13518906376569376162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A003683 (n + 1) - 3 * a (n - 1)

end

end A249996.P13518906376569376162

namespace A249996

/-- `A003683(n+1)-3*a(n-1)` -/
def P13518906376569376162.Spec : Prop :=
  ∀ n, P13518906376569376162.a n = A249996 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13518906376569376162.correct : P13518906376569376162.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A249996] [A249996.P13518906376569376162.a, A249996.P2765517203297981140.a] [A003683, A003683.P2129763581421799269.a]

end A249996

/-! ## A249996.P729366800673048430

`2*A249998(n)-A249993(n)`
-/

namespace A249996.P729366800673048430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A249998 n - A249993 n

end

end A249996.P729366800673048430

namespace A249996

/-- `2*A249998(n)-A249993(n)` -/
def P729366800673048430.Spec : Prop :=
  ∀ n, P729366800673048430.a n = A249996 n

/-- Found by the tactic `common_recurrence`. -/
theorem P729366800673048430.correct : P729366800673048430.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A249996, Nat.add_sub_cancel, A249996.P729366800673048430.a, A249996.P2765517203297981140.a, A249993, A249993.P14487882113328572272.a, A249998, A249998.P17494752924901124324.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, 1, -14, -24] [1, -1, -10, -8] [1, 0, -25, -28, 156, 352, 192] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, 0, -13, -12] [1, 0, -12, -16] [1, 0, -25, -28, 156, 352, 192] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -1, -10, -8] [1, 1, -14, -24] [1, 0, -25, -28, 156, 352, 192] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A249996

/-! ## A249996.P8944737977278437530

`A003683(n+2)-A053404(n+1)`
-/

namespace A249996.P8944737977278437530
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003683 (n + 2) - A053404 (n + 1)

end

end A249996.P8944737977278437530

namespace A249996

/-- `A003683(n+2)-A053404(n+1)` -/
def P8944737977278437530.Spec : Prop :=
  ∀ n, P8944737977278437530.a n = A249996 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8944737977278437530.correct : P8944737977278437530.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A249996] [A249996.P8944737977278437530.a, A249996.P2765517203297981140.a] [A003683, A003683.P2129763581421799269.a, A053404, A053404.P16423225031199862519.a]

end A249996

/-!
# A249997: Expansion of 1/((1-x)*(1+3*x)*(1-4*x)).

The programs for A249997, the canonical program `A249997.P8686770932550459574` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A249997 has offset 0).

The definition of A249997 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-2x-11x^2+12x^3))` (program `A249997.P8686770932550459574`, by `A249997.P8686770932550459574.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A249997.P8686770932550459574

`ogf(1/(1-2x-11x^2+12x^3))`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A249997

/-- `ogf(1/(1-2x-11x^2+12x^3))` -/
def P8686770932550459574.Spec : Prop :=
  ∀ n, P8686770932550459574.a n = A249997 n

theorem P8686770932550459574.correct : P8686770932550459574.Spec := by
  intro n
  simp only [A249997]

end A249997

/-! ## A249997.P15980951898763694969

`(-1)^n*3^(n+2)/28+4^(n+2)/21-1/12`
-/

namespace A249997.P15980951898763694969
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((-1) ^ n * (3 ^ (n + 2) : ℤ) : ℚ) / 28 + (4 ^ (n + 2) : ℚ) / 21 - (1 : ℚ) / 12

end

end A249997.P15980951898763694969

namespace A249997

/-- `(-1)^n*3^(n+2)/28+4^(n+2)/21-1/12` -/
def P15980951898763694969.Spec : Prop :=
  ∀ n, P15980951898763694969.a n = (A249997 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P15980951898763694969.correct : P15980951898763694969.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A249997, Nat.add_sub_cancel, A249997.P15980951898763694969.a, A249997.P8686770932550459574.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A249997

/-! ## A249997.P17635835262282902322

`∑[4^n-3*a(n-1)]` with `a(0)=1`
-/

namespace A249997.P17635835262282902322
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  (4 ^ n : ℤ) - 3 * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A249997.P17635835262282902322

namespace A249997

/-- `∑[4^n-3*a(n-1)]` -/
def P17635835262282902322.Spec : Prop :=
  ∀ n, P17635835262282902322.a n = A249997 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17635835262282902322.correct : P17635835262282902322.Spec := by
  sequence_tactic Tactics.keepers_merged [A249997] [A249997.P17635835262282902322.f1, A249997.P17635835262282902322.a, A249997.P8686770932550459574.a] []

end A249997

/-! ## A249997.P884323345028319810

`∑[4^n-lcm(3, a(n-1))]` with `a(0)=1`
-/

namespace A249997.P884323345028319810
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  (4 ^ n : ℤ) - (Int.lcm 3 (f1 (n - 1)) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A249997.P884323345028319810

namespace A249997

/-- `∑[4^n-lcm(3, a(n-1))]` -/
def P884323345028319810.Spec : Prop :=
  ∀ n, P884323345028319810.a n = A249997 n

end A249997

/-! ## A249997.P10284938337567379378

`∑[12*a(n-2)+a(n-1)]` with `a(0)=1, a(1)=1`
-/

namespace A249997.P10284938337567379378
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  12 * f1 (n - 2) + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A249997.P10284938337567379378

namespace A249997

/-- `∑[12*a(n-2)+a(n-1)]` -/
def P10284938337567379378.Spec : Prop :=
  ∀ n, (P10284938337567379378.a n : ℤ) = A249997 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10284938337567379378.correct : P10284938337567379378.Spec := by
  sequence_tactic Tactics.keepers_merged [A249997] [A249997.P10284938337567379378.f1, A249997.P10284938337567379378.a, A249997.P8686770932550459574.a] []

end A249997

/-! ## A249997.P13308822495438114625

`a(n-1)+12*a(n-2)+1` with `a(0)=1, a(1)=2`
-/

namespace A249997.P13308822495438114625
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n - 1) + 12 * a (n - 2) + 1

end

end A249997.P13308822495438114625

namespace A249997

/-- `a(n-1)+12*a(n-2)+1` -/
def P13308822495438114625.Spec : Prop :=
  ∀ n, (P13308822495438114625.a n : ℤ) = A249997 n

/-- Found by the tactic `generating_function`. -/
theorem P13308822495438114625.correct : P13308822495438114625.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A249997, Nat.add_sub_cancel, A249997.P13308822495438114625.a, A249997.P8686770932550459574.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A249997

/-! ## A249997.P18096426516321717460

`∑[A053404(n)]`
-/

namespace A249997.P18096426516321717460
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053404 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A249997.P18096426516321717460

namespace A249997

/-- `∑[A053404(n)]` -/
def P18096426516321717460.Spec : Prop :=
  ∀ n, P18096426516321717460.a n = A249997 n

/-- Found by the tactic `common_recurrence`. -/
theorem P18096426516321717460.correct : P18096426516321717460.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A249997, Nat.add_sub_cancel, A249997.P18096426516321717460.f1, A249997.P18096426516321717460.a, A249997.P8686770932550459574.a, A053404, A053404.P16423225031199862519.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1] [1, -2, -11, 12] [1] [1, -2, -11, 12] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1] [1, -1, -12] [1] [1, -1, -12] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A249997

/-! ## A249997.P12732066228574482971

`∑{#}[n, A098478(#)*A098478(n-#)]`
-/

namespace A249997.P12732066228574482971
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A098478 k * A098478 (n - k)

end

end A249997.P12732066228574482971

namespace A249997

/-- `∑{#}[n, A098478(#)*A098478(n-#)]` -/
def P12732066228574482971.Spec : Prop :=
  ∀ n, P12732066228574482971.a n = A249997 n

end A249997

/-! ## A249997.P15806754341148968877

`∑[4*a(n-1)]-3*a(n-1)` with `a(0)=1`
-/

namespace A249997.P15806754341148968877
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  4 * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 3 * a (n - 1)

end

end A249997.P15806754341148968877

namespace A249997

/-- `∑[4*a(n-1)]-3*a(n-1)` -/
def P15806754341148968877.Spec : Prop :=
  ∀ n, P15806754341148968877.a n = A249997 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15806754341148968877.correct : P15806754341148968877.Spec := by
  sequence_tactic Tactics.keepers_merged [A249997] [A249997.P15806754341148968877.f1, A249997.P15806754341148968877.a, A249997.P8686770932550459574.a] []

end A249997

/-!
# A249998: Expansion of 1/((1+x)*(1+3*x)*(1-4*x)).

The programs for A249998, the canonical program `A249998.P17494752924901124324` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A249998 has offset 0).

The definition of A249998 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-13x^2-12x^3))` (program `A249998.P17494752924901124324`, by `A249998.P17494752924901124324.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A249998.P17494752924901124324

`ogf(1/(1-13x^2-12x^3))`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A249998

/-- `ogf(1/(1-13x^2-12x^3))` -/
def P17494752924901124324.Spec : Prop :=
  ∀ n, P17494752924901124324.a n = A249998 n

theorem P17494752924901124324.correct : P17494752924901124324.Spec := by
  intro n
  simp only [A249998]

end A249998

/-! ## A249998.P15542747549872341056

`(-1)^n*3^(n+2)/14+4^(n+2)/35-(-1)^n/10`
-/

namespace A249998.P15542747549872341056
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((-1) ^ n * (3 ^ (n + 2) : ℤ) : ℚ) / 14 + (4 ^ (n + 2) : ℚ) / 35 - ((-1) ^ n : ℚ) / 10

end

end A249998.P15542747549872341056

namespace A249998

/-- `(-1)^n*3^(n+2)/14+4^(n+2)/35-(-1)^n/10` -/
def P15542747549872341056.Spec : Prop :=
  ∀ n, P15542747549872341056.a n = (A249998 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P15542747549872341056.correct : P15542747549872341056.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A249998, Nat.add_sub_cancel, A249998.P15542747549872341056.a, A249998.P17494752924901124324.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A249998

/-! ## A249998.P11062287605217229401

`xor(1, a(n-1)+3*4*a(n-2))` with `a(0)=1, a(1)=0`
-/

namespace A249998.P11062287605217229401
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 0] fun n a =>
  Nat.xor 1 (a (n - 1) + 3 * (4 * a (n - 2)))

end

end A249998.P11062287605217229401

namespace A249998

/-- `xor(1, a(n-1)+3*4*a(n-2))` -/
def P11062287605217229401.Spec : Prop :=
  ∀ n, (P11062287605217229401.a n : ℤ) = A249998 n

end A249998

/-! ## A249998.P3964918999424266215

`A053404(n)-a(n-1)` with `a(0)=1`
-/

namespace A249998.P3964918999424266215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A053404 n - a (n - 1)

end

end A249998.P3964918999424266215

namespace A249998

/-- `A053404(n)-a(n-1)` -/
def P3964918999424266215.Spec : Prop :=
  ∀ n, P3964918999424266215.a n = A249998 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3964918999424266215.correct : P3964918999424266215.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A249998] [A249998.P3964918999424266215.a, A249998.P17494752924901124324.a] [A053404, A053404.P16423225031199862519.a]

end A249998

/-! ## A249998.P1589961599993588247

`abs(∑[A033999(n)*A053404(n)])`
-/

namespace A249998.P1589961599993588247
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n * A053404 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j|

end

end A249998.P1589961599993588247

namespace A249998

/-- `abs(∑[A033999(n)*A053404(n)])` -/
def P1589961599993588247.Spec : Prop :=
  ∀ n, P1589961599993588247.a n = A249998 n

end A249998

/-!
# A249999: Expansion of 1/((1-x)^2*(1-2*x)*(1-3*x)).

The programs for A249999, the canonical program `A249999.P5198565778967326953` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A249999 has offset 0).

The definition of A249999 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-7x+17x^2-17x^3+6x^4))` (program `A249999.P5198565778967326953`, by `A249999.P5198565778967326953.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A249999.P5198565778967326953

`ogf(1/(1-7x+17x^2-17x^3+6x^4))`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A249999

/-- `ogf(1/(1-7x+17x^2-17x^3+6x^4))` -/
def P5198565778967326953.Spec : Prop :=
  ∀ n, P5198565778967326953.a n = A249999 n

theorem P5198565778967326953.correct : P5198565778967326953.Spec := by
  intro n
  simp only [A249999]

end A249999

/-! ## A249999.P18069928587531174522

`(2*n+9-2^(n+5)+3^(n+3))/4`
-/

namespace A249999.P18069928587531174522
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 * n + 9 : ℤ) - (2 ^ (n + 5) : ℤ) + (3 ^ (n + 3) : ℤ) : ℚ) / 4

end

end A249999.P18069928587531174522

namespace A249999

/-- `(2*n+9-2^(n+5)+3^(n+3))/4` -/
def P18069928587531174522.Spec : Prop :=
  ∀ n, P18069928587531174522.a n = (A249999 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P18069928587531174522.correct : P18069928587531174522.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A249999, Nat.add_sub_cancel, A249999.P18069928587531174522.a, A249999.P5198565778967326953.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A249999

/-! ## A249999.P12520698651852088575

`∑[∑[ogf(1/(1-5x+6x^2))]]`
-/

namespace A249999.P12520698651852088575
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -5, 6] n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A249999.P12520698651852088575

namespace A249999

/-- `∑[∑[ogf(1/(1-5x+6x^2))]]` -/
def P12520698651852088575.Spec : Prop :=
  ∀ n, P12520698651852088575.a n = A249999 n

/-- Found by the tactic `keepers_merged`. -/
theorem P12520698651852088575.correct : P12520698651852088575.Spec := by
  sequence_tactic Tactics.keepers_merged [A249999] [A249999.P12520698651852088575.f2, A249999.P12520698651852088575.f1, A249999.P12520698651852088575.a, A249999.P5198565778967326953.a] []

end A249999

/-! ## A249999.P17031050145043394

`∑[∑[2^n+3*a(n-1)]]` with `a(0)=1`
-/

namespace A249999.P17031050145043394
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  2 ^ n + 3 * f2 (n - 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A249999.P17031050145043394

namespace A249999

/-- `∑[∑[2^n+3*a(n-1)]]` -/
def P17031050145043394.Spec : Prop :=
  ∀ n, (P17031050145043394.a n : ℤ) = A249999 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P17031050145043394.correct : P17031050145043394.Spec := by
  sequence_tactic Tactics.offset_window_closers [A249999] [A249999.P17031050145043394.f2, A249999.P17031050145043394.f1, A249999.P17031050145043394.a, A249999.P5198565778967326953.a] []

end A249999

/-! ## A249999.P5460088487839492745

`∑[∑[∑{#}[n, 2^(n-#)*3^#]]]`
-/

namespace A249999.P5460088487839492745
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f3 n + 1), (2 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (3 ^ k : ℚ)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A249999.P5460088487839492745

namespace A249999

/-- `∑[∑[∑{#}[n, 2^(n-#)*3^#]]]` -/
def P5460088487839492745.Spec : Prop :=
  ∀ n, P5460088487839492745.a n = (A249999 n : ℚ)

end A249999

/-! ## A249999.P17574319677525648013

`∑[∑[2*a(n-1)]+3*a(n-1)]` with `a(0)=1`
-/

namespace A249999.P17574319677525648013
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  2 * f2 (n - 1)

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  ∑ j ∈ Finset.range (n + 1), f2 j + 3 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A249999.P17574319677525648013

namespace A249999

/-- `∑[∑[2*a(n-1)]+3*a(n-1)]` -/
def P17574319677525648013.Spec : Prop :=
  ∀ n, (P17574319677525648013.a n : ℤ) = A249999 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P17574319677525648013.correct : P17574319677525648013.Spec := by
  sequence_tactic Tactics.offset_window_closers [A249999] [A249999.P17574319677525648013.f2, A249999.P17574319677525648013.f1, A249999.P17574319677525648013.a, A249999.P5198565778967326953.a] []

end A249999

/-! ## A249999.P640298327614655130

`∑[A000392(3+n)]`
-/

namespace A249999.P640298327614655130
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000392 (3 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A249999.P640298327614655130

namespace A249999

/-- `∑[A000392(3+n)]` -/
def P640298327614655130.Spec : Prop :=
  ∀ n, P640298327614655130.a n = A249999 n

end A249999

/-! ## A249999.P17992148368077883716

`∑[∑[A001047(n+1)]]`
-/

namespace A249999.P17992148368077883716
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001047 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A249999.P17992148368077883716

namespace A249999

/-- `∑[∑[A001047(n+1)]]` -/
def P17992148368077883716.Spec : Prop :=
  ∀ n, P17992148368077883716.a n = A249999 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17992148368077883716.correct : P17992148368077883716.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A249999] [A249999.P17992148368077883716.f2, A249999.P17992148368077883716.f1, A249999.P17992148368077883716.a, A249999.P5198565778967326953.a] [A001047, A001047.P13659031121335709313.a]

end A249999

/-! ## A249999.P6827438042706617594

`A060157(n+3)/2+n+1`
-/

namespace A249999.P6827438042706617594
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A060157 (n + 3) : ℚ) / 2 + (n + 1 : ℚ)

end

end A249999.P6827438042706617594

namespace A249999

/-- `A060157(n+3)/2+n+1` -/
def P6827438042706617594.Spec : Prop :=
  ∀ n, P6827438042706617594.a n = (A249999 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P6827438042706617594.correct : P6827438042706617594.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A249999, Nat.add_sub_cancel, A249999.P6827438042706617594.a, A249999.P5198565778967326953.a, A060157, A060157.P2428560289992513496.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -7, 17, -17, 6] [1] [1, -7, 17, -17, 6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 3 - 3 = m by omega, show m + 4 - 3 = m + 1 by omega, show m + 5 - 3 = m + 2 by omega, show m + 6 - 3 = m + 3 by omega, show m + 7 - 3 = m + 4 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 10, -12] [1, -7, 17, -17, 6] [1] [1, -7, 17, -17, 6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A249999

/-! ## A249999.P12075287135283333399

`A164039(n+3)-2^(n+3)`
-/

namespace A249999.P12075287135283333399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164039 (n + 3) - (2 ^ (n + 3) : ℤ)

end

end A249999.P12075287135283333399

namespace A249999

/-- `A164039(n+3)-2^(n+3)` -/
def P12075287135283333399.Spec : Prop :=
  ∀ n, P12075287135283333399.a n = A249999 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12075287135283333399.correct : P12075287135283333399.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A249999, Nat.add_sub_cancel, A249999.P12075287135283333399.a, A249999.P5198565778967326953.a, A164039, A164039.P1648318894588228818.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -7, 17, -17, 6] [1] [1, -7, 17, -17, 6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A249999

/-! ## A249999.P16261611857825115210

`A000340(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A249999.P16261611857825115210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A000340 n + 2 * a (n - 1)

end

end A249999.P16261611857825115210

namespace A249999

/-- `A000340(n)+2*a(n-1)` -/
def P16261611857825115210.Spec : Prop :=
  ∀ n, P16261611857825115210.a n = A249999 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16261611857825115210.correct : P16261611857825115210.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A249999] [A249999.P16261611857825115210.a, A249999.P5198565778967326953.a] [A000340, A000340.P8002258449431788932.a]

end A249999

/-! ## A249999.P5766000186094709420

`4*a(n-1)-∑[∑[A003063(n+1)]]` with `a(0)=1`
-/

namespace A249999.P5766000186094709420
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003063 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  4 * a (n - 1) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A249999.P5766000186094709420

namespace A249999

/-- `4*a(n-1)-∑[∑[A003063(n+1)]]` -/
def P5766000186094709420.Spec : Prop :=
  ∀ n, P5766000186094709420.a n = A249999 n

end A249999

/-! ## A249999.P14753176712892382434

`A285361(n)+A047520(n+1)`
-/

namespace A249999.P14753176712892382434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285361 n + A047520 (n + 1)

end

end A249999.P14753176712892382434

namespace A249999

/-- `A285361(n)+A047520(n+1)` -/
def P14753176712892382434.Spec : Prop :=
  ∀ n, P14753176712892382434.a n = A249999 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P14753176712892382434.correct : P14753176712892382434.Spec := by
  sequence_tactic Tactics.window7_closers_references [A249999] [A249999.P14753176712892382434.a, A249999.P5198565778967326953.a] [A047520, A047520.P11197245051998526120.a, A285361, A285361.P10387565858913340530.a]

end A249999

/-! ## A249999.P7211648749886779252

`A174395(n+4)-A011377(n)`
-/

namespace A249999.P7211648749886779252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174395 (n + 4) - A011377 n

end

end A249999.P7211648749886779252

namespace A249999

/-- `A174395(n+4)-A011377(n)` -/
def P7211648749886779252.Spec : Prop :=
  ∀ n, P7211648749886779252.a n = A249999 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7211648749886779252.correct : P7211648749886779252.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A249999, Nat.add_sub_cancel, A249999.P7211648749886779252.a, A249999.P5198565778967326953.a, A011377, A011377.P14299930839064781988.a, A174395, A174395.P6344206987944996349.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -7, 17, -17, 6] [1, -3, 1, 3, -2] [1, -10, 39, -72, 51, 30, -79, 52, -12] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 4 - 3 = m + 1 by omega, show m + 5 - 3 = m + 2 by omega, show m + 6 - 3 = m + 3 by omega, show m + 7 - 3 = m + 4 by omega, show m + 8 - 3 = m + 5 by omega, show m + 9 - 3 = m + 6 by omega, show m + 10 - 3 = m + 7 by omega, show m + 11 - 3 = m + 8 by omega, show m + 12 - 3 = m + 9 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -3, 1, 3, -2] [1, -7, 17, -17, 6] [1, -10, 39, -72, 51, 30, -79, 52, -12] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 9 - 1 = m + 8 by omega, show m + 8 < m + 9 by omega, show m + 9 - 2 = m + 7 by omega, show m + 7 < m + 9 by omega, show m + 9 - 3 = m + 6 by omega, show m + 6 < m + 9 by omega, show m + 9 - 4 = m + 5 by omega, show m + 5 < m + 9 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A249999

/-! ## A249999.P14833554189999517823

`A285361(n)+∑[∑[A033484(n)]]`
-/

namespace A249999.P14833554189999517823
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033484 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285361 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A249999.P14833554189999517823

namespace A249999

/-- `A285361(n)+∑[∑[A033484(n)]]` -/
def P14833554189999517823.Spec : Prop :=
  ∀ n, P14833554189999517823.a n = A249999 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P14833554189999517823.correct : P14833554189999517823.Spec := by
  sequence_tactic Tactics.window7_closers_references [A249999] [A249999.P14833554189999517823.f2, A249999.P14833554189999517823.f1, A249999.P14833554189999517823.a, A249999.P5198565778967326953.a] [A033484, A033484.P10856640375789116383.a, A285361, A285361.P10387565858913340530.a]

end A249999

/-! ## A249999.P17194375300614557615

`A000340(n+1)-A125128(n+2)`
-/

namespace A249999.P17194375300614557615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000340 (n + 1) - A125128 (n + 2)

end

end A249999.P17194375300614557615

namespace A249999

/-- `A000340(n+1)-A125128(n+2)` -/
def P17194375300614557615.Spec : Prop :=
  ∀ n, P17194375300614557615.a n = A249999 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17194375300614557615.correct : P17194375300614557615.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A249999] [A249999.P17194375300614557615.a, A249999.P5198565778967326953.a] [A000340, A000340.P8002258449431788932.a, A125128, A125128.P15302475142462672969.a]

end A249999

/-! ## A249999.P1415697125070708901

`A000340(n+1)-A000295(n+3)`
-/

namespace A249999.P1415697125070708901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000340 (n + 1) - A000295 (n + 3)

end

end A249999.P1415697125070708901

namespace A249999

/-- `A000340(n+1)-A000295(n+3)` -/
def P1415697125070708901.Spec : Prop :=
  ∀ n, P1415697125070708901.a n = A249999 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1415697125070708901.correct : P1415697125070708901.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A249999] [A249999.P1415697125070708901.a, A249999.P5198565778967326953.a] [A000295, A000295.P9955939544913215267.a, A000340, A000340.P8002258449431788932.a]

end A249999

/-! ## A249999.P7193035772745634972

`A047926(n+2)-A000225(n+3)`
-/

namespace A249999.P7193035772745634972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047926 (n + 2) - A000225 (n + 3)

end

end A249999.P7193035772745634972

namespace A249999

/-- `A047926(n+2)-A000225(n+3)` -/
def P7193035772745634972.Spec : Prop :=
  ∀ n, P7193035772745634972.a n = A249999 n

end A249999

/-! ## A249999.P2900502948203190450

`A243513(n+3)-A000051(n+3)`
-/

namespace A249999.P2900502948203190450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243513 (n + 3) - A000051 (n + 3)

end

end A249999.P2900502948203190450

namespace A249999

/-- `A243513(n+3)-A000051(n+3)` -/
def P2900502948203190450.Spec : Prop :=
  ∀ n, P2900502948203190450.a n = A249999 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2900502948203190450.correct : P2900502948203190450.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A249999] [A249999.P2900502948203190450.a, A249999.P5198565778967326953.a] [A000051, A000051.P14067217022188782580.a, A243513, A243513.P18109000410806197889.f1, A243513.P18109000410806197889.a]

end A249999

/-! ## A249999.P14879052077389752629

`A011377(n)+∑[2*A174395(n+3)]`
-/

namespace A249999.P14879052077389752629
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A174395 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011377 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A249999.P14879052077389752629

namespace A249999

/-- `A011377(n)+∑[2*A174395(n+3)]` -/
def P14879052077389752629.Spec : Prop :=
  ∀ n, P14879052077389752629.a n = A249999 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P14879052077389752629.correct : P14879052077389752629.Spec := by
  sequence_tactic Tactics.window7_closers_references [A249999] [A249999.P14879052077389752629.f1, A249999.P14879052077389752629.a, A249999.P5198565778967326953.a] [A011377, A011377.P14299930839064781988.a, A174395, A174395.P6344206987944996349.a]

end A249999

