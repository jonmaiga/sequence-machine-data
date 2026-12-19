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
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C036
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
import Seq.B000.C050
import Seq.B000.C052
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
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
import Seq.B006.C000
import Seq.B006.C001
import Seq.B007.C000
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
import Seq.Opaque.C010
import Seq.Opaque.C011
import Seq.Opaque.C012
import Seq.Opaque.C014
import Seq.Opaque.C015
import Seq.Opaque.C016
import Seq.Opaque.C017
import Seq.Opaque.C018
import Seq.Opaque.C019
import Seq.Opaque.C020
import Seq.Opaque.C022
import Seq.Opaque.C023
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers
import Tactics.offset_window_closers_references
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A051900: Minimal 2^n safe-primes: a(n) = 2^n*A051886(n) + 1 (a prime number).

The programs for A051900, there is no canonical definition to state claims against.
-/

/-! ## A051900.P12148792583286747866

`2^n*A051886(n)+1`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A051900.P12148792583286747866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A051886 n + 1

end

end A051900.P12148792583286747866

/-! ## A051900.P12436274329626046008

`A000079(n)/A051886(n)^(-1)+1`
-/

namespace A051900.P12436274329626046008
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000079 n : ℚ) / (A051886 n : ℚ) ^ (-1 : ℤ) + 1

end

end A051900.P12436274329626046008

/-! ## A051900.P16003629998254265746

`A166333(A000079(n)*A051886(n))`
-/

namespace A051900.P16003629998254265746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166333 (A000079 n * A051886 n).toNat

end

end A051900.P16003629998254265746

/-!
# A051901: Minimal factorial safe-primes: a prime p = a(n) here if (p-1)/n! = A051888(n).

The programs for A051901, there is no canonical definition to state claims against.
-/

/-! ## A051901.P12326487258639105245

`1+n!*A051888(n)`
-/

namespace A051901.P12326487258639105245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + (Nat.factorial n : ℤ) * A051888 n

end

end A051901.P12326487258639105245

/-! ## A051901.P5543682209160501996

`1+A000142(n)*A051888(n)`
-/

namespace A051901.P5543682209160501996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A000142 n * A051888 n

end

end A051901.P5543682209160501996

/-! ## A051901.P8416440289190966616

`A379743(A000142(n)+1)`
-/

namespace A051901.P8416440289190966616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379743 (A000142 n + 1).toNat

end

end A051901.P8416440289190966616

/-! ## A051901.P8472194309845965896

`A151800(A000142(n)*A305149(2*(n+2)))`
-/

namespace A051901.P8472194309845965896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151800 (A000142 n * A305149 (2 * (n + 2))).toNat

end

end A051901.P8472194309845965896

/-!
# A051902: Minimal primorial safe primes: p and primorial*p + 1 are both primes.

The programs for A051902, there is no canonical definition to state claims against.
-/

/-! ## A051902.P8896629661905080109

`1+A002110(n+1)*A051887(n+1)`
-/

namespace A051902.P8896629661905080109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A002110 (n + 1) * A051887 (n + 1)

end

end A051902.P8896629661905080109

/-! ## A051902.P4681987252516095152

`p?[A293712(A120118(n))]`
-/

namespace A051902.P4681987252516095152
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293712 (A120118 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A051902.P4681987252516095152

/-!
# A051903: Maximum exponent in the prime factorization of n.

The programs for A051903, the canonical program `A051903.P2322391309586276104` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A051903 has offset 1).

The definition of A051903 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A067029, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A051903.P2322391309586276104

`max(A067029(n+1), a(A028234(n+1)-1))` with `a(0)=0, a(1)=1`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A051903

/-- `max(A067029(n+1), a(A028234(n+1)-1))` -/
def P2322391309586276104.Spec : Prop :=
  ∀ n, P2322391309586276104.a n = A051903 (n + 1)

theorem P2322391309586276104.correct : P2322391309586276104.Spec := by
  intro n
  simp only [A051903, Nat.add_sub_cancel]

end A051903

/-! ## A051903.P4575188202596131254

`a(A003557(n+1)-1)+1` with `a(0)=0`
-/

namespace A051903.P4575188202596131254
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  a (A003557 (n + 1) - 1).toNat + 1

end

end A051903.P4575188202596131254

namespace A051903

/-- `a(A003557(n+1)-1)+1` -/
def P4575188202596131254.Spec : Prop :=
  ∀ n, (P4575188202596131254.a n : ℤ) = A051903 (n + 1)

end A051903

/-! ## A051903.P11291969349735355414

`1+a(floor(n/∏{p}[1+n, #]))` with `a(0)=0`
-/

namespace A051903.P11291969349735355414
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  1 + a ⌊(n : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ)⌋.toNat

end

end A051903.P11291969349735355414

namespace A051903

/-- `1+a(floor(n/∏{p}[1+n, #]))` -/
def P11291969349735355414.Spec : Prop :=
  ∀ n, (P11291969349735355414.a n : ℤ) = A051903 (n + 1)

end A051903

/-! ## A051903.P14424847302767704619

`1+a(ceil(n/∏{p}[n+1, #])-1)` with `a(0)=0`
-/

namespace A051903.P14424847302767704619
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  1 + a (⌈(n : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ)⌉ - 1).toNat

end

end A051903.P14424847302767704619

namespace A051903

/-- `1+a(ceil(n/∏{p}[n+1, #])-1)` -/
def P14424847302767704619.Spec : Prop :=
  ∀ n, (P14424847302767704619.a n : ℤ) = A051903 (n + 1)

end A051903

/-! ## A051903.P126755528578972608

`1+a((n+1)/∏{p}[n+1, #]-1)` with `a(0)=0`
-/

namespace A051903.P126755528578972608
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  1 + a (SequenceMachineLib.roundAway ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) - 1)).toNat

end

end A051903.P126755528578972608

namespace A051903

/-- `1+a((n+1)/∏{p}[n+1, #]-1)` -/
def P126755528578972608.Spec : Prop :=
  ∀ n, (P126755528578972608.a n : ℤ) = A051903 (n + 1)

end A051903

/-! ## A051903.P10089338648168026682

`A067132(1+n)-1`
-/

namespace A051903.P10089338648168026682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067132 (1 + n) - 1

end

end A051903.P10089338648168026682

namespace A051903

/-- `A067132(1+n)-1` -/
def P10089338648168026682.Spec : Prop :=
  ∀ n, P10089338648168026682.a n = A051903 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10089338648168026682.correct : P10089338648168026682.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A051903] [A051903.P10089338648168026682.a, A051903.P2322391309586276104.a] [A028234, A028234.P14857795114050463851.f1, A028234.P14857795114050463851.a, A067029, A067029.P8935409760018782162.a, A067132, A067132.P2149404699775634079.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a]

end A051903

/-! ## A051903.P16932919196343814331

`val(A046523(1+n), 2)`
-/

namespace A051903.P16932919196343814331
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A046523 (1 + n)).toNat 2

end

end A051903.P16932919196343814331

namespace A051903

/-- `val(A046523(1+n), 2)` -/
def P16932919196343814331.Spec : Prop :=
  ∀ n, (P16932919196343814331.a n : ℤ) = A051903 (n + 1)

end A051903

/-! ## A051903.P14237438556002366177

`val(A328400(1+n), 2)`
-/

namespace A051903.P14237438556002366177
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A328400 (1 + n)).toNat 2

end

end A051903.P14237438556002366177

namespace A051903

/-- `val(A328400(1+n), 2)` -/
def P14237438556002366177.Spec : Prop :=
  ∀ n, (P14237438556002366177.a n : ℤ) = A051903 (n + 1)

end A051903

/-! ## A051903.P16557651322965421380

`val(A359600(n+1), 3)`
-/

namespace A051903.P16557651322965421380
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A359600 (n + 1)).toNat 3

end

end A051903.P16557651322965421380

namespace A051903

/-- `val(A359600(n+1), 3)` -/
def P16557651322965421380.Spec : Prop :=
  ∀ n, (P16557651322965421380.a n : ℤ) = A051903 (n + 1)

end A051903

/-! ## A051903.P4434940862158935762

`val(A278254(n+1), 4)`
-/

namespace A051903.P4434940862158935762
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A278254 (n + 1)).toNat 4

end

end A051903.P4434940862158935762

namespace A051903

/-- `val(A278254(n+1), 4)` -/
def P4434940862158935762.Spec : Prop :=
  ∀ n, (P4434940862158935762.a n : ℤ) = A051903 (n + 1)

end A051903

/-! ## A051903.P9397153757069818358

`∑{e}[A238745(n+1), #]`
-/

namespace A051903.P9397153757069818358
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238745 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A051903.P9397153757069818358

namespace A051903

/-- `∑{e}[A238745(n+1), #]` -/
def P9397153757069818358.Spec : Prop :=
  ∀ n, (P9397153757069818358.a n : ℤ) = A051903 (n + 1)

end A051903

/-! ## A051903.P16784914310730954121

`A188385(n+1)/(n+1)`
-/

namespace A051903.P16784914310730954121
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A188385 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A051903.P16784914310730954121

namespace A051903

/-- `A188385(n+1)/(n+1)` -/
def P16784914310730954121.Spec : Prop :=
  ∀ n, P16784914310730954121.a n = (A051903 (n + 1) : ℚ)

end A051903

/-! ## A051903.P10418963153404417148

`1+a((n+1)/A007947(n+1)-1)` with `a(0)=0`
-/

namespace A051903.P10418963153404417148
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  1 + a (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (A007947 (n + 1) : ℚ) - 1)).toNat

end

end A051903.P10418963153404417148

namespace A051903

/-- `1+a((n+1)/A007947(n+1)-1)` -/
def P10418963153404417148.Spec : Prop :=
  ∀ n, (P10418963153404417148.a n : ℤ) = A051903 (n + 1)

end A051903

/-! ## A051903.P10281856851116832483

`A007814(A046523(n+1))`
-/

namespace A051903.P10281856851116832483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007814 (A046523 (n + 1)).toNat

end

end A051903.P10281856851116832483

namespace A051903

/-- `A007814(A046523(n+1))` -/
def P10281856851116832483.Spec : Prop :=
  ∀ n, P10281856851116832483.a n = A051903 (n + 1)

end A051903

/-! ## A051903.P6508079538630019736

`A023443(A067132(n+1))`
-/

namespace A051903.P6508079538630019736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A067132 (n + 1)).toNat

end

end A051903.P6508079538630019736

namespace A051903

/-- `A023443(A067132(n+1))` -/
def P6508079538630019736.Spec : Prop :=
  ∀ n, P6508079538630019736.a n = A051903 (n + 1)

end A051903

/-! ## A051903.P4803868176615705247

`A051282(A101296(n+1))`
-/

namespace A051903.P4803868176615705247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051282 (A101296 (n + 1)).toNat

end

end A051903.P4803868176615705247

namespace A051903

/-- `A051282(A101296(n+1))` -/
def P4803868176615705247.Spec : Prop :=
  ∀ n, P4803868176615705247.a n = A051903 (n + 1)

end A051903

/-! ## A051903.P4642064600110057924

`A067029(A089247(n+1))`
-/

namespace A051903.P4642064600110057924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067029 (A089247 (n + 1)).toNat

end

end A051903.P4642064600110057924

namespace A051903

/-- `A067029(A089247(n+1))` -/
def P4642064600110057924.Spec : Prop :=
  ∀ n, P4642064600110057924.a n = A051903 (n + 1)

end A051903

/-! ## A051903.P7598378613277407914

`A001222(A238745(n+1))`
-/

namespace A051903.P7598378613277407914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A238745 (n + 1)).toNat

end

end A051903.P7598378613277407914

namespace A051903

/-- `A001222(A238745(n+1))` -/
def P7598378613277407914.Spec : Prop :=
  ∀ n, P7598378613277407914.a n = A051903 (n + 1)

end A051903

/-! ## A051903.P4373917834329708156

`A061395(A181819(n+1))`
-/

namespace A051903.P4373917834329708156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (A181819 (n + 1)).toNat

end

end A051903.P4373917834329708156

namespace A051903

/-- `A061395(A181819(n+1))` -/
def P4373917834329708156.Spec : Prop :=
  ∀ n, P4373917834329708156.a n = A051903 (n + 1)

end A051903

/-! ## A051903.P1334221439705517092

`A089309(A046523(n+1)-1)`
-/

namespace A051903.P1334221439705517092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089309 (A046523 (n + 1) - 1).toNat

end

end A051903.P1334221439705517092

namespace A051903

/-- `A089309(A046523(n+1)-1)` -/
def P1334221439705517092.Spec : Prop :=
  ∀ n, P1334221439705517092.a n = A051903 (n + 1)

end A051903

/-!
# A051904: Minimal exponent in prime factorization of n.

The programs for A051904, the canonical program `A051904.P3503880915053639126` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A051904 has offset 1).

The definition of A051904 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A051904.P12942329956609868845

`val(A320389(1+n), 2)`
-/

namespace A051904.P12942329956609868845
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A320389 (1 + n)).toNat 2

end

end A051904.P12942329956609868845

namespace A051904

/-- `val(A320389(1+n), 2)` -/
def P12942329956609868845.Spec : Prop :=
  ∀ n, (P12942329956609868845.a n : ℤ) = A051904 (n + 1)

end A051904

/-! ## A051904.P17366977860435791904

`∑{e}[A304181(1+n), #]`
-/

namespace A051904.P17366977860435791904
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304181 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A051904.P17366977860435791904

namespace A051904

/-- `∑{e}[A304181(1+n), #]` -/
def P17366977860435791904.Spec : Prop :=
  ∀ n, (P17366977860435791904.a n : ℤ) = A051904 (n + 1)

end A051904

/-! ## A051904.P3503880915053639126

`val(n+1, ∏{p}[A028310(n)+1, #])`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A051904

/-- `val(n+1, ∏{p}[A028310(n)+1, #])` -/
def P3503880915053639126.Spec : Prop :=
  ∀ n, (P3503880915053639126.a n : ℤ) = A051904 (n + 1)

theorem P3503880915053639126.correct : P3503880915053639126.Spec := by
  intro n
  simp only [A051904, Nat.add_sub_cancel]

end A051904

/-! ## A051904.P16391641548617169802

`A051903(A062759(1+n))`
-/

namespace A051904.P16391641548617169802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051903 (A062759 (1 + n)).toNat

end

end A051904.P16391641548617169802

namespace A051904

/-- `A051903(A062759(1+n))` -/
def P16391641548617169802.Spec : Prop :=
  ∀ n, P16391641548617169802.a n = A051904 (n + 1)

end A051904

/-! ## A051904.P8239949876825147690

`A071178(A046523(1+n))`
-/

namespace A051904.P8239949876825147690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071178 (A046523 (1 + n)).toNat

end

end A051904.P8239949876825147690

namespace A051904

/-- `A071178(A046523(1+n))` -/
def P8239949876825147690.Spec : Prop :=
  ∀ n, P8239949876825147690.a n = A051904 (n + 1)

end A051904

/-! ## A051904.P4118657697423419948

`A055396(A181819(n+1))`
-/

namespace A051904.P4118657697423419948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055396 (A181819 (n + 1)).toNat

end

end A051904.P4118657697423419948

namespace A051904

/-- `A055396(A181819(n+1))` -/
def P4118657697423419948.Spec : Prop :=
  ∀ n, P4118657697423419948.a n = A051904 (n + 1)

end A051904

/-! ## A051904.P10683467387105793200

`A001222(A304181(n+1))`
-/

namespace A051904.P10683467387105793200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A304181 (n + 1)).toNat

end

end A051904.P10683467387105793200

namespace A051904

/-- `A001222(A304181(n+1))` -/
def P10683467387105793200.Spec : Prop :=
  ∀ n, P10683467387105793200.a n = A051904 (n + 1)

end A051904

/-! ## A051904.P16934555846416250401

`val(A085079(A071364(n+1)), 2)`
-/

namespace A051904.P16934555846416250401
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A085079 (A071364 (n + 1)).toNat).toNat 2

end

end A051904.P16934555846416250401

namespace A051904

/-- `val(A085079(A071364(n+1)), 2)` -/
def P16934555846416250401.Spec : Prop :=
  ∀ n, (P16934555846416250401.a n : ℤ) = A051904 (n + 1)

end A051904

/-! ## A051904.P6753353221462389950

`A051903(n+1)-A062977(n+1)`
-/

namespace A051904.P6753353221462389950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051903 (n + 1) - A062977 (n + 1)

end

end A051904.P6753353221462389950

namespace A051904

/-- `A051903(n+1)-A062977(n+1)` -/
def P6753353221462389950.Spec : Prop :=
  ∀ n, P6753353221462389950.a n = A051904 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6753353221462389950.correct : P6753353221462389950.Spec := by
  intro n
  simp only [A051904, Nat.add_sub_cancel, A051904.P6753353221462389950.a, A051904.P3503880915053639126.f1, A051904.P3503880915053639126.a, A028310, A028310.P18130301328277559831.a, A051903, A051903.P2322391309586276104.a, A062977, A062977.P9824039652820841542.a, A028234, A028234.P14857795114050463851.f1, A028234.P14857795114050463851.a, A067029, A067029.P8935409760018782162.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A051904

/-! ## A051904.P16440035482685140090

`A052409((n+1)/A062760(n+1))`
-/

namespace A051904.P16440035482685140090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052409 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (A062760 (n + 1) : ℚ))).toNat

end

end A051904.P16440035482685140090

namespace A051904

/-- `A052409((n+1)/A062760(n+1))` -/
def P16440035482685140090.Spec : Prop :=
  ∀ n, P16440035482685140090.a n = A051904 (n + 1)

end A051904

/-! ## A051904.P15933397526763093179

`A381133(A062759(2*n+1-n))`
-/

namespace A051904.P15933397526763093179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381133 (A062759 (2 * n + 1 - n)).toNat

end

end A051904.P15933397526763093179

namespace A051904

/-- `A381133(A062759(2*n+1-n))` -/
def P15933397526763093179.Spec : Prop :=
  ∀ n, P15933397526763093179.a n = A051904 (n + 1)

end A051904

/-! ## A051904.P11292485760046428259

`A051903(n+1)-A051903(A062760(n+1))`
-/

namespace A051904.P11292485760046428259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051903 (n + 1) - A051903 (A062760 (n + 1)).toNat

end

end A051904.P11292485760046428259

namespace A051904

/-- `A051903(n+1)-A051903(A062760(n+1))` -/
def P11292485760046428259.Spec : Prop :=
  ∀ n, P11292485760046428259.a n = A051904 (n + 1)

end A051904

/-! ## A051904.P5929500478063718989

`A076558(n+1)/A087802(n+1)`
-/

namespace A051904.P5929500478063718989
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A076558 (n + 1) : ℚ) / (A087802 (n + 1) : ℚ)

end

end A051904.P5929500478063718989

namespace A051904

/-- `A076558(n+1)/A087802(n+1)` -/
def P5929500478063718989.Spec : Prop :=
  ∀ n, P5929500478063718989.a n = (A051904 (n + 1) : ℚ)

end A051904

/-! ## A051904.P496578989980288394

`A007814(A320389(n+1))`
-/

namespace A051904.P496578989980288394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007814 (A320389 (n + 1)).toNat

end

end A051904.P496578989980288394

namespace A051904

/-- `A007814(A320389(n+1))` -/
def P496578989980288394.Spec : Prop :=
  ∀ n, P496578989980288394.a n = A051904 (n + 1)

end A051904

/-! ## A051904.P9295831606331885653

`A067029(A085079(n+1))`
-/

namespace A051904.P9295831606331885653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067029 (A085079 (n + 1)).toNat

end

end A051904.P9295831606331885653

namespace A051904

/-- `A067029(A085079(n+1))` -/
def P9295831606331885653.Spec : Prop :=
  ∀ n, P9295831606331885653.a n = A051904 (n + 1)

end A051904

/-!
# A051906: Number of ways of placing n nonattacking queens on an n X n toroidal chessboard.

The programs for A051906, there is no canonical definition to state claims against.
-/

/-! ## A051906.P15147903734642298225

`A007705(gcd(n, floor(n/2)))`
-/

namespace A051906.P15147903734642298225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007705 (Int.gcd (n : ℤ) ⌊(n : ℚ) / 2⌋)

end

end A051906.P15147903734642298225

/-! ## A051906.P15022358294597606107

`A181499(∑[n+1])`
-/

namespace A051906.P15022358294597606107
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181499 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A051906.P15022358294597606107

/-! ## A051906.P13172710635551464782

`A181500(∑[n+1])`
-/

namespace A051906.P13172710635551464782
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181500 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A051906.P13172710635551464782

/-! ## A051906.P18270737163011981262

`A181501(∑[n+1])`
-/

namespace A051906.P18270737163011981262
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181501 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A051906.P18270737163011981262

/-! ## A051906.P11572846173716879154

`A181502(∑[n+1]+1)`
-/

namespace A051906.P11572846173716879154
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181502 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A051906.P11572846173716879154

/-!
# A051907: Number of ways to express 1 as the sum of distinct unit fractions such that the sum of the denominators is n.

The programs for A051907, there is no canonical definition to state claims against.
-/

/-! ## A051907.P12293206482486927770

`dr(A007623(A339629(1+n)))`
-/

namespace A051907.P12293206482486927770
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A007623 (A339629 (1 + n)).toNat)

end

end A051907.P12293206482486927770

/-! ## A051907.P16092520931366139544

`A007623(A339629(n+1))%9`
-/

namespace A051907.P16092520931366139544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A007623 (A339629 (n + 1)).toNat) 9

end

end A051907.P16092520931366139544

/-! ## A051907.P1328446086331647680

`∑{d}[A275729(A339629(n+1)), A184344(#)]`
-/

namespace A051907.P1328446086331647680
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275729 (A339629 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A184344 d

end

end A051907.P1328446086331647680

/-! ## A051907.P15956602571442638707

`A034968(A339629(n+1))`
-/

namespace A051907.P15956602571442638707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034968 (A339629 (n + 1)).toNat

end

end A051907.P15956602571442638707

/-! ## A051907.P17112690871167853300

`and(A230412(n), A333163(n))`
-/

namespace A051907.P17112690871167853300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A230412 n) (A333163 n)

end

end A051907.P17112690871167853300

/-!
# A051908: Number of ways to express 1 as the sum of unit fractions such that the sum of the denominators is n.

The programs for A051908, there is no canonical definition to state claims against.
-/

/-! ## A051908.P3652177887380591365

`floor(sqrt(A089873(n)+xor(n, n+1)+1))%2`
-/

namespace A051908.P3652177887380591365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Int.sqrt (A089873 n + (Nat.xor n (n + 1) + 1 : ℤ))) 2

end

end A051908.P3652177887380591365

/-! ## A051908.P12587726724754088890

`A121967(A256473(n+1))`
-/

namespace A051908.P12587726724754088890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121967 (A256473 (n + 1)).toNat

end

end A051908.P12587726724754088890

/-! ## A051908.P6140840257622171378

`A032895(A081438(n))%2`
-/

namespace A051908.P6140840257622171378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A032895 (A081438 n).toNat) 2

end

end A051908.P6140840257622171378

/-! ## A051908.P16169351773771041556

`A101273(A063757(n))%2`
-/

namespace A051908.P16169351773771041556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A101273 (A063757 n).toNat) 2

end

end A051908.P16169351773771041556

/-!
# A051909: Subset of strict Egyptian numbers - there is a unique representation of 1 as the sum of distinct unit fractions with the sum of denominators being these numbers.

The programs for A051909, there is no canonical definition to state claims against.
-/

/-! ## A051909.P6737172236845652348

`eq[1, A051907(n+1)]+1`
-/

namespace A051909.P6737172236845652348
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051907 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A051909.P6737172236845652348

/-! ## A051909.P5187525215182483236

`eq[1, abs(a(A051907(n)))]` with `a(0)=0, a(1)=1`
-/

namespace A051909.P5187525215182483236
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f2 =>
  f2 (A051907 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A051909.P5187525215182483236

/-! ## A051909.P11978424277996323245

`eq[1, A000045(a(A051907(n)))]` with `a(0)=0, a(1)=1`
-/

namespace A051909.P11978424277996323245
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n f2 =>
  A000045 (f2 (A051907 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A051909.P11978424277996323245

/-! ## A051909.P15895612587305477709

`eq[1, A000041(a(A051907(n)))]` with `a(0)=2, a(1)=1`
-/

namespace A051909.P15895612587305477709
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2, 1] fun n f2 =>
  A000041 (f2 (A051907 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A051909.P15895612587305477709

/-! ## A051909.P17106413223086749685

`eq[1, A000108(a(A051907(n)))]` with `a(0)=2, a(1)=1`
-/

namespace A051909.P17106413223086749685
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2, 1] fun n f2 =>
  A000108 (f2 (A051907 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A051909.P17106413223086749685

/-!
# A051910: Triangle T(n,m) = Nim-product of n and m, read by rows, 0<=m<=n.

The programs for A051910, there is no canonical definition to state claims against.
-/

/-! ## A051910.P3234459011386423069

`A051775(C(row(n)+col(n)+1, 2)+col(n))`
-/

namespace A051910.P3234459011386423069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051775 (Nat.choose (SequenceMachineLib.triRow n + SequenceMachineLib.triCol n + 1) 2 + SequenceMachineLib.triCol n)

end

end A051910.P3234459011386423069

/-! ## A051910.P13876867713051288170

`(A125066(n+9)*A125083(n))%A125076(n+1)`
-/

namespace A051910.P13876867713051288170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A125066 (n + 9) * A125083 n) (A125076 (n + 1))

end

end A051910.P13876867713051288170

/-! ## A051910.P9968723688245368931

`A089643(A333119(n+1)*A376678(n))`
-/

namespace A051910.P9968723688245368931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089643 (A333119 (n + 1) * A376678 n).toNat

end

end A051910.P9968723688245368931

/-!
# A051911: Triangle T(n,m) = Nim-product of n and m, read by rows, 1<=n<=m.

The programs for A051911, there is no canonical definition to state claims against.
-/

/-! ## A051911.P16057584204106669479

`A051910(comp[∑[n]])`
-/

namespace A051911.P16057584204106669479
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051910 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A051911.P16057584204106669479

/-! ## A051911.P13936912956217503552

`A051776(A245300(n)+1)`
-/

namespace A051911.P13936912956217503552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051776 (A245300 n + 1).toNat

end

end A051911.P13936912956217503552

/-! ## A051911.P14698373143134036737

`A051775(A245300(comp[∑[n]]))`
-/

namespace A051911.P14698373143134036737
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051775 (A245300 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)).toNat

end

end A051911.P14698373143134036737

/-!
# A051912: a(n) is the smallest integer such that the sum of any three ordered terms a(k), k <= n, is unique.

The programs for A051912, there is no canonical definition to state claims against.
-/

/-! ## A051912.P13676742520104089093

`A096772(1+n)-1`
-/

namespace A051912.P13676742520104089093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096772 (1 + n) - 1

end

end A051912.P13676742520104089093

/-! ## A051912.P2179787457155375106

`record[A096772(A158416(n))-1]`
-/

namespace A051912.P2179787457155375106
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096772 (A158416 n).toNat - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A051912.P2179787457155375106

/-! ## A051912.P15299002468904766789

`A023443(A096772(n+1))`
-/

namespace A051912.P15299002468904766789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A096772 (n + 1)).toNat

end

end A051912.P15299002468904766789

/-! ## A051912.P6282242209421327981

`A365515(A034856(n+2))`
-/

namespace A051912.P6282242209421327981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365515 (A034856 (n + 2)).toNat

end

end A051912.P6282242209421327981

/-!
# A051913: Numbers k such that phi(k)/phi(phi(k)) = 3.

The programs for A051913, the canonical program `A051913.P17812452377997013029` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A051913 has offset 1).

The definition of A051913 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1218 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A051913.P11246474966651102978

`eq[2, A061395(A000010(n+1))]+1`
-/

namespace A051913.P11246474966651102978
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (A000010 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A051913.P11246474966651102978

namespace A051913

/-- `eq[2, A061395(A000010(n+1))]+1` -/
def P11246474966651102978.Spec : Prop :=
  ∀ n, (P11246474966651102978.a n : ℤ) = A051913 (n + 1)

end A051913

/-! ## A051913.P16886859680332542791

`eq[2, A023900(A000010(1+n))]+1`
-/

namespace A051913.P16886859680332542791
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023900 (A000010 (1 + n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A051913.P16886859680332542791

namespace A051913

/-- `eq[2, A023900(A000010(1+n))]+1` -/
def P16886859680332542791.Spec : Prop :=
  ∀ n, (P16886859680332542791.a n : ℤ) = A051913 (n + 1)

end A051913

/-! ## A051913.P17812452377997013029

`eq[6, A080400(n+1)]+1`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A051913

/-- `eq[6, A080400(n+1)]+1` -/
def P17812452377997013029.Spec : Prop :=
  ∀ n, (P17812452377997013029.a n : ℤ) = A051913 (n + 1)

theorem P17812452377997013029.correct : P17812452377997013029.Spec := by
  intro n
  simp only [A051913, Nat.add_sub_cancel]

end A051913

/-! ## A051913.P14285813381391093776

`∩[A048135(n+1), A066498(n+1)]`
-/

namespace A051913.P14285813381391093776
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048135 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066498 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A051913.P14285813381391093776

namespace A051913

/-- `∩[A048135(n+1), A066498(n+1)]` -/
def P14285813381391093776.Spec : Prop :=
  ∀ n, (P14285813381391093776.a n : ℤ) = A051913 (n + 1)

end A051913

/-! ## A051913.P13126359523654114422

`∩[A004169(n+1), A048135(n+1)]`
-/

namespace A051913.P13126359523654114422
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004169 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048135 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A051913.P13126359523654114422

namespace A051913

/-- `∩[A004169(n+1), A048135(n+1)]` -/
def P13126359523654114422.Spec : Prop :=
  ∀ n, (P13126359523654114422.a n : ℤ) = A051913 (n + 1)

end A051913

/-! ## A051913.P4735965067563314467

`filter[A004169(n+1), A122255(#)]`
-/

namespace A051913.P4735965067563314467
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004169 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A122255 (f1 j).toNat = 1) n)

end

end A051913.P4735965067563314467

namespace A051913

/-- `filter[A004169(n+1), A122255(#)]` -/
def P4735965067563314467.Spec : Prop :=
  ∀ n, P4735965067563314467.a n = A051913 (n + 1)

end A051913

/-! ## A051913.P1857687020461156403

`filter[A066498(n+1), A122255(#)]`
-/

namespace A051913.P1857687020461156403
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066498 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A122255 (f1 j).toNat = 1) n)

end

end A051913.P1857687020461156403

namespace A051913

/-- `filter[A066498(n+1), A122255(#)]` -/
def P1857687020461156403.Spec : Prop :=
  ∀ n, P1857687020461156403.a n = A051913 (n + 1)

end A051913

/-! ## A051913.P3858308705288448643

`eq[3, A318884(Δ[A049643(n)])]+1`
-/

namespace A051913.P3858308705288448643
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049643 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318884 (f3 (n + 1) - f3 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A051913.P3858308705288448643

namespace A051913

/-- `eq[3, A318884(Δ[A049643(n)])]+1` -/
def P3858308705288448643.Spec : Prop :=
  ∀ n, (P3858308705288448643.a n : ℤ) = A051913 (n + 1)

end A051913

/-! ## A051913.P10495678062187390735

`eq[1, A243055(A000010(n+1))]+1`
-/

namespace A051913.P10495678062187390735
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243055 (A000010 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A051913.P10495678062187390735

namespace A051913

/-- `eq[1, A243055(A000010(n+1))]+1` -/
def P10495678062187390735.Spec : Prop :=
  ∀ n, (P10495678062187390735.a n : ℤ) = A051913 (n + 1)

end A051913

/-! ## A051913.P11362200330223219233

`eq[3, A006530(A053575(n+1))]+1`
-/

namespace A051913.P11362200330223219233
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A053575 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A051913.P11362200330223219233

namespace A051913

/-- `eq[3, A006530(A053575(n+1))]+1` -/
def P11362200330223219233.Spec : Prop :=
  ∀ n, (P11362200330223219233.a n : ℤ) = A051913 (n + 1)

end A051913

/-! ## A051913.P7087668391543828015

`eq[3, A318884(A039649(n+1)-1)]+1`
-/

namespace A051913.P7087668391543828015
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318884 (A039649 (n + 1) - 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A051913.P7087668391543828015

namespace A051913

/-- `eq[3, A318884(A039649(n+1)-1)]+1` -/
def P7087668391543828015.Spec : Prop :=
  ∀ n, (P7087668391543828015.a n : ℤ) = A051913 (n + 1)

end A051913

/-! ## A051913.P17484999796801856922

`eq[3, A006530(A225530(n))]`
-/

namespace A051913.P17484999796801856922
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A225530 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A051913.P17484999796801856922

namespace A051913

/-- `eq[3, A006530(A225530(n))]` -/
def P17484999796801856922.Spec : Prop :=
  ∀ n, (P17484999796801856922.a n : ℤ) = A051913 (n + 1)

end A051913

/-!
# A051915: Numbers k such that 2*k! + 1 is prime.

The programs for A051915, there is no canonical definition to state claims against.
-/

/-! ## A051915.P13739879072216691251

`eq[2, A051888(n)]`
-/

namespace A051915.P13739879072216691251
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051888 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A051915.P13739879072216691251

/-! ## A051915.P3374599963078463888

`lt[A051888(A028310(n)), 3]`
-/

namespace A051915.P3374599963078463888
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051888 (A028310 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A051915.P3374599963078463888

/-! ## A051915.P14932330834569528020

`lt[log(A051888(n)), A054977(n)]`
-/

namespace A051915.P14932330834569528020
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.log (A051888 n : ℝ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054977 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℝ)) n

end

end A051915.P14932330834569528020

/-! ## A051915.P17247215339224299193

`lt[log(A051888(n)), A329684(n)]`
-/

namespace A051915.P17247215339224299193
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.log (A051888 n : ℝ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329684 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℝ)) n

end

end A051915.P17247215339224299193

/-! ## A051915.P8274948797093888912

`lt[A051888(A233583(n+1)), 3]`
-/

namespace A051915.P8274948797093888912
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051888 (A233583 (n + 1)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A051915.P8274948797093888912

/-!
# A051916: The Greek sequence: 2^a * 3^b * 5^c where a = 0,1,2,3,..., b,c in {0,1}, excluding the terms 1,2; that is: (a,b,c) != (0,0,0), (1,0,0).

The programs for A051916, the canonical program `A051916.P9185875128941897584` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A051916 has offset 1).

The definition of A051916 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A051916.P9185875128941897584

`ogf((3+4x+5x^2+6x^3+2x^4+2x^5+2x^6+3x^7)/(1-2x^4))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A051916

/-- `ogf((3+4x+5x^2+6x^3+2x^4+2x^5+2x^6+3x^7)/(1-2x^4))` -/
def P9185875128941897584.Spec : Prop :=
  ∀ n, P9185875128941897584.a n = A051916 (n + 1)

theorem P9185875128941897584.correct : P9185875128941897584.Spec := by
  intro n
  simp only [A051916, Nat.add_sub_cancel]

end A051916

/-! ## A051916.P5730919396332424807

`∪[A070004(n+1), A163978(n+1)]`
-/

namespace A051916.P5730919396332424807
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070004 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163978 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A051916.P5730919396332424807

namespace A051916

/-- `∪[A070004(n+1), A163978(n+1)]` -/
def P5730919396332424807.Spec : Prop :=
  ∀ n, (P5730919396332424807.a n : ℤ) = A051916 (n + 1)

end A051916

/-! ## A051916.P17059523613539162639

`∪[3*A094958(n+1), A094958(n+3)]`
-/

namespace A051916.P17059523613539162639
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A094958 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094958 (n + 3)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A051916.P17059523613539162639

namespace A051916

/-- `∪[3*A094958(n+1), A094958(n+3)]` -/
def P17059523613539162639.Spec : Prop :=
  ∀ n, (P17059523613539162639.a n : ℤ) = A051916 (n + 1)

end A051916

/-! ## A051916.P14448943058579917005

`∩[A003401(n+1), A051037(n+3)]`
-/

namespace A051916.P14448943058579917005
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003401 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051037 (n + 3)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A051916.P14448943058579917005

namespace A051916

/-- `∩[A003401(n+1), A051037(n+3)]` -/
def P14448943058579917005.Spec : Prop :=
  ∀ n, (P14448943058579917005.a n : ℤ) = A051916 (n + 1)

end A051916

/-! ## A051916.P1942771510248266587

`A070814(n+3)/17`
-/

namespace A051916.P1942771510248266587
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A070814 (n + 3) : ℚ) / 17

end

end A051916.P1942771510248266587

namespace A051916

/-- `A070814(n+3)/17` -/
def P1942771510248266587.Spec : Prop :=
  ∀ n, P1942771510248266587.a n = (A051916 (n + 1) : ℚ)

end A051916

/-! ## A051916.P5377040605469561891

`filter[A002473(n+3), A336477(#)]`
-/

namespace A051916.P5377040605469561891
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002473 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A336477 (f1 j).toNat = 1) n)

end

end A051916.P5377040605469561891

namespace A051916

/-- `filter[A002473(n+3), A336477(#)]` -/
def P5377040605469561891.Spec : Prop :=
  ∀ n, P5377040605469561891.a n = A051916 (n + 1)

end A051916

/-! ## A051916.P16908706934163491244

`filter[A029461(n+3), A336477(#)]`
-/

namespace A051916.P16908706934163491244
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029461 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A336477 (f1 j).toNat = 1) n)

end

end A051916.P16908706934163491244

namespace A051916

/-- `filter[A029461(n+3), A336477(#)]` -/
def P16908706934163491244.Spec : Prop :=
  ∀ n, P16908706934163491244.a n = A051916 (n + 1)

end A051916

/-! ## A051916.P8347510591672447008

`filter[A033620(n+3), A336477(#)]`
-/

namespace A051916.P8347510591672447008
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033620 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A336477 (f1 j).toNat = 1) n)

end

end A051916.P8347510591672447008

namespace A051916

/-- `filter[A033620(n+3), A336477(#)]` -/
def P8347510591672447008.Spec : Prop :=
  ∀ n, P8347510591672447008.a n = A051916 (n + 1)

end A051916

/-! ## A051916.P13710149328073158724

`filter[A033637(n+3), A336477(#)]`
-/

namespace A051916.P13710149328073158724
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033637 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A336477 (f1 j).toNat = 1) n)

end

end A051916.P13710149328073158724

namespace A051916

/-- `filter[A033637(n+3), A336477(#)]` -/
def P13710149328073158724.Spec : Prop :=
  ∀ n, P13710149328073158724.a n = A051916 (n + 1)

end A051916

/-! ## A051916.P6443600675982425732

`filter[A051037(n+3), A336477(#)]`
-/

namespace A051916.P6443600675982425732
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051037 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A336477 (f1 j).toNat = 1) n)

end

end A051916.P6443600675982425732

namespace A051916

/-- `filter[A051037(n+3), A336477(#)]` -/
def P6443600675982425732.Spec : Prop :=
  ∀ n, P6443600675982425732.a n = A051916 (n + 1)

end A051916

/-!
# A051917: Inverse of n under Nim (or Conway) multiplication.

The programs for A051917, there is no canonical definition to state claims against.
-/

/-! ## A051917.P17769847882310625816

`A334290(∑[1+n])`
-/

namespace A051917.P17769847882310625816
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334290 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A051917.P17769847882310625816

/-!
# A051918: Start with n, apply k->2k+1 until reach new record prime; sequence gives number of steps needed.

The programs for A051918, there is no canonical definition to state claims against.
-/

/-! ## A051918.P10597996924859396407

`val((A051919(n)+1)/(n+1), 2)`
-/

namespace A051918.P10597996924859396407
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (SequenceMachineLib.roundAway ((A051919 n + 1 : ℚ) / (n + 1 : ℚ))).toNat 2

end

end A051918.P10597996924859396407

/-!
# A051919: Start with n, apply k->2k+1 until reach new record prime; sequence gives record primes.

The programs for A051919, there is no canonical definition to state claims against.
-/

/-! ## A051919.P8230594228760123655

`p?[or(A000124(n), A182939(n))]`
-/

namespace A051919.P8230594228760123655
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000124 n) (A182939 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A051919.P8230594228760123655

/-! ## A051919.P12499189961309410312

`record[A110359(p?[A104694(n+1)])]`
-/

namespace A051919.P12499189961309410312
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104694 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110359 (f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A051919.P12499189961309410312

/-!
# A051920: a(n) = binomial(n, floor(n/2)) + 1.

The programs for A051920, the canonical program `A051920.P2707849764288868979` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A051920 has offset 0).

The definition of A051920 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `C(n, floor(n/2))+1` (program `A051920.P2707849764288868979`, by `A051920.P2707849764288868979.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A051920.P4618431831665796024

`(4*(n-1)*a(n-2)+2*a(n-1)-3*n+3)/(n+1)` with `a(0)=2, a(1)=2`
-/

namespace A051920.P4618431831665796024
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [2, 2] fun n a =>
  ((4 * ((n : ℤ) - 1) : ℚ) * a (n - 2) + 2 * a (n - 1) - (3 * n : ℚ) + 3) / (n + 1 : ℚ)

end

end A051920.P4618431831665796024

namespace A051920

/-- `(4*(n-1)*a(n-2)+2*a(n-1)-3*n+3)/(n+1)` -/
def P4618431831665796024.Spec : Prop :=
  ∀ n, P4618431831665796024.a n = (A051920 n : ℚ)

end A051920

/-! ## A051920.P2707849764288868979

`C(n, floor(n/2))+1`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A051920

/-- `C(n, floor(n/2))+1` -/
def P2707849764288868979.Spec : Prop :=
  ∀ n, (P2707849764288868979.a n : ℤ) = A051920 n

theorem P2707849764288868979.correct : P2707849764288868979.Spec := by
  intro n
  simp only [A051920]

end A051920

/-! ## A051920.P10229012294066597532

`1+A001405(n)`
-/

namespace A051920.P10229012294066597532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A001405 n

end

end A051920.P10229012294066597532

namespace A051920

/-- `1+A001405(n)` -/
def P10229012294066597532.Spec : Prop :=
  ∀ n, P10229012294066597532.a n = A051920 n

/-- Found by the tactic `unfold_references`. -/
theorem P10229012294066597532.correct : P10229012294066597532.Spec := by
  intro n
  simp only [A051920, Nat.add_sub_cancel, A051920.P10229012294066597532.a, A051920.P2707849764288868979.a, A001405, A001405.P5205018418992951678.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A051920

/-! ## A051920.P16105561424502270918

`2+A014495(n)`
-/

namespace A051920.P16105561424502270918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 + A014495 n

end

end A051920.P16105561424502270918

namespace A051920

/-- `2+A014495(n)` -/
def P16105561424502270918.Spec : Prop :=
  ∀ n, P16105561424502270918.a n = A051920 n

/-- Found by the tactic `unfold_references`. -/
theorem P16105561424502270918.correct : P16105561424502270918.Spec := by
  intro n
  simp only [A051920, Nat.add_sub_cancel, A051920.P16105561424502270918.a, A051920.P2707849764288868979.a, A014495, A014495.P8648755420632744383.a, A001405, A001405.P5205018418992951678.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A051920

/-! ## A051920.P10227415772763881617

`A201686(n)+3`
-/

namespace A051920.P10227415772763881617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201686 n + 3

end

end A051920.P10227415772763881617

namespace A051920

/-- `A201686(n)+3` -/
def P10227415772763881617.Spec : Prop :=
  ∀ n, P10227415772763881617.a n = A051920 n

/-- Found by the tactic `unfold_references`. -/
theorem P10227415772763881617.correct : P10227415772763881617.Spec := by
  intro n
  simp only [A051920, Nat.add_sub_cancel, A051920.P10227415772763881617.a, A051920.P2707849764288868979.a, A201686, A201686.P5560453005708353295.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A051920

/-! ## A051920.P8609942495982004501

`abs(A126930(n))+1`
-/

namespace A051920.P8609942495982004501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A126930 n| + 1

end

end A051920.P8609942495982004501

namespace A051920

/-- `abs(A126930(n))+1` -/
def P8609942495982004501.Spec : Prop :=
  ∀ n, P8609942495982004501.a n = A051920 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8609942495982004501.correct : P8609942495982004501.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A051920] [A051920.P8609942495982004501.a, A051920.P2707849764288868979.a] [A126930, A126930.P10974584581349947886.a, A001405, A001405.P5205018418992951678.a]

end A051920

/-! ## A051920.P596159059488542978

`A210736(n+1)+1`
-/

namespace A051920.P596159059488542978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210736 (n + 1) + 1

end

end A051920.P596159059488542978

namespace A051920

/-- `A210736(n+1)+1` -/
def P596159059488542978.Spec : Prop :=
  ∀ n, P596159059488542978.a n = A051920 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P596159059488542978.correct : P596159059488542978.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A051920] [A051920.P596159059488542978.a, A051920.P2707849764288868979.a] [A210736, A210736.P1250447749793702526.a, A001405, A001405.P5205018418992951678.a]

end A051920

/-! ## A051920.P9185257626845856948

`A037952(n-1)+a(n-1)` with `a(0)=2`
-/

namespace A051920.P9185257626845856948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A037952 (n - 1) + a (n - 1)

end

end A051920.P9185257626845856948

namespace A051920

/-- `A037952(n-1)+a(n-1)` -/
def P9185257626845856948.Spec : Prop :=
  ∀ n, P9185257626845856948.a n = A051920 n

end A051920

/-! ## A051920.P13614837269639764639

`A050168(n)+2-a(n-1)` with `a(0)=2`
-/

namespace A051920.P13614837269639764639
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A050168 n + (2 - a (n - 1))

end

end A051920.P13614837269639764639

namespace A051920

/-- `A050168(n)+2-a(n-1)` -/
def P13614837269639764639.Spec : Prop :=
  ∀ n, P13614837269639764639.a n = A051920 n

end A051920

/-! ## A051920.P8327491146069971622

`A395396(n)+A176059(n)`
-/

namespace A051920.P8327491146069971622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A395396 n + A176059 n

end

end A051920.P8327491146069971622

namespace A051920

/-- `A395396(n)+A176059(n)` -/
def P8327491146069971622.Spec : Prop :=
  ∀ n, P8327491146069971622.a n = A051920 n

/-- Found by the tactic `unfold_references`. -/
theorem P8327491146069971622.correct : P8327491146069971622.Spec := by
  intro n
  simp only [A051920, Nat.add_sub_cancel, A051920.P8327491146069971622.a, A051920.P2707849764288868979.a, A176059, A176059.P3242393250982034900.a, A395396, A395396.P11751672268797446085.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A051920

/-! ## A051920.P7112117124305627672

`∏[2*or(1, n)/(n+1)]/2+1`
-/

namespace A051920.P7112117124305627672
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * Nat.lor 1 n : ℚ) / (n + 1 : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (∏ j ∈ Finset.range (n + 1), f1 j) / 2 + 1

end

end A051920.P7112117124305627672

namespace A051920

/-- `∏[2*or(1, n)/(n+1)]/2+1` -/
def P7112117124305627672.Spec : Prop :=
  ∀ n, P7112117124305627672.a n = (A051920 n : ℚ)

end A051920

/-! ## A051920.P5023162793506902336

`A218008(n)/2+2`
-/

namespace A051920.P5023162793506902336
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A218008 n : ℚ) / 2 + 2

end

end A051920.P5023162793506902336

namespace A051920

/-- `A218008(n)/2+2` -/
def P5023162793506902336.Spec : Prop :=
  ∀ n, P5023162793506902336.a n = (A051920 n : ℚ)

end A051920

/-! ## A051920.P5806238377598027452

`Δ[A072100(n+1)]+1`
-/

namespace A051920.P5806238377598027452
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072100 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 1

end

end A051920.P5806238377598027452

namespace A051920

/-- `Δ[A072100(n+1)]+1` -/
def P5806238377598027452.Spec : Prop :=
  ∀ n, P5806238377598027452.a n = A051920 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P5806238377598027452.correct : P5806238377598027452.Spec := by
  sequence_tactic Tactics.window7_closers_references [A051920] [A051920.P5806238377598027452.f1, A051920.P5806238377598027452.a, A051920.P2707849764288868979.a] [A072100, A072100.P14039858533410770621.f1, A072100.P14039858533410770621.a, A001405, A001405.P5205018418992951678.a]

end A051920

/-! ## A051920.P12282572499215749669

`A063886(n+1)/2+1`
-/

namespace A051920.P12282572499215749669
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A063886 (n + 1) : ℚ) / 2 + 1

end

end A051920.P12282572499215749669

namespace A051920

/-- `A063886(n+1)/2+1` -/
def P12282572499215749669.Spec : Prop :=
  ∀ n, P12282572499215749669.a n = (A051920 n : ℚ)

end A051920

/-! ## A051920.P7133028610285378790

`A182027(n+2)/2+1`
-/

namespace A051920.P7133028610285378790
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A182027 (n + 2) : ℚ) / 2 + 1

end

end A051920.P7133028610285378790

namespace A051920

/-- `A182027(n+2)/2+1` -/
def P7133028610285378790.Spec : Prop :=
  ∀ n, P7133028610285378790.a n = (A051920 n : ℚ)

end A051920

/-! ## A051920.P4068948567441336410

`∑[A037952(n)]+2-A037952(n)`
-/

namespace A051920.P4068948567441336410
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037952 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (2 - A037952 n)

end

end A051920.P4068948567441336410

namespace A051920

/-- `∑[A037952(n)]+2-A037952(n)` -/
def P4068948567441336410.Spec : Prop :=
  ∀ n, P4068948567441336410.a n = A051920 n

end A051920

/-! ## A051920.P7551832435394416939

`A000051(n)-A045621(n)`
-/

namespace A051920.P7551832435394416939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000051 n - A045621 n

end

end A051920.P7551832435394416939

namespace A051920

/-- `A000051(n)-A045621(n)` -/
def P7551832435394416939.Spec : Prop :=
  ∀ n, P7551832435394416939.a n = A051920 n

/-- Found by the tactic `unfold_references`. -/
theorem P7551832435394416939.correct : P7551832435394416939.Spec := by
  intro n
  simp only [A051920, Nat.add_sub_cancel, A051920.P7551832435394416939.a, A051920.P2707849764288868979.a, A000051, A000051.P14067217022188782580.a, A045621, A045621.P8822809560474784251.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A051920

/-! ## A051920.P9583848195374421885

`A261681(n)-A000918(n)`
-/

namespace A051920.P9583848195374421885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261681 n - A000918 n

end

end A051920.P9583848195374421885

namespace A051920

/-- `A261681(n)-A000918(n)` -/
def P9583848195374421885.Spec : Prop :=
  ∀ n, P9583848195374421885.a n = A051920 n

/-- Found by the tactic `unfold_references`. -/
theorem P9583848195374421885.correct : P9583848195374421885.Spec := by
  intro n
  simp only [A051920, Nat.add_sub_cancel, A051920.P9583848195374421885.a, A051920.P2707849764288868979.a, A000918, A000918.P14329454465793069288.a, A261681, A261681.P9750562906251385611.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A051920

/-! ## A051920.P11897639612920880034

`A100071(n+1)/(n+1)+1`
-/

namespace A051920.P11897639612920880034
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A100071 (n + 1) : ℚ) / (n + 1 : ℚ) + 1

end

end A051920.P11897639612920880034

namespace A051920

/-- `A100071(n+1)/(n+1)+1` -/
def P11897639612920880034.Spec : Prop :=
  ∀ n, P11897639612920880034.a n = (A051920 n : ℚ)

end A051920

/-! ## A051920.P6809586416639423490

`(A107231(n)+A000217(n+1))/A000217(n+1)`
-/

namespace A051920.P6809586416639423490
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A107231 n + A000217 (n + 1) : ℚ) / (A000217 (n + 1) : ℚ)

end

end A051920.P6809586416639423490

namespace A051920

/-- `(A107231(n)+A000217(n+1))/A000217(n+1)` -/
def P6809586416639423490.Spec : Prop :=
  ∀ n, P6809586416639423490.a n = (A051920 n : ℚ)

end A051920

/-!
# A051923: Partial sums of A051836.

The programs for A051923, the canonical program `A051923.P16927411281699274646` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A051923 has offset 0).

The definition of A051923 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A051923.P16927411281699274646

`C(n+5, 5)*(n+2)/2`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A051923

/-- `C(n+5, 5)*(n+2)/2` -/
def P16927411281699274646.Spec : Prop :=
  ∀ n, P16927411281699274646.a n = (A051923 n : ℚ)

end A051923

/-! ## A051923.P4352609537940390711

`ogf((1+2x)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`
-/

namespace A051923.P4352609537940390711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2] [1, -7, 21, -35, 35, -21, 7, -1] n

end

end A051923.P4352609537940390711

namespace A051923

/-- `ogf((1+2x)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P4352609537940390711.Spec : Prop :=
  ∀ n, P4352609537940390711.a n = A051923 n

end A051923

/-! ## A051923.P13688174495935408011

`∑[∑[∑[∑[∑[3*n+1]]]]]`
-/

namespace A051923.P13688174495935408011
noncomputable section

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n + 1

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f5 j

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051923.P13688174495935408011

namespace A051923

/-- `∑[∑[∑[∑[∑[3*n+1]]]]]` -/
def P13688174495935408011.Spec : Prop :=
  ∀ n, (P13688174495935408011.a n : ℤ) = A051923 n

end A051923

/-! ## A051923.P11090125032618013430

`(n/2+1)*C(n+5, 5)`
-/

namespace A051923.P11090125032618013430
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℚ) / 2 + 1) * (Nat.choose (n + 5) 5 : ℚ)

end

end A051923.P11090125032618013430

namespace A051923

/-- `(n/2+1)*C(n+5, 5)` -/
def P11090125032618013430.Spec : Prop :=
  ∀ n, P11090125032618013430.a n = (A051923 n : ℚ)

end A051923

/-! ## A051923.P16829281462065773345

`∑[∑[∑[∑[∑[a(n-1)+3]]]]]` with `a(0)=1`
-/

namespace A051923.P16829281462065773345
noncomputable section

def f5 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f5 =>
  f5 (n - 1) + 3

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f5 j

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051923.P16829281462065773345

namespace A051923

/-- `∑[∑[∑[∑[∑[a(n-1)+3]]]]]` -/
def P16829281462065773345.Spec : Prop :=
  ∀ n, (P16829281462065773345.a n : ℤ) = A051923 n

end A051923

/-! ## A051923.P4474387774293614947

`((n+3)²+n+1)*a(n-1)/n/(n+1)` with `a(0)=1`
-/

namespace A051923.P4474387774293614947
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  ((n + 3) ^ 2 + (n + 1) : ℚ) * (a (n - 1) / (n : ℚ)) / (n + 1 : ℚ)

end

end A051923.P4474387774293614947

namespace A051923

/-- `((n+3)²+n+1)*a(n-1)/n/(n+1)` -/
def P4474387774293614947.Spec : Prop :=
  ∀ n, P4474387774293614947.a n = (A051923 n : ℚ)

end A051923

/-! ## A051923.P17442762903206934009

`A027801(n+1)/5`
-/

namespace A051923.P17442762903206934009
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A027801 (n + 1) : ℚ) / 5

end

end A051923.P17442762903206934009

namespace A051923

/-- `A027801(n+1)/5` -/
def P17442762903206934009.Spec : Prop :=
  ∀ n, P17442762903206934009.a n = (A051923 n : ℚ)

end A051923

/-! ## A051923.P12061531677859804031

`A107417(n)/(n+1)`
-/

namespace A051923.P12061531677859804031
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A107417 n : ℚ) / (n + 1 : ℚ)

end

end A051923.P12061531677859804031

namespace A051923

/-- `A107417(n)/(n+1)` -/
def P12061531677859804031.Spec : Prop :=
  ∀ n, P12061531677859804031.a n = (A051923 n : ℚ)

end A051923

/-! ## A051923.P6008303657899937498

`A271663(n)+a(n-2)` with `a(0)=1, a(1)=9`
-/

namespace A051923.P6008303657899937498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 9] fun n a =>
  A271663 n + a (n - 2)

end

end A051923.P6008303657899937498

namespace A051923

/-- `A271663(n)+a(n-2)` -/
def P6008303657899937498.Spec : Prop :=
  ∀ n, P6008303657899937498.a n = A051923 n

end A051923

/-! ## A051923.P15404296015394629075

`A213563(n+1)-a(n-1)` with `a(0)=1`
-/

namespace A051923.P15404296015394629075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A213563 (n + 1) - a (n - 1)

end

end A051923.P15404296015394629075

namespace A051923

/-- `A213563(n+1)-a(n-1)` -/
def P15404296015394629075.Spec : Prop :=
  ∀ n, P15404296015394629075.a n = A051923 n

end A051923

/-! ## A051923.P13994179471008242582

`A027811(n+1)/A020715(n)`
-/

namespace A051923.P13994179471008242582
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A027811 (n + 1) : ℚ) / (A020715 n : ℚ)

end

end A051923.P13994179471008242582

namespace A051923

/-- `A027811(n+1)/A020715(n)` -/
def P13994179471008242582.Spec : Prop :=
  ∀ n, P13994179471008242582.a n = (A051923 n : ℚ)

end A051923

/-! ## A051923.P2351567586294770841

`2*A166189(n)-A001753(n)`
-/

namespace A051923.P2351567586294770841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A166189 n - A001753 n

end

end A051923.P2351567586294770841

namespace A051923

/-- `2*A166189(n)-A001753(n)` -/
def P2351567586294770841.Spec : Prop :=
  ∀ n, P2351567586294770841.a n = A051923 n

end A051923

/-! ## A051923.P10464130946820341184

`A271035(n+1)%A253943(n+5)`
-/

namespace A051923.P10464130946820341184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A271035 (n + 1)) (A253943 (n + 5))

end

end A051923.P10464130946820341184

namespace A051923

/-- `A271035(n+1)%A253943(n+5)` -/
def P10464130946820341184.Spec : Prop :=
  ∀ n, P10464130946820341184.a n = A051923 n

end A051923

/-! ## A051923.P16796030076420866548

`(A101094(n+1)+A005585(n+1))/2`
-/

namespace A051923.P16796030076420866548
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A101094 (n + 1) + A005585 (n + 1) : ℚ) / 2

end

end A051923.P16796030076420866548

namespace A051923

/-- `(A101094(n+1)+A005585(n+1))/2` -/
def P16796030076420866548.Spec : Prop :=
  ∀ n, P16796030076420866548.a n = (A051923 n : ℚ)

end A051923

/-! ## A051923.P5357198725791018200

`A005585(n+1)+A006542(n+4)-A040977(n)`
-/

namespace A051923.P5357198725791018200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005585 (n + 1) + (A006542 (n + 4) - A040977 n)

end

end A051923.P5357198725791018200

namespace A051923

/-- `A005585(n+1)+A006542(n+4)-A040977(n)` -/
def P5357198725791018200.Spec : Prop :=
  ∀ n, P5357198725791018200.a n = A051923 n

end A051923

/-! ## A051923.P9326865362520753220

`A051836(n+1)+a(n-1)` with `a(0)=1`
-/

namespace A051923.P9326865362520753220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A051836 (n + 1) + a (n - 1)

end

end A051923.P9326865362520753220

namespace A051923

/-- `A051836(n+1)+a(n-1)` -/
def P9326865362520753220.Spec : Prop :=
  ∀ n, P9326865362520753220.a n = A051923 n

end A051923

/-! ## A051923.P9529581577165910339

`A004302(n+1)/A119771(n+1)*A027810(n)`
-/

namespace A051923.P9529581577165910339
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004302 (n + 1) : ℚ) / (A119771 (n + 1) : ℚ) * (A027810 n : ℚ)

end

end A051923.P9529581577165910339

namespace A051923

/-- `A004302(n+1)/A119771(n+1)*A027810(n)` -/
def P9529581577165910339.Spec : Prop :=
  ∀ n, P9529581577165910339.a n = (A051923 n : ℚ)

end A051923

/-! ## A051923.P15256972932705459443

`(A299337(2*n)+A299336(2*n))/2`
-/

namespace A051923.P15256972932705459443
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A299337 (2 * n) + A299336 (2 * n) : ℚ) / 2

end

end A051923.P15256972932705459443

namespace A051923

/-- `(A299337(2*n)+A299336(2*n))/2` -/
def P15256972932705459443.Spec : Prop :=
  ∀ n, P15256972932705459443.a n = (A051923 n : ℚ)

end A051923

/-! ## A051923.P10411359083023204576

`(A060099(2*n+1)-A299337(2*n+1))/2`
-/

namespace A051923.P10411359083023204576
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A060099 (2 * n + 1) - A299337 (2 * n + 1) : ℚ) / 2

end

end A051923.P10411359083023204576

namespace A051923

/-- `(A060099(2*n+1)-A299337(2*n+1))/2` -/
def P10411359083023204576.Spec : Prop :=
  ∀ n, P10411359083023204576.a n = (A051923 n : ℚ)

end A051923

/-! ## A051923.P4467059184883902994

`A391045(∑[n+3])`
-/

namespace A051923.P4467059184883902994
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391045 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A051923.P4467059184883902994

namespace A051923

/-- `A391045(∑[n+3])` -/
def P4467059184883902994.Spec : Prop :=
  ∀ n, P4467059184883902994.a n = A051923 n

end A051923

/-!
# A051924: a(n) = binomial(2*n,n) - binomial(2*n-2,n-1); or (3n-2)*C(n-1), where C = Catalan numbers (A000108).

The programs for A051924, the canonical program `A051924.P18005250198217998116` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A051924 has offset 1).

The definition of A051924 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `C(2*(n+1), n+1)-C(2*(n+1)-2, n)` (program `A051924.P18005250198217998116`, by `A051924.P18005250198217998116.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A051924.P8102808700337142797

`A001700(n)+A001791(n)`
-/

namespace A051924.P8102808700337142797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001700 n + A001791 n

end

end A051924.P8102808700337142797

namespace A051924

/-- `A001700(n)+A001791(n)` -/
def P8102808700337142797.Spec : Prop :=
  ∀ n, P8102808700337142797.a n = A051924 (n + 1)

end A051924

/-! ## A051924.P16957792809227723861

`2*(3*(n+1)-2)*(2*(n+1)-3)*a(n-1)/((n+1)*(3*(n+1)-5))` with `a(0)=1`
-/

namespace A051924.P16957792809227723861
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (2 * ((3 * (n + 1) : ℤ) - 2) * ((2 * (n + 1) : ℤ) - 3) : ℚ) * a (n - 1) / ((n + 1 : ℤ) * ((3 * (n + 1) : ℤ) - 5) : ℚ)

end

end A051924.P16957792809227723861

namespace A051924

/-- `2*(3*(n+1)-2)*(2*(n+1)-3)*a(n-1)/((n+1)*(3*(n+1)-5))` -/
def P16957792809227723861.Spec : Prop :=
  ∀ n, P16957792809227723861.a n = (A051924 (n + 1) : ℚ)

end A051924

/-! ## A051924.P18015914879417444512

`C(2*n, n)+2*∑{#}[n-1, C(n+#, #)]`
-/

namespace A051924.P18015914879417444512
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 * n) n + 2 * (∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose (n + k) k)

end

end A051924.P18015914879417444512

namespace A051924

/-- `C(2*n, n)+2*∑{#}[n-1, C(n+#, #)]` -/
def P18015914879417444512.Spec : Prop :=
  ∀ n, (P18015914879417444512.a n : ℤ) = A051924 (n + 1)

end A051924

/-! ## A051924.P8882444474392026478

`C(2*(n+1)-2, n+1)+C(2*(n+1)-1, n)`
-/

namespace A051924.P8882444474392026478
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ((2 * (n + 1) : ℤ) - 2).toNat (n + 1) + Nat.choose ((2 * (n + 1) : ℤ) - 1).toNat n

end

end A051924.P8882444474392026478

namespace A051924

/-- `C(2*(n+1)-2, n+1)+C(2*(n+1)-1, n)` -/
def P8882444474392026478.Spec : Prop :=
  ∀ n, (P8882444474392026478.a n : ℤ) = A051924 (n + 1)

end A051924

/-! ## A051924.P18005250198217998116

`C(2*(n+1), n+1)-C(2*(n+1)-2, n)`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A051924

/-- `C(2*(n+1), n+1)-C(2*(n+1)-2, n)` -/
def P18005250198217998116.Spec : Prop :=
  ∀ n, P18005250198217998116.a n = A051924 (n + 1)

theorem P18005250198217998116.correct : P18005250198217998116.Spec := by
  intro n
  simp only [A051924, Nat.add_sub_cancel]

end A051924

/-! ## A051924.P17693160047199319494

`A051597(C(2*n+1, 2)+n)`
-/

namespace A051924.P17693160047199319494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051597 (Nat.choose (2 * n + 1) 2 + n)

end

end A051924.P17693160047199319494

namespace A051924

/-- `A051597(C(2*n+1, 2)+n)` -/
def P17693160047199319494.Spec : Prop :=
  ∀ n, P17693160047199319494.a n = A051924 (n + 1)

end A051924

/-! ## A051924.P3373405702206002707

`Δ[(4-2/n)*a(n-1)]` with `a(0)=1`
-/

namespace A051924.P3373405702206002707
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f1 =>
  (4 - 2 / (n : ℚ)) * f1 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A051924.P3373405702206002707

namespace A051924

/-- `Δ[(4-2/n)*a(n-1)]` -/
def P3373405702206002707.Spec : Prop :=
  ∀ n, P3373405702206002707.a n = (A051924 (n + 1) : ℚ)

end A051924

/-! ## A051924.P1753070884510377175

`Δ[2*(2-n^(-1))*a(n-1)]` with `a(0)=1`
-/

namespace A051924.P1753070884510377175
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f1 =>
  2 * ((2 - (n : ℚ) ^ (-1 : ℤ)) * f1 (n - 1))

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A051924.P1753070884510377175

namespace A051924

/-- `Δ[2*(2-n^(-1))*a(n-1)]` -/
def P1753070884510377175.Spec : Prop :=
  ∀ n, P1753070884510377175.a n = (A051924 (n + 1) : ℚ)

end A051924

/-! ## A051924.P10327568977000368022

`∑{#}[n, C(n, #)²+2*C(n, #)*C(n, #+1)]`
-/

namespace A051924.P10327568977000368022
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k ^ 2 + 2 * Nat.choose n k * Nat.choose n (k + 1))

end

end A051924.P10327568977000368022

namespace A051924

/-- `∑{#}[n, C(n, #)²+2*C(n, #)*C(n, #+1)]` -/
def P10327568977000368022.Spec : Prop :=
  ∀ n, (P10327568977000368022.a n : ℤ) = A051924 (n + 1)

end A051924

/-! ## A051924.P3515106659851948705

`Δ[A000984(n)]`
-/

namespace A051924.P3515106659851948705
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000984 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A051924.P3515106659851948705

namespace A051924

/-- `Δ[A000984(n)]` -/
def P3515106659851948705.Spec : Prop :=
  ∀ n, P3515106659851948705.a n = A051924 (n + 1)

end A051924

/-! ## A051924.P4150004639642595730

`A026010(2*n)`
-/

namespace A051924.P4150004639642595730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026010 (2 * n)

end

end A051924.P4150004639642595730

namespace A051924

/-- `A026010(2*n)` -/
def P4150004639642595730.Spec : Prop :=
  ∀ n, P4150004639642595730.a n = A051924 (n + 1)

end A051924

/-! ## A051924.P2836110922016110710

`A337499(2*n)`
-/

namespace A051924.P2836110922016110710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337499 (2 * n)

end

end A051924.P2836110922016110710

namespace A051924

/-- `A337499(2*n)` -/
def P2836110922016110710.Spec : Prop :=
  ∀ n, P2836110922016110710.a n = A051924 (n + 1)

end A051924

/-! ## A051924.P436159109731746837

`Δ[record[A081668(n)]]`
-/

namespace A051924.P436159109731746837
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081668 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A051924.P436159109731746837

namespace A051924

/-- `Δ[record[A081668(n)]]` -/
def P436159109731746837.Spec : Prop :=
  ∀ n, P436159109731746837.a n = A051924 (n + 1)

end A051924

/-! ## A051924.P14739220678011582992

`Δ[record[A089849(n)]]`
-/

namespace A051924.P14739220678011582992
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089849 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A051924.P14739220678011582992

namespace A051924

/-- `Δ[record[A089849(n)]]` -/
def P14739220678011582992.Spec : Prop :=
  ∀ n, P14739220678011582992.a n = A051924 (n + 1)

end A051924

/-! ## A051924.P3489810524980918829

`Δ[record[A126869(n)]]`
-/

namespace A051924.P3489810524980918829
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126869 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A051924.P3489810524980918829

namespace A051924

/-- `Δ[record[A126869(n)]]` -/
def P3489810524980918829.Spec : Prop :=
  ∀ n, P3489810524980918829.a n = A051924 (n + 1)

end A051924

/-! ## A051924.P6073808375339349447

`Δ[record[A126930(n)]]`
-/

namespace A051924.P6073808375339349447
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126930 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A051924.P6073808375339349447

namespace A051924

/-- `Δ[record[A126930(n)]]` -/
def P6073808375339349447.Spec : Prop :=
  ∀ n, P6073808375339349447.a n = A051924 (n + 1)

end A051924

/-! ## A051924.P2383815730573208513

`Δ[record[A241543(n)]]`
-/

namespace A051924.P2383815730573208513
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241543 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A051924.P2383815730573208513

namespace A051924

/-- `Δ[record[A241543(n)]]` -/
def P2383815730573208513.Spec : Prop :=
  ∀ n, P2383815730573208513.a n = A051924 (n + 1)

end A051924

/-! ## A051924.P14674281766704739283

`Δ[A045992(n)]+1`
-/

namespace A051924.P14674281766704739283
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045992 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 1

end

end A051924.P14674281766704739283

namespace A051924

/-- `Δ[A045992(n)]+1` -/
def P14674281766704739283.Spec : Prop :=
  ∀ n, P14674281766704739283.a n = A051924 (n + 1)

end A051924

/-! ## A051924.P658396542645509811

`Δ[A323230(n+1)]`
-/

namespace A051924.P658396542645509811
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323230 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A051924.P658396542645509811

namespace A051924

/-- `Δ[A323230(n+1)]` -/
def P658396542645509811.Spec : Prop :=
  ∀ n, P658396542645509811.a n = A051924 (n + 1)

end A051924

/-!
# A051925: a(n) = n*(2*n+5)*(n-1)/6.

The programs for A051925, the canonical program `A051925.P17489283095479781563` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A051925 has offset 0).

The definition of A051925 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(2*n+5)*(n-1)/6` (program `A051925.P5089752500371591700`, by `A051925.P5089752500371591700.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A051925.P1929032632957290394

`ogf((3x^2-x^3)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A051925.P1929032632957290394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 3, -1] [1, -4, 6, -4, 1] n

end

end A051925.P1929032632957290394

namespace A051925

/-- `ogf((3x^2-x^3)/(1-4x+6x^2-4x^3+x^4))` -/
def P1929032632957290394.Spec : Prop :=
  ∀ n, P1929032632957290394.a n = A051925 n

/-- Found by the tactic `generating_function`. -/
theorem P1929032632957290394.correct : P1929032632957290394.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A051925, Nat.add_sub_cancel, A051925.P1929032632957290394.a, A051925.P17489283095479781563.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A051925

/-! ## A051925.P5089752500371591700

`n*(2*n+5)*(n-1)/6`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A051925.P5089752500371591700
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n * (2 * n + 5) : ℤ) * ((n : ℤ) - 1) : ℚ) / 6

end

end A051925.P5089752500371591700

namespace A051925

/-- `n*(2*n+5)*(n-1)/6` -/
def P5089752500371591700.Spec : Prop :=
  ∀ n, P5089752500371591700.a n = (A051925 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P5089752500371591700.correct : P5089752500371591700.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A051925, Nat.add_sub_cancel, A051925.P5089752500371591700.a, A051925.P17489283095479781563.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A051925, Nat.add_sub_cancel, A051925.P5089752500371591700.a, A051925.P17489283095479781563.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A051925

/-! ## A051925.P17489283095479781563

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=0, a(1)=0, a(2)=3, a(3)=11`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A051925

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P17489283095479781563.Spec : Prop :=
  ∀ n, P17489283095479781563.a n = A051925 n

theorem P17489283095479781563.correct : P17489283095479781563.Spec := by
  intro n
  simp only [A051925]

end A051925

/-! ## A051925.P999715800708364953

`A000330(n)-n`
-/

namespace A051925.P999715800708364953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000330 n - (n : ℤ)

end

end A051925.P999715800708364953

namespace A051925

/-- `A000330(n)-n` -/
def P999715800708364953.Spec : Prop :=
  ∀ n, P999715800708364953.a n = A051925 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P999715800708364953.correct : P999715800708364953.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A051925] [A051925.P999715800708364953.a, A051925.P17489283095479781563.a] [A000330, A000330.P6574240937923917945.a]

end A051925

/-! ## A051925.P7102964496399670459

`∑[row(C(n², 2))]`
-/

namespace A051925.P7102964496399670459
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (Nat.choose (n ^ 2) 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051925.P7102964496399670459

namespace A051925

/-- `∑[row(C(n², 2))]` -/
def P7102964496399670459.Spec : Prop :=
  ∀ n, (P7102964496399670459.a n : ℤ) = A051925 n

end A051925

/-! ## A051925.P2586918677430810975

`∑[or(n², char[1])]-n`
-/

namespace A051925.P2586918677430810975
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor (n ^ 2) (if ∃ j, f2 j = n then 1 else 0)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (n : ℤ)

end

end A051925.P2586918677430810975

namespace A051925

/-- `∑[or(n², char[1])]-n` -/
def P2586918677430810975.Spec : Prop :=
  ∀ n, P2586918677430810975.a n = A051925 n

end A051925

/-! ## A051925.P12919609174605863838

`∑[n^ceil(atan(n))-1]`
-/

namespace A051925.P12919609174605863838
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) ^ (⌈Real.arctan (n : ℝ)⌉ : ℤ) - 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051925.P12919609174605863838

namespace A051925

/-- `∑[n^ceil(atan(n))-1]` -/
def P12919609174605863838.Spec : Prop :=
  ∀ n, P12919609174605863838.a n = (A051925 n : ℚ)

end A051925

/-! ## A051925.P258464698480292819

`∑[floor(n^3*acot(n))]`
-/

namespace A051925.P258464698480292819
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n ^ 3 : ℝ) * SequenceMachineLib.acot (n : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051925.P258464698480292819

namespace A051925

/-- `∑[floor(n^3*acot(n))]` -/
def P258464698480292819.Spec : Prop :=
  ∀ n, P258464698480292819.a n = A051925 n

end A051925

/-! ## A051925.P1192770838871230347

`∑[floor(n*(n-acot(n)))]`
-/

namespace A051925.P1192770838871230347
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) * ((n : ℝ) - SequenceMachineLib.acot (n : ℝ))⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051925.P1192770838871230347

namespace A051925

/-- `∑[floor(n*(n-acot(n)))]` -/
def P1192770838871230347.Spec : Prop :=
  ∀ n, P1192770838871230347.a n = A051925 n

end A051925

/-! ## A051925.P5658876882183887737

`∑[round(n*(n-acot(n)))]`
-/

namespace A051925.P5658876882183887737
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((n : ℝ) * ((n : ℝ) - SequenceMachineLib.acot (n : ℝ)))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051925.P5658876882183887737

namespace A051925

/-- `∑[round(n*(n-acot(n)))]` -/
def P5658876882183887737.Spec : Prop :=
  ∀ n, P5658876882183887737.a n = A051925 n

end A051925

/-! ## A051925.P8735949823107955231

`∑[floor((n²*acot(n))²)]`
-/

namespace A051925.P8735949823107955231
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((n ^ 2 : ℝ) * SequenceMachineLib.acot (n : ℝ)) ^ 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051925.P8735949823107955231

namespace A051925

/-- `∑[floor((n²*acot(n))²)]` -/
def P8735949823107955231.Spec : Prop :=
  ∀ n, P8735949823107955231.a n = A051925 n

end A051925

/-! ## A051925.P1045095725584439339

`a(n-1)+n²-1` with `a(0)=0`
-/

namespace A051925.P1045095725584439339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + ((n ^ 2 : ℤ) - 1)

end

end A051925.P1045095725584439339

namespace A051925

/-- `a(n-1)+n²-1` -/
def P1045095725584439339.Spec : Prop :=
  ∀ n, P1045095725584439339.a n = A051925 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1045095725584439339.correct : P1045095725584439339.Spec := by
  sequence_tactic Tactics.keepers_merged [A051925] [A051925.P1045095725584439339.a, A051925.P17489283095479781563.a] []

end A051925

/-! ## A051925.P12420320266000652930

`n²-(1-a(n-1))` with `a(0)=0`
-/

namespace A051925.P12420320266000652930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (n ^ 2 : ℤ) - (1 - a (n - 1))

end

end A051925.P12420320266000652930

namespace A051925

/-- `n²-(1-a(n-1))` -/
def P12420320266000652930.Spec : Prop :=
  ∀ n, P12420320266000652930.a n = A051925 n

/-- Found by the tactic `keepers_merged`. -/
theorem P12420320266000652930.correct : P12420320266000652930.Spec := by
  sequence_tactic Tactics.keepers_merged [A051925] [A051925.P12420320266000652930.a, A051925.P17489283095479781563.a] []

end A051925

/-! ## A051925.P8931442685126506423

`∑[n^(2%(n+1))-1]`
-/

namespace A051925.P8931442685126506423
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ (2 % (n + 1)) : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051925.P8931442685126506423

namespace A051925

/-- `∑[n^(2%(n+1))-1]` -/
def P8931442685126506423.Spec : Prop :=
  ∀ n, P8931442685126506423.a n = A051925 n

end A051925

/-! ## A051925.P8132142979802842779

`Δ[(n+3)/2*C(n, 3)]`
-/

namespace A051925.P8132142979802842779
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 3 : ℚ) / 2 * (Nat.choose n 3 : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A051925.P8132142979802842779

namespace A051925

/-- `Δ[(n+3)/2*C(n, 3)]` -/
def P8132142979802842779.Spec : Prop :=
  ∀ n, P8132142979802842779.a n = (A051925 n : ℚ)

end A051925

/-! ## A051925.P1953544518018527141

`∑[(2*n²)%(n²+1)]`
-/

namespace A051925.P1953544518018527141
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n ^ 2 % (n ^ 2 + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051925.P1953544518018527141

namespace A051925

/-- `∑[(2*n²)%(n²+1)]` -/
def P1953544518018527141.Spec : Prop :=
  ∀ n, (P1953544518018527141.a n : ℤ) = A051925 n

end A051925

/-! ## A051925.P4464351422602159433

`∑[∑[a(n-1)+2]]` with `a(0)=0, a(1)=0, a(2)=3`
-/

namespace A051925.P4464351422602159433
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 3] fun n f2 =>
  f2 (n - 1) + 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051925.P4464351422602159433

namespace A051925

/-- `∑[∑[a(n-1)+2]]` -/
def P4464351422602159433.Spec : Prop :=
  ∀ n, (P4464351422602159433.a n : ℤ) = A051925 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4464351422602159433.correct : P4464351422602159433.Spec := by
  sequence_tactic Tactics.keepers_merged [A051925] [A051925.P4464351422602159433.f2, A051925.P4464351422602159433.f1, A051925.P4464351422602159433.a, A051925.P17489283095479781563.a] []

end A051925

/-! ## A051925.P17425200291284319174

`2*C(n+1, 3)+C(n, 2)`
-/

namespace A051925.P17425200291284319174
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * Nat.choose (n + 1) 3 + Nat.choose n 2

end

end A051925.P17425200291284319174

namespace A051925

/-- `2*C(n+1, 3)+C(n, 2)` -/
def P17425200291284319174.Spec : Prop :=
  ∀ n, (P17425200291284319174.a n : ℤ) = A051925 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17425200291284319174.correct : P17425200291284319174.Spec := by
  sequence_tactic Tactics.keepers_merged [A051925] [A051925.P17425200291284319174.a, A051925.P17489283095479781563.a] []

end A051925

/-! ## A051925.P2735731658742250195

`1-∑[∑[a(n-1)-2]]` with `a(0)=1`
-/

namespace A051925.P2735731658742250195
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f2 =>
  f2 (n - 1) - 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051925.P2735731658742250195

namespace A051925

/-- `1-∑[∑[a(n-1)-2]]` -/
def P2735731658742250195.Spec : Prop :=
  ∀ n, P2735731658742250195.a n = A051925 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2735731658742250195.correct : P2735731658742250195.Spec := by
  sequence_tactic Tactics.keepers_merged [A051925] [A051925.P2735731658742250195.f2, A051925.P2735731658742250195.f1, A051925.P2735731658742250195.a, A051925.P17489283095479781563.a] []

end A051925

/-! ## A051925.P14076431781743142272

`n*n+a(n-1)-1` with `a(0)=0`
-/

namespace A051925.P14076431781743142272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (n * n : ℤ) + (a (n - 1) - 1)

end

end A051925.P14076431781743142272

namespace A051925

/-- `n*n+a(n-1)-1` -/
def P14076431781743142272.Spec : Prop :=
  ∀ n, P14076431781743142272.a n = A051925 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14076431781743142272.correct : P14076431781743142272.Spec := by
  sequence_tactic Tactics.keepers_merged [A051925] [A051925.P14076431781743142272.a, A051925.P17489283095479781563.a] []

end A051925

/-!
# A051926: Number of independent sets of nodes in graph C_4 X P_n (n>2).

The programs for A051926, the canonical program `A051926.P15553188178051803573` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A051926 has offset 0).

The definition of A051926 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A051926.P3960090728054763063

`ogf((1+2x-x^2)/(1-5x-x^2+x^3))`
-/

namespace A051926.P3960090728054763063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, -1] [1, -5, -1, 1] n

end

end A051926.P3960090728054763063

namespace A051926

/-- `ogf((1+2x-x^2)/(1-5x-x^2+x^3))` -/
def P3960090728054763063.Spec : Prop :=
  ∀ n, P3960090728054763063.a n = A051926 n

/-- Found by the tactic `generating_function`. -/
theorem P3960090728054763063.correct : P3960090728054763063.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A051926, Nat.add_sub_cancel, A051926.P3960090728054763063.a, A051926.P15553188178051803573.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A051926

/-! ## A051926.P15553188178051803573

`5*a(n-1)+a(n-2)-a(n-3)` with `a(0)=1, a(1)=7, a(2)=35`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A051926

/-- `5*a(n-1)+a(n-2)-a(n-3)` -/
def P15553188178051803573.Spec : Prop :=
  ∀ n, P15553188178051803573.a n = A051926 n

theorem P15553188178051803573.correct : P15553188178051803573.Spec := by
  intro n
  simp only [A051926]

end A051926

/-! ## A051926.P17020870228980112377

`record[A286513(∑[n]+4)]`
-/

namespace A051926.P17020870228980112377
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286513 (∑ j ∈ Finset.range (n + 1), f2 j + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A051926.P17020870228980112377

namespace A051926

/-- `record[A286513(∑[n]+4)]` -/
def P17020870228980112377.Spec : Prop :=
  ∀ n, P17020870228980112377.a n = A051926 n

end A051926

/-! ## A051926.P2797949644488784074

`A286513(∑[n+2]+5)`
-/

namespace A051926.P2797949644488784074
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286513 (∑ j ∈ Finset.range (n + 1), f1 j + 5)

end

end A051926.P2797949644488784074

namespace A051926

/-- `A286513(∑[n+2]+5)` -/
def P2797949644488784074.Spec : Prop :=
  ∀ n, P2797949644488784074.a n = A051926 n

end A051926

/-! ## A051926.P10786205456089952388

`record[A286513(n+4)/A286513(n+1)]`
-/

namespace A051926.P10786205456089952388
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A286513 (n + 4) : ℚ) / (A286513 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A051926.P10786205456089952388

namespace A051926

/-- `record[A286513(n+4)/A286513(n+1)]` -/
def P10786205456089952388.Spec : Prop :=
  ∀ n, P10786205456089952388.a n = (A051926 n : ℚ)

end A051926

/-!
# A051927: Number of independent vertex sets in the n-prism graph Y_n = K_2 X C_n (n > 2).

The programs for A051927, the canonical program `A051927.P9074890548432425938` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A051927 has offset 0).

The definition of A051927 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A051927.P6450205346699116411

`ogf((3-2x-3x^2)/(1-x-3x^2-x^3))`
-/

namespace A051927.P6450205346699116411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -2, -3] [1, -1, -3, -1] n

end

end A051927.P6450205346699116411

namespace A051927

/-- `ogf((3-2x-3x^2)/(1-x-3x^2-x^3))` -/
def P6450205346699116411.Spec : Prop :=
  ∀ n, P6450205346699116411.a n = A051927 n

/-- Found by the tactic `generating_function`. -/
theorem P6450205346699116411.correct : P6450205346699116411.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A051927, Nat.add_sub_cancel, A051927.P6450205346699116411.a, A051927.P9074890548432425938.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A051927

/-! ## A051927.P9074890548432425938

`a(n-1)+3*a(n-2)+a(n-3)` with `a(0)=3, a(1)=1, a(2)=7`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A051927

/-- `a(n-1)+3*a(n-2)+a(n-3)` -/
def P9074890548432425938.Spec : Prop :=
  ∀ n, (P9074890548432425938.a n : ℤ) = A051927 n

theorem P9074890548432425938.correct : P9074890548432425938.Spec := by
  intro n
  simp only [A051927]

end A051927

/-! ## A051927.P11449772338048897779

`A002203(n)+(-1)^n`
-/

namespace A051927.P11449772338048897779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002203 n + (-1) ^ n

end

end A051927.P11449772338048897779

namespace A051927

/-- `A002203(n)+(-1)^n` -/
def P11449772338048897779.Spec : Prop :=
  ∀ n, P11449772338048897779.a n = A051927 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11449772338048897779.correct : P11449772338048897779.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A051927] [A051927.P11449772338048897779.a, A051927.P9074890548432425938.a] [A002203, A002203.P17775519618444720850.a]

end A051927

/-! ## A051927.P5792444033142810095

`(-1)^n+(1-sqrt(2))^n+(1+sqrt(2))^n`
-/

namespace A051927.P5792444033142810095
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((-1) ^ n : ℝ) + (1 - Real.sqrt (2 : ℝ)) ^ n + (1 + Real.sqrt (2 : ℝ)) ^ n

end

end A051927.P5792444033142810095

namespace A051927

/-- `(-1)^n+(1-sqrt(2))^n+(1+sqrt(2))^n` -/
def P5792444033142810095.Spec : Prop :=
  ∀ n, P5792444033142810095.a n = (A051927 n : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P5792444033142810095.correct : P5792444033142810095.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A051927, Nat.add_sub_cancel, A051927.P5792444033142810095.a, A051927.P9074890548432425938.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A051927, Nat.add_sub_cancel, A051927.P5792444033142810095.a, A051927.P9074890548432425938.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [← h1, ← h2, ← h3]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A051927

/-! ## A051927.P7665059715679824237

`xor(2, A182143(n))`
-/

namespace A051927.P7665059715679824237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 2 (A182143 n)

end

end A051927.P7665059715679824237

namespace A051927

/-- `xor(2, A182143(n))` -/
def P7665059715679824237.Spec : Prop :=
  ∀ n, P7665059715679824237.a n = A051927 n

end A051927

/-! ## A051927.P16866842642670393885

`abs(2*A123335(n)+1)`
-/

namespace A051927.P16866842642670393885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 * A123335 n + 1|

end

end A051927.P16866842642670393885

namespace A051927

/-- `abs(2*A123335(n)+1)` -/
def P16866842642670393885.Spec : Prop :=
  ∀ n, P16866842642670393885.a n = A051927 n

end A051927

/-! ## A051927.P3682085237794992278

`xor(A002203(n), A010684(n))`
-/

namespace A051927.P3682085237794992278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A002203 n) (A010684 n)

end

end A051927.P3682085237794992278

namespace A051927

/-- `xor(A002203(n), A010684(n))` -/
def P3682085237794992278.Spec : Prop :=
  ∀ n, P3682085237794992278.a n = A051927 n

end A051927

/-! ## A051927.P11104356763398971692

`xor(A010693(n), A080039(n))`
-/

namespace A051927.P11104356763398971692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A010693 n) (A080039 n)

end

end A051927.P11104356763398971692

namespace A051927

/-- `xor(A010693(n), A080039(n))` -/
def P11104356763398971692.Spec : Prop :=
  ∀ n, P11104356763398971692.a n = A051927 n

end A051927

/-! ## A051927.P3817950894757616513

`xor(A010673(n+1), A100227(n))`
-/

namespace A051927.P3817950894757616513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A010673 (n + 1)) (A100227 n)

end

end A051927.P3817950894757616513

namespace A051927

/-- `xor(A010673(n+1), A100227(n))` -/
def P3817950894757616513.Spec : Prop :=
  ∀ n, P3817950894757616513.a n = A051927 n

end A051927

/-! ## A051927.P4163942978124834553

`xor(A002203(n), A176040(n+1))`
-/

namespace A051927.P4163942978124834553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A002203 n) (A176040 (n + 1))

end

end A051927.P4163942978124834553

namespace A051927

/-- `xor(A002203(n), A176040(n+1))` -/
def P4163942978124834553.Spec : Prop :=
  ∀ n, P4163942978124834553.a n = A051927 n

end A051927

/-! ## A051927.P599127942592490039

`xor(2, A080039(n)+A000035(n))`
-/

namespace A051927.P599127942592490039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 2 (A080039 n + A000035 n)

end

end A051927.P599127942592490039

namespace A051927

/-- `xor(2, A080039(n)+A000035(n))` -/
def P599127942592490039.Spec : Prop :=
  ∀ n, P599127942592490039.a n = A051927 n

end A051927

/-! ## A051927.P14316560697970216794

`xor(A002203(n), A099545(2*n+1))`
-/

namespace A051927.P14316560697970216794
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A002203 n) (A099545 (2 * n + 1))

end

end A051927.P14316560697970216794

namespace A051927

/-- `xor(A002203(n), A099545(2*n+1))` -/
def P14316560697970216794.Spec : Prop :=
  ∀ n, P14316560697970216794.a n = A051927 n

end A051927

/-! ## A051927.P3021734668256997334

`A371596(n)-a(n-1)` with `a(0)=3`
-/

namespace A051927.P3021734668256997334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  A371596 n - a (n - 1)

end

end A051927.P3021734668256997334

namespace A051927

/-- `A371596(n)-a(n-1)` -/
def P3021734668256997334.Spec : Prop :=
  ∀ n, P3021734668256997334.a n = A051927 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3021734668256997334.correct : P3021734668256997334.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A051927] [A051927.P3021734668256997334.a, A051927.P9074890548432425938.a] [A371596, A371596.P15969821183237881701.a]

end A051927

/-! ## A051927.P7701482447948780789

`Δ[A000034(n)+Δ[A001333(n)]]`
-/

namespace A051927.P7701482447948780789
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001333 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 n + (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A051927.P7701482447948780789

namespace A051927

/-- `Δ[A000034(n)+Δ[A001333(n)]]` -/
def P7701482447948780789.Spec : Prop :=
  ∀ n, P7701482447948780789.a n = A051927 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7701482447948780789.correct : P7701482447948780789.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A051927] [A051927.P7701482447948780789.f2, A051927.P7701482447948780789.f1, A051927.P7701482447948780789.a, A051927.P9074890548432425938.a] [A000034, A000034.P10773112074177680709.a, A001333, A001333.P7655660048620087713.a]

end A051927

/-! ## A051927.P4562042269972495904

`Δ[A163271(n+1)+A000034(n)]`
-/

namespace A051927.P4562042269972495904
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163271 (n + 1) + A000034 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A051927.P4562042269972495904

namespace A051927

/-- `Δ[A163271(n+1)+A000034(n)]` -/
def P4562042269972495904.Spec : Prop :=
  ∀ n, P4562042269972495904.a n = A051927 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4562042269972495904.correct : P4562042269972495904.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A051927] [A051927.P4562042269972495904.f1, A051927.P4562042269972495904.a, A051927.P9074890548432425938.a] [A000034, A000034.P10773112074177680709.a, A163271, A163271.P2867311970684229473.a]

end A051927

/-! ## A051927.P10132422540923299842

`Δ[A000034(n)+2*A000129(n)]`
-/

namespace A051927.P10132422540923299842
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 n + 2 * A000129 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A051927.P10132422540923299842

namespace A051927

/-- `Δ[A000034(n)+2*A000129(n)]` -/
def P10132422540923299842.Spec : Prop :=
  ∀ n, P10132422540923299842.a n = A051927 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10132422540923299842.correct : P10132422540923299842.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A051927] [A051927.P10132422540923299842.f1, A051927.P10132422540923299842.a, A051927.P9074890548432425938.a] [A000034, A000034.P10773112074177680709.a, A000129, A000129.P3563729298025900801.a]

end A051927

/-! ## A051927.P4612659127957478619

`(A002203(n)²-1)/A182143(n)`
-/

namespace A051927.P4612659127957478619
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002203 n ^ 2 - 1 : ℚ) / (A182143 n : ℚ)

end

end A051927.P4612659127957478619

namespace A051927

/-- `(A002203(n)²-1)/A182143(n)` -/
def P4612659127957478619.Spec : Prop :=
  ∀ n, P4612659127957478619.a n = (A051927 n : ℚ)

end A051927

/-!
# A051928: Number of independent sets of vertices in graph K_3 X C_n (n > 2).

The programs for A051928, the canonical program `A051928.P13066013823434318633` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A051928 has offset 0).

The definition of A051928 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A051928.P2007380819423764846

`ogf((4-7x-5x^2)/(1-2x-4x^2-x^3))`
-/

namespace A051928.P2007380819423764846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, -7, -5] [1, -2, -4, -1] n

end

end A051928.P2007380819423764846

namespace A051928

/-- `ogf((4-7x-5x^2)/(1-2x-4x^2-x^3))` -/
def P2007380819423764846.Spec : Prop :=
  ∀ n, P2007380819423764846.a n = A051928 n

/-- Found by the tactic `generating_function`. -/
theorem P2007380819423764846.correct : P2007380819423764846.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A051928, Nat.add_sub_cancel, A051928.P2007380819423764846.a, A051928.P13066013823434318633.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A051928

/-! ## A051928.P13066013823434318633

`2*a(n-1)+4*a(n-2)+a(n-3)` with `a(0)=4, a(1)=1, a(2)=13`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A051928

/-- `2*a(n-1)+4*a(n-2)+a(n-3)` -/
def P13066013823434318633.Spec : Prop :=
  ∀ n, (P13066013823434318633.a n : ℤ) = A051928 n

theorem P13066013823434318633.correct : P13066013823434318633.Spec := by
  intro n
  simp only [A051928]

end A051928

/-! ## A051928.P16134153902878301720

`2*(-1)^n+((3-sqrt(13))/2)^n+((3+sqrt(13))/2)^n`
-/

namespace A051928.P16134153902878301720
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (2 * (-1) ^ n : ℝ) + ((3 - Real.sqrt (13 : ℝ)) / 2) ^ n + ((3 + Real.sqrt (13 : ℝ)) / 2) ^ n

end

end A051928.P16134153902878301720

namespace A051928

/-- `2*(-1)^n+((3-sqrt(13))/2)^n+((3+sqrt(13))/2)^n` -/
def P16134153902878301720.Spec : Prop :=
  ∀ n, P16134153902878301720.a n = (A051928 n : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P16134153902878301720.correct : P16134153902878301720.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A051928, Nat.add_sub_cancel, A051928.P16134153902878301720.a, A051928.P13066013823434318633.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A051928, Nat.add_sub_cancel, A051928.P16134153902878301720.a, A051928.P13066013823434318633.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [← h1, ← h2, ← h3]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A051928

/-! ## A051928.P481176320420297412

`(A006497(n)/(-1)^n+2)/(-1)^n`
-/

namespace A051928.P481176320420297412
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A006497 n : ℚ) / ((-1) ^ n : ℚ) + 2) / ((-1) ^ n : ℚ)

end

end A051928.P481176320420297412

namespace A051928

/-- `(A006497(n)/(-1)^n+2)/(-1)^n` -/
def P481176320420297412.Spec : Prop :=
  ∀ n, P481176320420297412.a n = (A051928 n : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P481176320420297412.correct : P481176320420297412.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A051928] [A051928.P481176320420297412.a, A051928.P13066013823434318633.a] [A006497, A006497.P11628762787641244397.a]

end A051928

/-! ## A051928.P18291466250893643352

`abs(A006497(n)*A033999(n)+2)`
-/

namespace A051928.P18291466250893643352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A006497 n * A033999 n + 2|

end

end A051928.P18291466250893643352

namespace A051928

/-- `abs(A006497(n)*A033999(n)+2)` -/
def P18291466250893643352.Spec : Prop :=
  ∀ n, P18291466250893643352.a n = A051928 n

end A051928

/-! ## A051928.P14180766704925878849

`abs(A006497(n)*A087960(2*n)+2)`
-/

namespace A051928.P14180766704925878849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A006497 n * A087960 (2 * n) + 2|

end

end A051928.P14180766704925878849

namespace A051928

/-- `abs(A006497(n)*A087960(2*n)+2)` -/
def P14180766704925878849.Spec : Prop :=
  ∀ n, P14180766704925878849.a n = A051928 n

end A051928

/-!
# A051929: Number of independent sets of vertices in graph K_4 X C_n (n > 2).

The programs for A051929, the canonical program `A051929.P13184414836089518442` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A051929 has offset 0).

The definition of A051929 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A051929.P9680626923884715793

`ogf((5-14x-7x^2)/(1-3x-5x^2-x^3))`
-/

namespace A051929.P9680626923884715793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, -14, -7] [1, -3, -5, -1] n

end

end A051929.P9680626923884715793

namespace A051929

/-- `ogf((5-14x-7x^2)/(1-3x-5x^2-x^3))` -/
def P9680626923884715793.Spec : Prop :=
  ∀ n, P9680626923884715793.a n = A051929 n

/-- Found by the tactic `generating_function`. -/
theorem P9680626923884715793.correct : P9680626923884715793.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A051929, Nat.add_sub_cancel, A051929.P9680626923884715793.a, A051929.P13184414836089518442.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A051929

/-! ## A051929.P13184414836089518442

`3*a(n-1)+5*a(n-2)+a(n-3)` with `a(0)=5, a(1)=1, a(2)=21`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A051929

/-- `3*a(n-1)+5*a(n-2)+a(n-3)` -/
def P13184414836089518442.Spec : Prop :=
  ∀ n, (P13184414836089518442.a n : ℤ) = A051929 n

theorem P13184414836089518442.correct : P13184414836089518442.Spec := by
  intro n
  simp only [A051929]

end A051929

/-! ## A051929.P18008895992164943423

`3*(-1)^n+(2-sqrt(5))^n+(2+sqrt(5))^n`
-/

namespace A051929.P18008895992164943423
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (3 * (-1) ^ n : ℝ) + (2 - Real.sqrt (5 : ℝ)) ^ n + (2 + Real.sqrt (5 : ℝ)) ^ n

end

end A051929.P18008895992164943423

namespace A051929

/-- `3*(-1)^n+(2-sqrt(5))^n+(2+sqrt(5))^n` -/
def P18008895992164943423.Spec : Prop :=
  ∀ n, P18008895992164943423.a n = (A051929 n : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P18008895992164943423.correct : P18008895992164943423.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A051929, Nat.add_sub_cancel, A051929.P18008895992164943423.a, A051929.P13184414836089518442.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A051929, Nat.add_sub_cancel, A051929.P18008895992164943423.a, A051929.P13184414836089518442.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [← h1, ← h2, ← h3]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A051929

/-! ## A051929.P18058973265084745441

`xor(4, A098600(3*n))`
-/

namespace A051929.P18058973265084745441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 4 (A098600 (3 * n))

end

end A051929.P18058973265084745441

namespace A051929

/-- `xor(4, A098600(3*n))` -/
def P18058973265084745441.Spec : Prop :=
  ∀ n, P18058973265084745441.a n = A051929 n

end A051929

/-! ## A051929.P16894352465629965524

`xor(5, A001350(3*n))`
-/

namespace A051929.P16894352465629965524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 5 (A001350 (3 * n))

end

end A051929.P16894352465629965524

namespace A051929

/-- `xor(5, A001350(3*n))` -/
def P16894352465629965524.Spec : Prop :=
  ∀ n, P16894352465629965524.a n = A051929 n

end A051929

/-! ## A051929.P5811586520715538421

`xor(7, A020878(3*n))`
-/

namespace A051929.P5811586520715538421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 7 (A020878 (3 * n))

end

end A051929.P5811586520715538421

namespace A051929

/-- `xor(7, A020878(3*n))` -/
def P5811586520715538421.Spec : Prop :=
  ∀ n, P5811586520715538421.a n = A051929 n

end A051929

/-! ## A051929.P6088391199269976371

`xor(6, or(3, A014448(n)))`
-/

namespace A051929.P6088391199269976371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 6 (Int.lor 3 (A014448 n))

end

end A051929.P6088391199269976371

namespace A051929

/-- `xor(6, or(3, A014448(n)))` -/
def P6088391199269976371.Spec : Prop :=
  ∀ n, P6088391199269976371.a n = A051929 n

end A051929

/-! ## A051929.P17397212418121760268

`xor(4, A181716(3*n+1))`
-/

namespace A051929.P17397212418121760268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 4 (A181716 (3 * n + 1))

end

end A051929.P17397212418121760268

namespace A051929

/-- `xor(4, A181716(3*n+1))` -/
def P17397212418121760268.Spec : Prop :=
  ∀ n, P17397212418121760268.a n = A051929 n

end A051929

/-! ## A051929.P605875348923360071

`xor(6, or(3, A000032(3*n)))`
-/

namespace A051929.P605875348923360071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 6 (Int.lor 3 (A000032 (3 * n)))

end

end A051929.P605875348923360071

namespace A051929

/-- `xor(6, or(3, A000032(3*n)))` -/
def P605875348923360071.Spec : Prop :=
  ∀ n, P605875348923360071.a n = A051929 n

end A051929

/-! ## A051929.P5319544121209709158

`xor(A100233(n), A105397(n))`
-/

namespace A051929.P5319544121209709158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A100233 n) (A105397 n)

end

end A051929.P5319544121209709158

namespace A051929

/-- `xor(A100233(n), A105397(n))` -/
def P5319544121209709158.Spec : Prop :=
  ∀ n, P5319544121209709158.a n = A051929 n

end A051929

/-!
# A051930: Number of independent sets of vertices in graph K_5 X C_n (n > 2).

The programs for A051930, the canonical program `A051930.P1943446384532561090` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A051930 has offset 0).

The definition of A051930 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A051930.P5704450227037463604

`ogf((6-23x-9x^2)/(1-4x-6x^2-x^3))`
-/

namespace A051930.P5704450227037463604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [6, -23, -9] [1, -4, -6, -1] n

end

end A051930.P5704450227037463604

namespace A051930

/-- `ogf((6-23x-9x^2)/(1-4x-6x^2-x^3))` -/
def P5704450227037463604.Spec : Prop :=
  ∀ n, P5704450227037463604.a n = A051930 n

/-- Found by the tactic `generating_function`. -/
theorem P5704450227037463604.correct : P5704450227037463604.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A051930, Nat.add_sub_cancel, A051930.P5704450227037463604.a, A051930.P1943446384532561090.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A051930

/-! ## A051930.P1943446384532561090

`4*a(n-1)+6*a(n-2)+a(n-3)` with `a(0)=6, a(1)=1, a(2)=31`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A051930

/-- `4*a(n-1)+6*a(n-2)+a(n-3)` -/
def P1943446384532561090.Spec : Prop :=
  ∀ n, (P1943446384532561090.a n : ℤ) = A051930 n

theorem P1943446384532561090.correct : P1943446384532561090.Spec := by
  intro n
  simp only [A051930]

end A051930

/-! ## A051930.P3010500458477486881

`A087130(n)+4*A033999(n)`
-/

namespace A051930.P3010500458477486881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087130 n + 4 * A033999 n

end

end A051930.P3010500458477486881

namespace A051930

/-- `A087130(n)+4*A033999(n)` -/
def P3010500458477486881.Spec : Prop :=
  ∀ n, P3010500458477486881.a n = A051930 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3010500458477486881.correct : P3010500458477486881.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A051930] [A051930.P3010500458477486881.a, A051930.P1943446384532561090.a] [A033999, A033999.P17703899380244199787.a, A087130, A087130.P12768524989575923156.a]

end A051930

/-! ## A051930.P17892608063924186475

`A087130(n)-A101038(A000217(n+3))`
-/

namespace A051930.P17892608063924186475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087130 n - A101038 (A000217 (n + 3)).toNat

end

end A051930.P17892608063924186475

namespace A051930

/-- `A087130(n)-A101038(A000217(n+3))` -/
def P17892608063924186475.Spec : Prop :=
  ∀ n, P17892608063924186475.a n = A051930 n

end A051930

/-! ## A051930.P1220090288855566731

`A101038(A133263(3*n+4))+A087130(n)`
-/

namespace A051930.P1220090288855566731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101038 (A133263 (3 * n + 4)).toNat + A087130 n

end

end A051930.P1220090288855566731

namespace A051930

/-- `A101038(A133263(3*n+4))+A087130(n)` -/
def P1220090288855566731.Spec : Prop :=
  ∀ n, P1220090288855566731.a n = A051930 n

end A051930

/-!
# A051931: Number of independent sets of nodes in graph K_6 X C_n (n > 2).

The programs for A051931, the canonical program `A051931.P3567191690759380197` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A051931 has offset 0).

The definition of A051931 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A051931.P2800775494817037812

`ogf((7-34x-11x^2)/(1-5x-7x^2-x^3))`
-/

namespace A051931.P2800775494817037812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [7, -34, -11] [1, -5, -7, -1] n

end

end A051931.P2800775494817037812

namespace A051931

/-- `ogf((7-34x-11x^2)/(1-5x-7x^2-x^3))` -/
def P2800775494817037812.Spec : Prop :=
  ∀ n, P2800775494817037812.a n = A051931 n

/-- Found by the tactic `generating_function`. -/
theorem P2800775494817037812.correct : P2800775494817037812.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A051931, Nat.add_sub_cancel, A051931.P2800775494817037812.a, A051931.P3567191690759380197.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A051931

/-! ## A051931.P3567191690759380197

`5*a(n-1)+7*a(n-2)+a(n-3)` with `a(0)=7, a(1)=1, a(2)=43`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A051931

/-- `5*a(n-1)+7*a(n-2)+a(n-3)` -/
def P3567191690759380197.Spec : Prop :=
  ∀ n, (P3567191690759380197.a n : ℤ) = A051931 n

theorem P3567191690759380197.correct : P3567191690759380197.Spec := by
  intro n
  simp only [A051931]

end A051931

/-! ## A051931.P17486893312417490837

`A085447(n)+5*(-1)^n`
-/

namespace A051931.P17486893312417490837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085447 n + 5 * (-1) ^ n

end

end A051931.P17486893312417490837

namespace A051931

/-- `A085447(n)+5*(-1)^n` -/
def P17486893312417490837.Spec : Prop :=
  ∀ n, P17486893312417490837.a n = A051931 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17486893312417490837.correct : P17486893312417490837.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A051931] [A051931.P17486893312417490837.a, A051931.P3567191690759380197.a] [A085447, A085447.P768985586061421838.a]

end A051931

/-! ## A051931.P8617894566706448348

`A130848(3*n+1)+A085447(n)`
-/

namespace A051931.P8617894566706448348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130848 (3 * n + 1) + A085447 n

end

end A051931.P8617894566706448348

namespace A051931

/-- `A130848(3*n+1)+A085447(n)` -/
def P8617894566706448348.Spec : Prop :=
  ∀ n, P8617894566706448348.a n = A051931 n

end A051931

/-! ## A051931.P12881843506620669014

`A154870(3*n+1)+A085447(n)`
-/

namespace A051931.P12881843506620669014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154870 (3 * n + 1) + A085447 n

end

end A051931.P12881843506620669014

namespace A051931

/-- `A154870(3*n+1)+A085447(n)` -/
def P12881843506620669014.Spec : Prop :=
  ∀ n, P12881843506620669014.a n = A051931 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12881843506620669014.correct : P12881843506620669014.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A051931] [A051931.P12881843506620669014.a, A051931.P3567191690759380197.a] [A085447, A085447.P768985586061421838.a, A154870, A154870.P15417915587378118576.a]

end A051931

/-!
# A051932: Number of independent sets of nodes in graph K_7 X C_n (n > 2).

The programs for A051932, the canonical program `A051932.P14759649176495140790` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A051932 has offset 0).

The definition of A051932 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A051932.P13740981234874759831

`ogf((8-47x-13x^2)/(1-6x-8x^2-x^3))`
-/

namespace A051932.P13740981234874759831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [8, -47, -13] [1, -6, -8, -1] n

end

end A051932.P13740981234874759831

namespace A051932

/-- `ogf((8-47x-13x^2)/(1-6x-8x^2-x^3))` -/
def P13740981234874759831.Spec : Prop :=
  ∀ n, P13740981234874759831.a n = A051932 n

/-- Found by the tactic `generating_function`. -/
theorem P13740981234874759831.correct : P13740981234874759831.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A051932, Nat.add_sub_cancel, A051932.P13740981234874759831.a, A051932.P14759649176495140790.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A051932

/-! ## A051932.P14759649176495140790

`6*a(n-1)+8*a(n-2)+a(n-3)` with `a(0)=8, a(1)=1, a(2)=57`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A051932

/-- `6*a(n-1)+8*a(n-2)+a(n-3)` -/
def P14759649176495140790.Spec : Prop :=
  ∀ n, (P14759649176495140790.a n : ℤ) = A051932 n

theorem P14759649176495140790.correct : P14759649176495140790.Spec := by
  intro n
  simp only [A051932]

end A051932

/-! ## A051932.P10156361338186264037

`6*(-1)^n+(7/2+1/2*sqrt(53))^n+(7/2-1/2*sqrt(53))^n`
-/

namespace A051932.P10156361338186264037
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (6 * (-1) ^ n : ℝ) + (((7 : ℚ) / 2 : ℝ) + ((1 : ℚ) / 2 : ℝ) * Real.sqrt (53 : ℝ)) ^ n + (((7 : ℚ) / 2 : ℝ) - ((1 : ℚ) / 2 : ℝ) * Real.sqrt (53 : ℝ)) ^ n

end

end A051932.P10156361338186264037

namespace A051932

/-- `6*(-1)^n+(7/2+1/2*sqrt(53))^n+(7/2-1/2*sqrt(53))^n` -/
def P10156361338186264037.Spec : Prop :=
  ∀ n, P10156361338186264037.a n = (A051932 n : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P10156361338186264037.correct : P10156361338186264037.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A051932, Nat.add_sub_cancel, A051932.P10156361338186264037.a, A051932.P14759649176495140790.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A051932, Nat.add_sub_cancel, A051932.P10156361338186264037.a, A051932.P14759649176495140790.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [← h1, ← h2, ← h3]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A051932

/-!
# A051933: Triangle T(n,m) = Nim-sum (or XOR) of n and m, read by rows, 0<=m<=n.

The programs for A051933, the canonical program `A051933.P14643551248336978789` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A051933 has offset 0).

The definition of A051933 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A051933.P2685235102584068086

`xor(col(n), row(n))`
-/

namespace A051933.P2685235102584068086
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (SequenceMachineLib.triCol n) (SequenceMachineLib.triRow n)

end

end A051933.P2685235102584068086

namespace A051933

/-- `xor(col(n), row(n))` -/
def P2685235102584068086.Spec : Prop :=
  ∀ n, (P2685235102584068086.a n : ℤ) = A051933 n

end A051933

/-! ## A051933.P2956205709081534038

`xor(∑[abs(T(n-1,k))], col(n))` with `a(0)=0, a(1)=1`
-/

namespace A051933.P2956205709081534038
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  SequenceMachineLib.triUp f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (∑ j ∈ Finset.range (n + 1), f1 j) (SequenceMachineLib.triCol n)

end

end A051933.P2956205709081534038

namespace A051933

/-- `xor(∑[abs(T(n-1,k))], col(n))` -/
def P2956205709081534038.Spec : Prop :=
  ∀ n, (P2956205709081534038.a n : ℤ) = A051933 n

end A051933

/-! ## A051933.P12590347674471018302

`xor(comp[∑[n]]-(n+2), col(n))`
-/

namespace A051933.P12590347674471018302
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n + 2 : ℤ)) (SequenceMachineLib.triCol n : ℤ)

end

end A051933.P12590347674471018302

namespace A051933

/-- `xor(comp[∑[n]]-(n+2), col(n))` -/
def P12590347674471018302.Spec : Prop :=
  ∀ n, P12590347674471018302.a n = A051933 n

end A051933

/-! ## A051933.P7451531125583403858

`xor(col(n), A003056(n))`
-/

namespace A051933.P7451531125583403858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (SequenceMachineLib.triCol n : ℤ) (A003056 n)

end

end A051933.P7451531125583403858

namespace A051933

/-- `xor(col(n), A003056(n))` -/
def P7451531125583403858.Spec : Prop :=
  ∀ n, P7451531125583403858.a n = A051933 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P7451531125583403858.correct : P7451531125583403858.Spec := by
  sequence_tactic Tactics.offset_window_closers [A051933] [A051933.P7451531125583403858.a, A051933.P14643551248336978789.a] []

end A051933

/-! ## A051933.P2666196689592028261

`xor(row(n), A002262(n))`
-/

namespace A051933.P2666196689592028261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (SequenceMachineLib.triRow n : ℤ) (A002262 n)

end

end A051933.P2666196689592028261

namespace A051933

/-- `xor(row(n), A002262(n))` -/
def P2666196689592028261.Spec : Prop :=
  ∀ n, P2666196689592028261.a n = A051933 n

end A051933

/-! ## A051933.P15371575657671597378

`xor(row(n+1), A128138(n+1))`
-/

namespace A051933.P15371575657671597378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (SequenceMachineLib.triRow (n + 1) : ℤ) (A128138 (n + 1))

end

end A051933.P15371575657671597378

namespace A051933

/-- `xor(row(n+1), A128138(n+1))` -/
def P15371575657671597378.Spec : Prop :=
  ∀ n, P15371575657671597378.a n = A051933 n

end A051933

/-! ## A051933.P1201051881252394211

`A080098(n)-A080099(n)`
-/

namespace A051933.P1201051881252394211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080098 n - A080099 n

end

end A051933.P1201051881252394211

namespace A051933

/-- `A080098(n)-A080099(n)` -/
def P1201051881252394211.Spec : Prop :=
  ∀ n, P1201051881252394211.a n = A051933 n

end A051933

/-! ## A051933.P14643551248336978789

`xor(A002262(n), A003056(n))`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A051933

/-- `xor(A002262(n), A003056(n))` -/
def P14643551248336978789.Spec : Prop :=
  ∀ n, P14643551248336978789.a n = A051933 n

theorem P14643551248336978789.correct : P14643551248336978789.Spec := by
  intro n
  simp only [A051933]

end A051933

/-! ## A051933.P12660496295397198791

`2*A080098(n)-A051162(n)`
-/

namespace A051933.P12660496295397198791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A080098 n - A051162 n

end

end A051933.P12660496295397198791

namespace A051933

/-- `2*A080098(n)-A051162(n)` -/
def P12660496295397198791.Spec : Prop :=
  ∀ n, P12660496295397198791.a n = A051933 n

end A051933

/-! ## A051933.P5203902321261565302

`A051162(n)-2*A080099(n)`
-/

namespace A051933.P5203902321261565302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051162 n - 2 * A080099 n

end

end A051933.P5203902321261565302

namespace A051933

/-- `A051162(n)-2*A080099(n)` -/
def P5203902321261565302.Spec : Prop :=
  ∀ n, P5203902321261565302.a n = A051933 n

end A051933

/-! ## A051933.P6733431371463888503

`xor(A003056(n), A057554(Δ[n²]))`
-/

namespace A051933.P6733431371463888503
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A003056 n) (A057554 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat)

end

end A051933.P6733431371463888503

namespace A051933

/-- `xor(A003056(n), A057554(Δ[n²]))` -/
def P6733431371463888503.Spec : Prop :=
  ∀ n, P6733431371463888503.a n = A051933 n

end A051933

/-! ## A051933.P17504311978354879765

`xor(A002260(n+1)-1, A003056(n))`
-/

namespace A051933.P17504311978354879765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A002260 (n + 1) - 1) (A003056 n)

end

end A051933.P17504311978354879765

namespace A051933

/-- `xor(A002260(n+1)-1, A003056(n))` -/
def P17504311978354879765.Spec : Prop :=
  ∀ n, P17504311978354879765.a n = A051933 n

/-- Found by the tactic `unfold_references`. -/
theorem P17504311978354879765.correct : P17504311978354879765.Spec := by
  intro n
  simp only [A051933, Nat.add_sub_cancel, A051933.P17504311978354879765.a, A051933.P14643551248336978789.a, A002260, A002260.P9170571874073898642.a, A002262, A002262.P17823619022233514403.a, A003056, A003056.P5318256527314048597.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A051933

/-! ## A051933.P5343370471829494164

`A051162(n-A080099(n))-A080099(n)`
-/

namespace A051933.P5343370471829494164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051162 ((n : ℤ) - A080099 n).toNat - A080099 n

end

end A051933.P5343370471829494164

namespace A051933

/-- `A051162(n-A080099(n))-A080099(n)` -/
def P5343370471829494164.Spec : Prop :=
  ∀ n, P5343370471829494164.a n = A051933 n

end A051933

/-! ## A051933.P7206018228716652641

`xor(A002262(n), A003987(n-A002262(n)))`
-/

namespace A051933.P7206018228716652641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A002262 n) (A003987 ((n : ℤ) - A002262 n).toNat)

end

end A051933.P7206018228716652641

namespace A051933

/-- `xor(A002262(n), A003987(n-A002262(n)))` -/
def P7206018228716652641.Spec : Prop :=
  ∀ n, P7206018228716652641.a n = A051933 n

end A051933

/-! ## A051933.P6708225738433320511

`xor(A002262(n), A025581(n-A002262(n)))`
-/

namespace A051933.P6708225738433320511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A002262 n) (A025581 ((n : ℤ) - A002262 n).toNat)

end

end A051933.P6708225738433320511

namespace A051933

/-- `xor(A002262(n), A025581(n-A002262(n)))` -/
def P6708225738433320511.Spec : Prop :=
  ∀ n, P6708225738433320511.a n = A051933 n

end A051933

/-! ## A051933.P18396185557462994999

`xor(A002262(n), A099026(n-A002262(n)))`
-/

namespace A051933.P18396185557462994999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A002262 n) (A099026 ((n : ℤ) - A002262 n).toNat)

end

end A051933.P18396185557462994999

namespace A051933

/-- `xor(A002262(n), A099026(n-A002262(n)))` -/
def P18396185557462994999.Spec : Prop :=
  ∀ n, P18396185557462994999.a n = A051933 n

end A051933

/-! ## A051933.P4686776218131527941

`xor(A002262(n), A169894(n-A002262(n)))`
-/

namespace A051933.P4686776218131527941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A002262 n) (A169894 ((n : ℤ) - A002262 n).toNat)

end

end A051933.P4686776218131527941

namespace A051933

/-- `xor(A002262(n), A169894(n-A002262(n)))` -/
def P4686776218131527941.Spec : Prop :=
  ∀ n, P4686776218131527941.a n = A051933 n

end A051933

/-! ## A051933.P15523071031959951160

`xor(A002262(n), A341839(n-A002262(n)))`
-/

namespace A051933.P15523071031959951160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A002262 n) (A341839 ((n : ℤ) - A002262 n).toNat)

end

end A051933.P15523071031959951160

namespace A051933

/-- `xor(A002262(n), A341839(n-A002262(n)))` -/
def P15523071031959951160.Spec : Prop :=
  ∀ n, P15523071031959951160.a n = A051933 n

end A051933

/-! ## A051933.P13491964086759664481

`xor(A057554(2*n+1)+A057554(2*(n+1)), A057554(2*n+1))`
-/

namespace A051933.P13491964086759664481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A057554 (2 * n + 1) + A057554 (2 * (n + 1))) (A057554 (2 * n + 1))

end

end A051933.P13491964086759664481

namespace A051933

/-- `xor(A057554(2*n+1)+A057554(2*(n+1)), A057554(2*n+1))` -/
def P13491964086759664481.Spec : Prop :=
  ∀ n, P13491964086759664481.a n = A051933 n

end A051933

/-! ## A051933.P4383754289484959661

`xor(A026100(A026098(n+1))-1, A003056(n))`
-/

namespace A051933.P4383754289484959661
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A026100 (A026098 (n + 1)).toNat - 1) (A003056 n)

end

end A051933.P4383754289484959661

namespace A051933

/-- `xor(A026100(A026098(n+1))-1, A003056(n))` -/
def P4383754289484959661.Spec : Prop :=
  ∀ n, P4383754289484959661.a n = A051933 n

end A051933

/-!
# A051934: a(n) is the smallest palindrome > a(n-1) such that a(1)+a(2)+...+a(n) is a prime.

The programs for A051934, there is no canonical definition to state claims against.
-/

/-! ## A051934.P5613867063014305683

`char[A001016(n)]+Δ[A087581(n+1)]`
-/

namespace A051934.P5613867063014305683
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001016 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087581 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) + (f2 (n + 1) - f2 n)

end

end A051934.P5613867063014305683

/-! ## A051934.P883086953816426033

`char[A111814(n)]+Δ[A087581(n+1)]`
-/

namespace A051934.P883086953816426033
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111814 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087581 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) + (f2 (n + 1) - f2 n)

end

end A051934.P883086953816426033

/-! ## A051934.P11312506500907694435

`A019590(n+1)+Δ[A087581(n+1)]`
-/

namespace A051934.P11312506500907694435
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087581 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019590 (n + 1) + (f1 (n + 1) - f1 n)

end

end A051934.P11312506500907694435

/-! ## A051934.P15848401161680881616

`Δ[A087581(n+1)]-A159075(A008619(n))`
-/

namespace A051934.P15848401161680881616
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087581 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A159075 (A008619 n).toNat

end

end A051934.P15848401161680881616

/-! ## A051934.P15686114391240130015

`A010051(A051935(n+1))+Δ[A087581(n+1)]`
-/

namespace A051934.P15686114391240130015
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087581 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (A051935 (n + 1)).toNat + (f1 (n + 1) - f1 n)

end

end A051934.P15686114391240130015

/-! ## A051934.P7497728919815378535

`A010051(A078706(n+1))+Δ[A087581(n+1)]`
-/

namespace A051934.P7497728919815378535
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087581 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (A078706 (n + 1)).toNat + (f1 (n + 1) - f1 n)

end

end A051934.P7497728919815378535

/-! ## A051934.P13544418225257449394

`Δ[A087581(n+1)-A014963(A051935(2*(n+1)))]`
-/

namespace A051934.P13544418225257449394
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087581 (n + 1) - A014963 (A051935 (2 * (n + 1))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A051934.P13544418225257449394

/-! ## A051934.P13791945901640392338

`A010056(n²+2)+Δ[A087581(n+1)]`
-/

namespace A051934.P13791945901640392338
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087581 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010056 (n ^ 2 + 2) + (f1 (n + 1) - f1 n)

end

end A051934.P13791945901640392338

/-! ## A051934.P4515254647399002151

`Δ[A087581(n+1)]+A219634(n+1)%2`
-/

namespace A051934.P4515254647399002151
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087581 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + Int.tmod (A219634 (n + 1)) 2

end

end A051934.P4515254647399002151

/-!
# A051935: a(n) = smallest number > a(n-1) such that a(1) + a(2) + ... + a(n) is a prime.

The programs for A051935, there is no canonical definition to state claims against.
-/

/-! ## A051935.P3628673355375543641

`Δ[A070865(1+n)]+C(n, n²)`
-/

namespace A051935.P3628673355375543641
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070865 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + (Nat.choose n (n ^ 2) : ℤ)

end

end A051935.P3628673355375543641

/-! ## A051935.P3463289207241362269

`A019590(n+1)+Δ[A070865(n+1)]`
-/

namespace A051935.P3463289207241362269
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070865 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019590 (n + 1) + (f1 (n + 1) - f1 n)

end

end A051935.P3463289207241362269

/-! ## A051935.P16604927885288089583

`A000007(floor(n/2))+Δ[A070865(n+1)]`
-/

namespace A051935.P16604927885288089583
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070865 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 ⌊(n : ℚ) / 2⌋.toNat + (f1 (n + 1) - f1 n)

end

end A051935.P16604927885288089583

/-! ## A051935.P7478816858074257049

`A299289(floor(n/2))%2+Δ[A070865(n+1)]`
-/

namespace A051935.P7478816858074257049
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070865 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A299289 ⌊(n : ℚ) / 2⌋.toNat) 2 + (f1 (n + 1) - f1 n)

end

end A051935.P7478816858074257049

/-! ## A051935.P8174185286531477629

`Δ[A070865(n+1)]+val(n+4, A256290(n+1))`
-/

namespace A051935.P8174185286531477629
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070865 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + (SequenceMachineLib.valuation (n + 4) (A256290 (n + 1)).toNat : ℤ)

end

end A051935.P8174185286531477629

/-! ## A051935.P16241250255606896193

`Δ[A070865(n+1)]-A159075(A008619(n))`
-/

namespace A051935.P16241250255606896193
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070865 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A159075 (A008619 n).toNat

end

end A051935.P16241250255606896193

/-! ## A051935.P1255436650539860526

`A010051(A007918(n+1)+1)+Δ[A070865(n+1)]`
-/

namespace A051935.P1255436650539860526
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070865 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (A007918 (n + 1) + 1).toNat + (f1 (n + 1) - f1 n)

end

end A051935.P1255436650539860526

/-! ## A051935.P482889457698361768

`A010051(A078706(n+1))+Δ[A070865(n+1)]`
-/

namespace A051935.P482889457698361768
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070865 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (A078706 (n + 1)).toNat + (f1 (n + 1) - f1 n)

end

end A051935.P482889457698361768

/-!
# A051936: Truncated triangular numbers: a(n) = n*(n+1)/2 - 9.

The programs for A051936, the canonical program `A051936.P86888784931558620` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A051936 has offset 4).

The definition of A051936 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+4)*(n+5)/2-9` (program `A051936.P1918544808387368088`, by `A051936.P1918544808387368088.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A051936.P86888784931558620

`n+4+a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A051936

/-- `n+4+a(n-1)` -/
def P86888784931558620.Spec : Prop :=
  ∀ n, (P86888784931558620.a n : ℤ) = A051936 (n + 4)

theorem P86888784931558620.correct : P86888784931558620.Spec := by
  intro n
  simp only [A051936, Nat.add_sub_cancel]

end A051936

/-! ## A051936.P7595544087359458483

`ogf((1+3x-3x^2)/(1-3x+3x^2-x^3))`
-/

namespace A051936.P7595544087359458483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3, -3] [1, -3, 3, -1] n

end

end A051936.P7595544087359458483

namespace A051936

/-- `ogf((1+3x-3x^2)/(1-3x+3x^2-x^3))` -/
def P7595544087359458483.Spec : Prop :=
  ∀ n, P7595544087359458483.a n = A051936 (n + 4)

/-- Found by the tactic `generating_function`. -/
theorem P7595544087359458483.correct : P7595544087359458483.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A051936, Nat.add_sub_cancel, A051936.P7595544087359458483.a, A051936.P86888784931558620.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A051936

/-! ## A051936.P1918544808387368088

`(n+4)*(n+5)/2-9`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A051936.P1918544808387368088
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 4) * (n + 5) : ℚ) / 2 - 9

end

end A051936.P1918544808387368088

namespace A051936

/-- `(n+4)*(n+5)/2-9` -/
def P1918544808387368088.Spec : Prop :=
  ∀ n, P1918544808387368088.a n = (A051936 (n + 4) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P1918544808387368088.correct : P1918544808387368088.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A051936, Nat.add_sub_cancel, A051936.P1918544808387368088.a, A051936.P86888784931558620.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A051936, Nat.add_sub_cancel, A051936.P1918544808387368088.a, A051936.P86888784931558620.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A051936

/-! ## A051936.P8027536130165788064

`C(5+n, 2)-9`
-/

namespace A051936.P8027536130165788064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (5 + n) 2 : ℤ) - 9

end

end A051936.P8027536130165788064

namespace A051936

/-- `C(5+n, 2)-9` -/
def P8027536130165788064.Spec : Prop :=
  ∀ n, P8027536130165788064.a n = A051936 (n + 4)

end A051936

/-! ## A051936.P2423280729659487775

`∑[and(n, n)+4]-3`
-/

namespace A051936.P2423280729659487775
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land n n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 3

end

end A051936.P2423280729659487775

namespace A051936

/-- `∑[and(n, n)+4]-3` -/
def P2423280729659487775.Spec : Prop :=
  ∀ n, P2423280729659487775.a n = A051936 (n + 4)

end A051936

/-! ## A051936.P4028036408176691356

`∑[n]+or(1, 4*n)`
-/

namespace A051936.P4028036408176691356
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + Nat.lor 1 (4 * n)

end

end A051936.P4028036408176691356

namespace A051936

/-- `∑[n]+or(1, 4*n)` -/
def P4028036408176691356.Spec : Prop :=
  ∀ n, (P4028036408176691356.a n : ℤ) = A051936 (n + 4)

end A051936

/-! ## A051936.P11861810402014143209

`∑[n]+xor(1, 4*n)`
-/

namespace A051936.P11861810402014143209
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + Nat.xor 1 (4 * n)

end

end A051936.P11861810402014143209

namespace A051936

/-- `∑[n]+xor(1, 4*n)` -/
def P11861810402014143209.Spec : Prop :=
  ∀ n, (P11861810402014143209.a n : ℤ) = A051936 (n + 4)

end A051936

/-! ## A051936.P14290847629121728679

`∑[1+a(n-1)]` with `a(0)=1, a(1)=5`
-/

namespace A051936.P14290847629121728679
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 5] fun n f1 =>
  1 + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051936.P14290847629121728679

namespace A051936

/-- `∑[1+a(n-1)]` -/
def P14290847629121728679.Spec : Prop :=
  ∀ n, (P14290847629121728679.a n : ℤ) = A051936 (n + 4)

/-- Found by the tactic `keepers_merged`. -/
theorem P14290847629121728679.correct : P14290847629121728679.Spec := by
  sequence_tactic Tactics.keepers_merged [A051936] [A051936.P14290847629121728679.f1, A051936.P14290847629121728679.a, A051936.P86888784931558620.a] []

end A051936

/-! ## A051936.P12034269135219179470

`4+a(n-1)+n` with `a(0)=1`
-/

namespace A051936.P12034269135219179470
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  4 + a (n - 1) + n

end

end A051936.P12034269135219179470

namespace A051936

/-- `4+a(n-1)+n` -/
def P12034269135219179470.Spec : Prop :=
  ∀ n, (P12034269135219179470.a n : ℤ) = A051936 (n + 4)

/-- Found by the tactic `keepers_merged`. -/
theorem P12034269135219179470.correct : P12034269135219179470.Spec := by
  sequence_tactic Tactics.keepers_merged [A051936] [A051936.P12034269135219179470.a, A051936.P86888784931558620.a] []

end A051936

/-! ## A051936.P11084431994479094168

`∑[ceil(atan(n+1))²+n]`
-/

namespace A051936.P11084431994479094168
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.arctan (n + 1 : ℝ)⌉ ^ 2 + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051936.P11084431994479094168

namespace A051936

/-- `∑[ceil(atan(n+1))²+n]` -/
def P11084431994479094168.Spec : Prop :=
  ∀ n, P11084431994479094168.a n = A051936 (n + 4)

end A051936

/-! ## A051936.P16464755284235426290

`∑[ogf((1+3x-3x^2)/(1-2x+x^2))]`
-/

namespace A051936.P16464755284235426290
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3, -3] [1, -2, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051936.P16464755284235426290

namespace A051936

/-- `∑[ogf((1+3x-3x^2)/(1-2x+x^2))]` -/
def P16464755284235426290.Spec : Prop :=
  ∀ n, P16464755284235426290.a n = A051936 (n + 4)

/-- Found by the tactic `keepers_merged`. -/
theorem P16464755284235426290.correct : P16464755284235426290.Spec := by
  sequence_tactic Tactics.keepers_merged [A051936] [A051936.P16464755284235426290.f1, A051936.P16464755284235426290.a, A051936.P86888784931558620.a] []

end A051936

/-! ## A051936.P14901430665524329560

`∑[2^(2%(n+2))+n]`
-/

namespace A051936.P14901430665524329560
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ (2 % (n + 2)) + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051936.P14901430665524329560

namespace A051936

/-- `∑[2^(2%(n+2))+n]` -/
def P14901430665524329560.Spec : Prop :=
  ∀ n, (P14901430665524329560.a n : ℤ) = A051936 (n + 4)

end A051936

/-! ## A051936.P3528520555553304133

`∑[gcd(4, 4%(n+3))+n]`
-/

namespace A051936.P3528520555553304133
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 4 (4 % (n + 3)) + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051936.P3528520555553304133

namespace A051936

/-- `∑[gcd(4, 4%(n+3))+n]` -/
def P3528520555553304133.Spec : Prop :=
  ∀ n, (P3528520555553304133.a n : ℤ) = A051936 (n + 4)

end A051936

/-! ## A051936.P8965931554483816687

`-(∑[xor(n+3, -1)]+3)`
-/

namespace A051936.P8965931554483816687
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n + 3 : ℤ) (-1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A051936.P8965931554483816687

namespace A051936

/-- `-(∑[xor(n+3, -1)]+3)` -/
def P8965931554483816687.Spec : Prop :=
  ∀ n, P8965931554483816687.a n = A051936 (n + 4)

end A051936

/-! ## A051936.P2394404689697349367

`record[a(n-1)-(5-n)]` with `a(0)=1`
-/

namespace A051936.P2394404689697349367
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  f1 (n - 1) - (5 - (n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A051936.P2394404689697349367

namespace A051936

/-- `record[a(n-1)-(5-n)]` -/
def P2394404689697349367.Spec : Prop :=
  ∀ n, P2394404689697349367.a n = A051936 (n + 4)

end A051936

/-! ## A051936.P11470475929893176346

`∑[ceil(acot(acot(n+1)))²+n]`
-/

namespace A051936.P11470475929893176346
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈SequenceMachineLib.acot (SequenceMachineLib.acot (n + 1 : ℝ))⌉ ^ 2 + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051936.P11470475929893176346

namespace A051936

/-- `∑[ceil(acot(acot(n+1)))²+n]` -/
def P11470475929893176346.Spec : Prop :=
  ∀ n, P11470475929893176346.a n = A051936 (n + 4)

end A051936

/-! ## A051936.P11589099139671402823

`∑[dr(9*n)/3+n+1]`
-/

namespace A051936.P11589099139671402823
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.digitalRoot (9 * n : ℤ) : ℚ) / 3 + (n + 1 : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051936.P11589099139671402823

namespace A051936

/-- `∑[dr(9*n)/3+n+1]` -/
def P11589099139671402823.Spec : Prop :=
  ∀ n, P11589099139671402823.a n = (A051936 (n + 4) : ℚ)

end A051936

/-! ## A051936.P13433120155799985618

`∑[gcd(2, C(2, n+2))²+n]`
-/

namespace A051936.P13433120155799985618
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 2 (Nat.choose 2 (n + 2)) ^ 2 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051936.P13433120155799985618

namespace A051936

/-- `∑[gcd(2, C(2, n+2))²+n]` -/
def P13433120155799985618.Spec : Prop :=
  ∀ n, (P13433120155799985618.a n : ℤ) = A051936 (n + 4)

end A051936

/-! ## A051936.P8733367550307087147

`∑[a(and(2, n²))+n+3]` with `a(0)=1`
-/

namespace A051936.P8733367550307087147
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  f1 (Nat.land 2 (n ^ 2)) + (n + 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051936.P8733367550307087147

namespace A051936

/-- `∑[a(and(2, n²))+n+3]` -/
def P8733367550307087147.Spec : Prop :=
  ∀ n, (P8733367550307087147.a n : ℤ) = A051936 (n + 4)

end A051936

/-! ## A051936.P12865604396163622528

`1-∑[a(n-1)-1]` with `a(0)=0, a(1)=-5`
-/

namespace A051936.P12865604396163622528
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, -5] fun n f1 =>
  f1 (n - 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051936.P12865604396163622528

namespace A051936

/-- `1-∑[a(n-1)-1]` -/
def P12865604396163622528.Spec : Prop :=
  ∀ n, P12865604396163622528.a n = A051936 (n + 4)

/-- Found by the tactic `keepers_merged`. -/
theorem P12865604396163622528.correct : P12865604396163622528.Spec := by
  sequence_tactic Tactics.keepers_merged [A051936] [A051936.P12865604396163622528.f1, A051936.P12865604396163622528.a, A051936.P86888784931558620.a] []

end A051936

/-!
# A051937: Truncated triangular pyramid numbers: a(n) = Sum_{k=4..n} (k*(k+1)/2 - 9).

The programs for A051937, the canonical program `A051937.P932862796901659075` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A051937 has offset 4).

The definition of A051937 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A051937.P18072547697288552033

`ogf((1+3x-3x^2)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A051937.P18072547697288552033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3, -3] [1, -4, 6, -4, 1] n

end

end A051937.P18072547697288552033

namespace A051937

/-- `ogf((1+3x-3x^2)/(1-4x+6x^2-4x^3+x^4))` -/
def P18072547697288552033.Spec : Prop :=
  ∀ n, P18072547697288552033.a n = A051937 (n + 4)

/-- Found by the tactic `generating_function`. -/
theorem P18072547697288552033.correct : P18072547697288552033.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A051937, Nat.add_sub_cancel, A051937.P18072547697288552033.a, A051937.P932862796901659075.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A051937

/-! ## A051937.P14074837946058989096

`(n+1)*((n+4)²+6*(n+4)-34)/6`
-/

namespace A051937.P14074837946058989096
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℤ) * (((n + 4) ^ 2 + 6 * (n + 4) : ℤ) - 34) : ℚ) / 6

end

end A051937.P14074837946058989096

namespace A051937

/-- `(n+1)*((n+4)²+6*(n+4)-34)/6` -/
def P14074837946058989096.Spec : Prop :=
  ∀ n, P14074837946058989096.a n = (A051937 (n + 4) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P14074837946058989096.correct : P14074837946058989096.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A051937, Nat.add_sub_cancel, A051937.P14074837946058989096.a, A051937.P932862796901659075.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A051937, Nat.add_sub_cancel, A051937.P14074837946058989096.a, A051937.P932862796901659075.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A051937

/-! ## A051937.P932862796901659075

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=1, a(1)=7, a(2)=19, a(3)=38`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A051937

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P932862796901659075.Spec : Prop :=
  ∀ n, P932862796901659075.a n = A051937 (n + 4)

theorem P932862796901659075.correct : P932862796901659075.Spec := by
  intro n
  simp only [A051937, Nat.add_sub_cancel]

end A051937

/-! ## A051937.P12294345334349586896

`A000290(n)+A005286(n)`
-/

namespace A051937.P12294345334349586896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 n + A005286 n

end

end A051937.P12294345334349586896

namespace A051937

/-- `A000290(n)+A005286(n)` -/
def P12294345334349586896.Spec : Prop :=
  ∀ n, P12294345334349586896.a n = A051937 (n + 4)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12294345334349586896.correct : P12294345334349586896.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A051937] [A051937.P12294345334349586896.a, A051937.P932862796901659075.a] [A000290, A000290.P12206242496348924484.a, A005286, A005286.P17547056377097703813.a]

end A051937

/-! ## A051937.P14883083076823554110

`∑[C(n+5, 2)-9]`
-/

namespace A051937.P14883083076823554110
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (n + 5) 2 : ℤ) - 9

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051937.P14883083076823554110

namespace A051937

/-- `∑[C(n+5, 2)-9]` -/
def P14883083076823554110.Spec : Prop :=
  ∀ n, P14883083076823554110.a n = A051937 (n + 4)

/-- Found by the tactic `keepers_merged`. -/
theorem P14883083076823554110.correct : P14883083076823554110.Spec := by
  sequence_tactic Tactics.keepers_merged [A051937] [A051937.P14883083076823554110.f1, A051937.P14883083076823554110.a, A051937.P932862796901659075.a] []

end A051937

/-! ## A051937.P10363440783981234940

`Δ[n^3]+C(n, 3)`
-/

namespace A051937.P10363440783981234940
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) + (Nat.choose n 3 : ℤ)

end

end A051937.P10363440783981234940

namespace A051937

/-- `Δ[n^3]+C(n, 3)` -/
def P10363440783981234940.Spec : Prop :=
  ∀ n, P10363440783981234940.a n = A051937 (n + 4)

/-- Found by the tactic `keepers_merged`. -/
theorem P10363440783981234940.correct : P10363440783981234940.Spec := by
  sequence_tactic Tactics.keepers_merged [A051937] [A051937.P10363440783981234940.f1, A051937.P10363440783981234940.a, A051937.P932862796901659075.a] []

end A051937

/-! ## A051937.P4931214555003124014

`C(n+3, 3)+∑[3*n]`
-/

namespace A051937.P4931214555003124014
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 3) 3 + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051937.P4931214555003124014

namespace A051937

/-- `C(n+3, 3)+∑[3*n]` -/
def P4931214555003124014.Spec : Prop :=
  ∀ n, (P4931214555003124014.a n : ℤ) = A051937 (n + 4)

/-- Found by the tactic `offset_window_closers`. -/
theorem P4931214555003124014.correct : P4931214555003124014.Spec := by
  sequence_tactic Tactics.offset_window_closers [A051937] [A051937.P4931214555003124014.f1, A051937.P4931214555003124014.a, A051937.P932862796901659075.a] []

end A051937

/-! ## A051937.P17634046908029955411

`∑[∑[ogf((1+3x-3x^2)/(1-2x+x^2))]]`
-/

namespace A051937.P17634046908029955411
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3, -3] [1, -2, 1] n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051937.P17634046908029955411

namespace A051937

/-- `∑[∑[ogf((1+3x-3x^2)/(1-2x+x^2))]]` -/
def P17634046908029955411.Spec : Prop :=
  ∀ n, P17634046908029955411.a n = A051937 (n + 4)

/-- Found by the tactic `keepers_merged`. -/
theorem P17634046908029955411.correct : P17634046908029955411.Spec := by
  sequence_tactic Tactics.keepers_merged [A051937] [A051937.P17634046908029955411.f2, A051937.P17634046908029955411.f1, A051937.P17634046908029955411.a, A051937.P932862796901659075.a] []

end A051937

/-! ## A051937.P9023373956956849285

`∑[∑[n]]-∑[a(n-1)-4]` with `a(0)=-1`
-/

namespace A051937.P9023373956956849285
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def f3 : ℕ → ℤ := SequenceMachineLib.rec [-1] fun n f3 =>
  f3 (n - 1) - 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - ∑ j ∈ Finset.range (n + 1), f3 j

end

end A051937.P9023373956956849285

namespace A051937

/-- `∑[∑[n]]-∑[a(n-1)-4]` -/
def P9023373956956849285.Spec : Prop :=
  ∀ n, P9023373956956849285.a n = A051937 (n + 4)

/-- Found by the tactic `keepers_merged`. -/
theorem P9023373956956849285.correct : P9023373956956849285.Spec := by
  sequence_tactic Tactics.keepers_merged [A051937] [A051937.P9023373956956849285.f2, A051937.P9023373956956849285.f1, A051937.P9023373956956849285.f3, A051937.P9023373956956849285.a, A051937.P932862796901659075.a] []

end A051937

/-! ## A051937.P7607339896306761789

`∑[∑[n]]+lcm(2*n+1, n+1)`
-/

namespace A051937.P7607339896306761789
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + Nat.lcm (2 * n + 1) (n + 1)

end

end A051937.P7607339896306761789

namespace A051937

/-- `∑[∑[n]]+lcm(2*n+1, n+1)` -/
def P7607339896306761789.Spec : Prop :=
  ∀ n, (P7607339896306761789.a n : ℤ) = A051937 (n + 4)

end A051937

/-! ## A051937.P2078842821168404958

`Δ[C(n+2, 4)]+(2*n+1)*(n+1)`
-/

namespace A051937.P2078842821168404958
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 2) 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) + ((2 * n + 1) * (n + 1) : ℤ)

end

end A051937.P2078842821168404958

namespace A051937

/-- `Δ[C(n+2, 4)]+(2*n+1)*(n+1)` -/
def P2078842821168404958.Spec : Prop :=
  ∀ n, P2078842821168404958.a n = A051937 (n + 4)

end A051937

/-! ## A051937.P18425300744534235895

`∑[∑[gcd(n, 2*n)]]+(2*n+1)*(n+1)`
-/

namespace A051937.P18425300744534235895
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd n (2 * n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (2 * n + 1) * (n + 1)

end

end A051937.P18425300744534235895

namespace A051937

/-- `∑[∑[gcd(n, 2*n)]]+(2*n+1)*(n+1)` -/
def P18425300744534235895.Spec : Prop :=
  ∀ n, (P18425300744534235895.a n : ℤ) = A051937 (n + 4)

end A051937

/-! ## A051937.P1559158399209357836

`∑[A056000(n)+1]`
-/

namespace A051937.P1559158399209357836
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056000 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051937.P1559158399209357836

namespace A051937

/-- `∑[A056000(n)+1]` -/
def P1559158399209357836.Spec : Prop :=
  ∀ n, P1559158399209357836.a n = A051937 (n + 4)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1559158399209357836.correct : P1559158399209357836.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A051937] [A051937.P1559158399209357836.f1, A051937.P1559158399209357836.a, A051937.P932862796901659075.a] [A056000, A056000.P2824900671301424584.a]

end A051937

/-! ## A051937.P15759977306153787943

`∑[A155212(n)-1]`
-/

namespace A051937.P15759977306153787943
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155212 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051937.P15759977306153787943

namespace A051937

/-- `∑[A155212(n)-1]` -/
def P15759977306153787943.Spec : Prop :=
  ∀ n, P15759977306153787943.a n = A051937 (n + 4)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15759977306153787943.correct : P15759977306153787943.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A051937] [A051937.P15759977306153787943.f1, A051937.P15759977306153787943.a, A051937.P932862796901659075.a] [A155212, A155212.P18289356943293586603.a]

end A051937

/-! ## A051937.P413635599860396506

`∑[A051936(n+4)]`
-/

namespace A051937.P413635599860396506
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051936 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051937.P413635599860396506

namespace A051937

/-- `∑[A051936(n+4)]` -/
def P413635599860396506.Spec : Prop :=
  ∀ n, P413635599860396506.a n = A051937 (n + 4)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P413635599860396506.correct : P413635599860396506.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A051937] [A051937.P413635599860396506.f1, A051937.P413635599860396506.a, A051937.P932862796901659075.a] [A051936, A051936.P86888784931558620.a]

end A051937

/-! ## A051937.P18184179708373344671

`A005286(n)+n²`
-/

namespace A051937.P18184179708373344671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005286 n + (n ^ 2 : ℤ)

end

end A051937.P18184179708373344671

namespace A051937

/-- `A005286(n)+n²` -/
def P18184179708373344671.Spec : Prop :=
  ∀ n, P18184179708373344671.a n = A051937 (n + 4)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18184179708373344671.correct : P18184179708373344671.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A051937] [A051937.P18184179708373344671.a, A051937.P932862796901659075.a] [A005286, A005286.P17547056377097703813.a]

end A051937

/-! ## A051937.P3606217292006153572

`∑[A052905(n)+n]`
-/

namespace A051937.P3606217292006153572
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052905 n + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051937.P3606217292006153572

namespace A051937

/-- `∑[A052905(n)+n]` -/
def P3606217292006153572.Spec : Prop :=
  ∀ n, P3606217292006153572.a n = A051937 (n + 4)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3606217292006153572.correct : P3606217292006153572.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A051937] [A051937.P3606217292006153572.f1, A051937.P3606217292006153572.a, A051937.P932862796901659075.a] [A052905, A052905.P4963333039952962522.a]

end A051937

/-! ## A051937.P13692671207437300495

`n²+A005586(n)+1`
-/

namespace A051937.P13692671207437300495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) + (A005586 n + 1)

end

end A051937.P13692671207437300495

namespace A051937

/-- `n²+A005586(n)+1` -/
def P13692671207437300495.Spec : Prop :=
  ∀ n, P13692671207437300495.a n = A051937 (n + 4)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13692671207437300495.correct : P13692671207437300495.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A051937] [A051937.P13692671207437300495.a, A051937.P932862796901659075.a] [A005586, A005586.P9208734561395852364.a]

end A051937

/-! ## A051937.P257372856273746419

`A006503(n)+(n+1)²`
-/

namespace A051937.P257372856273746419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006503 n + ((n + 1) ^ 2 : ℤ)

end

end A051937.P257372856273746419

namespace A051937

/-- `A006503(n)+(n+1)²` -/
def P257372856273746419.Spec : Prop :=
  ∀ n, P257372856273746419.a n = A051937 (n + 4)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P257372856273746419.correct : P257372856273746419.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A051937] [A051937.P257372856273746419.a, A051937.P932862796901659075.a] [A006503, A006503.P12448017910382800998.a]

end A051937

/-! ## A051937.P17891142834691312502

`A134465(n+1)+∑[n]`
-/

namespace A051937.P17891142834691312502
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134465 (n + 1) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A051937.P17891142834691312502

namespace A051937

/-- `A134465(n+1)+∑[n]` -/
def P17891142834691312502.Spec : Prop :=
  ∀ n, P17891142834691312502.a n = A051937 (n + 4)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17891142834691312502.correct : P17891142834691312502.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A051937] [A051937.P17891142834691312502.f1, A051937.P17891142834691312502.a, A051937.P932862796901659075.a] [A134465, A134465.P16491643903936341346.a]

end A051937

/-!
# A051938: Truncated triangular numbers: a(n) = n*(n+1)/2 - 18.

The programs for A051938, the canonical program `A051938.P16307721232726486466` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A051938 has offset 6).

The definition of A051938 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+6)*(n+7)/2-18` (program `A051938.P14148397528713375741`, by `A051938.P14148397528713375741.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A051938.P16307721232726486466

`n+6+a(n-1)` with `a(0)=3`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A051938

/-- `n+6+a(n-1)` -/
def P16307721232726486466.Spec : Prop :=
  ∀ n, (P16307721232726486466.a n : ℤ) = A051938 (n + 6)

theorem P16307721232726486466.correct : P16307721232726486466.Spec := by
  intro n
  simp only [A051938, Nat.add_sub_cancel]

end A051938

/-! ## A051938.P8440918182148341646

`ogf((3+x-3x^2)/(1-3x+3x^2-x^3))`
-/

namespace A051938.P8440918182148341646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 1, -3] [1, -3, 3, -1] n

end

end A051938.P8440918182148341646

namespace A051938

/-- `ogf((3+x-3x^2)/(1-3x+3x^2-x^3))` -/
def P8440918182148341646.Spec : Prop :=
  ∀ n, P8440918182148341646.a n = A051938 (n + 6)

/-- Found by the tactic `generating_function`. -/
theorem P8440918182148341646.correct : P8440918182148341646.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A051938, Nat.add_sub_cancel, A051938.P8440918182148341646.a, A051938.P16307721232726486466.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A051938

/-! ## A051938.P14148397528713375741

`(n+6)*(n+7)/2-18`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A051938.P14148397528713375741
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 6) * (n + 7) : ℚ) / 2 - 18

end

end A051938.P14148397528713375741

namespace A051938

/-- `(n+6)*(n+7)/2-18` -/
def P14148397528713375741.Spec : Prop :=
  ∀ n, P14148397528713375741.a n = (A051938 (n + 6) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P14148397528713375741.correct : P14148397528713375741.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A051938, Nat.add_sub_cancel, A051938.P14148397528713375741.a, A051938.P16307721232726486466.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A051938, Nat.add_sub_cancel, A051938.P14148397528713375741.a, A051938.P16307721232726486466.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A051938

/-! ## A051938.P7250999211809484717

`∑[1+a(n-1)]` with `a(0)=3, a(1)=7`
-/

namespace A051938.P7250999211809484717
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3, 7] fun n f1 =>
  1 + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051938.P7250999211809484717

namespace A051938

/-- `∑[1+a(n-1)]` -/
def P7250999211809484717.Spec : Prop :=
  ∀ n, (P7250999211809484717.a n : ℤ) = A051938 (n + 6)

/-- Found by the tactic `keepers_merged`. -/
theorem P7250999211809484717.correct : P7250999211809484717.Spec := by
  sequence_tactic Tactics.keepers_merged [A051938] [A051938.P7250999211809484717.f1, A051938.P7250999211809484717.a, A051938.P16307721232726486466.a] []

end A051938

/-! ## A051938.P11983832259723100770

`C(n+3, 2)+4*n`
-/

namespace A051938.P11983832259723100770
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 3) 2 + 4 * n

end

end A051938.P11983832259723100770

namespace A051938

/-- `C(n+3, 2)+4*n` -/
def P11983832259723100770.Spec : Prop :=
  ∀ n, (P11983832259723100770.a n : ℤ) = A051938 (n + 6)

/-- Found by the tactic `keepers_merged`. -/
theorem P11983832259723100770.correct : P11983832259723100770.Spec := by
  sequence_tactic Tactics.keepers_merged [A051938] [A051938.P11983832259723100770.a, A051938.P16307721232726486466.a] []

end A051938

/-! ## A051938.P1182079519040954541

`6+a(n-1)+n` with `a(0)=3`
-/

namespace A051938.P1182079519040954541
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3] fun n a =>
  6 + a (n - 1) + n

end

end A051938.P1182079519040954541

namespace A051938

/-- `6+a(n-1)+n` -/
def P1182079519040954541.Spec : Prop :=
  ∀ n, (P1182079519040954541.a n : ℤ) = A051938 (n + 6)

/-- Found by the tactic `keepers_merged`. -/
theorem P1182079519040954541.correct : P1182079519040954541.Spec := by
  sequence_tactic Tactics.keepers_merged [A051938] [A051938.P1182079519040954541.a, A051938.P16307721232726486466.a] []

end A051938

/-! ## A051938.P13757035906604166835

`∑[ogf((3+x-3x^2)/(1-2x+x^2))]`
-/

namespace A051938.P13757035906604166835
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 1, -3] [1, -2, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051938.P13757035906604166835

namespace A051938

/-- `∑[ogf((3+x-3x^2)/(1-2x+x^2))]` -/
def P13757035906604166835.Spec : Prop :=
  ∀ n, P13757035906604166835.a n = A051938 (n + 6)

/-- Found by the tactic `keepers_merged`. -/
theorem P13757035906604166835.correct : P13757035906604166835.Spec := by
  sequence_tactic Tactics.keepers_merged [A051938] [A051938.P13757035906604166835.f1, A051938.P13757035906604166835.a, A051938.P16307721232726486466.a] []

end A051938

/-! ## A051938.P12042188315704779191

`∑[3%(n+3)+n+3]`
-/

namespace A051938.P12042188315704779191
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 % (n + 3) + (n + 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051938.P12042188315704779191

namespace A051938

/-- `∑[3%(n+3)+n+3]` -/
def P12042188315704779191.Spec : Prop :=
  ∀ n, (P12042188315704779191.a n : ℤ) = A051938 (n + 6)

end A051938

/-! ## A051938.P181367998180752413

`record[a(n-1)-(7-n)]` with `a(0)=3`
-/

namespace A051938.P181367998180752413
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [3] fun n f1 =>
  f1 (n - 1) - (7 - (n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A051938.P181367998180752413

namespace A051938

/-- `record[a(n-1)-(7-n)]` -/
def P181367998180752413.Spec : Prop :=
  ∀ n, P181367998180752413.a n = A051938 (n + 6)

end A051938

/-! ## A051938.P14642176442165720003

`∑[7-(6-a(n-1))%n]` with `a(0)=3`
-/

namespace A051938.P14642176442165720003
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [3] fun n f1 =>
  7 - Int.tmod (6 - f1 (n - 1)) (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051938.P14642176442165720003

namespace A051938

/-- `∑[7-(6-a(n-1))%n]` -/
def P14642176442165720003.Spec : Prop :=
  ∀ n, P14642176442165720003.a n = A051938 (n + 6)

end A051938

/-! ## A051938.P4844176914475334907

`∑[gcd(2, C(2, n+2))²+n+2]`
-/

namespace A051938.P4844176914475334907
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 2 (Nat.choose 2 (n + 2)) ^ 2 + (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051938.P4844176914475334907

namespace A051938

/-- `∑[gcd(2, C(2, n+2))²+n+2]` -/
def P4844176914475334907.Spec : Prop :=
  ∀ n, (P4844176914475334907.a n : ℤ) = A051938 (n + 6)

end A051938

/-! ## A051938.P5247202482004274549

`∑[floor(a(n-1)²/a(n-2))]` with `a(0)=3, a(1)=7, a(2)=8`
-/

namespace A051938.P5247202482004274549
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [3, 7, 8] fun n f1 =>
  ⌊(f1 (n - 1) ^ 2 : ℚ) / (f1 (n - 2) : ℚ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051938.P5247202482004274549

namespace A051938

/-- `∑[floor(a(n-1)²/a(n-2))]` -/
def P5247202482004274549.Spec : Prop :=
  ∀ n, P5247202482004274549.a n = A051938 (n + 6)

end A051938

/-! ## A051938.P1744668181333090655

`∑[a(n-1)-floor(4/(2-a(n-1)))]` with `a(0)=3`
-/

namespace A051938.P1744668181333090655
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [3] fun n f1 =>
  f1 (n - 1) - ⌊4 / (2 - f1 (n - 1) : ℚ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051938.P1744668181333090655

namespace A051938

/-- `∑[a(n-1)-floor(4/(2-a(n-1)))]` -/
def P1744668181333090655.Spec : Prop :=
  ∀ n, P1744668181333090655.a n = A051938 (n + 6)

end A051938

/-! ## A051938.P1011253352831908355

`∑[a(n-1)-(a(n-2)-a(n-1))]` with `a(0)=3, a(1)=7, a(2)=8`
-/

namespace A051938.P1011253352831908355
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [3, 7, 8] fun n f1 =>
  f1 (n - 1) - (f1 (n - 2) - f1 (n - 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051938.P1011253352831908355

namespace A051938

/-- `∑[a(n-1)-(a(n-2)-a(n-1))]` -/
def P1011253352831908355.Spec : Prop :=
  ∀ n, P1011253352831908355.a n = A051938 (n + 6)

/-- Found by the tactic `keepers_merged`. -/
theorem P1011253352831908355.correct : P1011253352831908355.Spec := by
  sequence_tactic Tactics.keepers_merged [A051938] [A051938.P1011253352831908355.f1, A051938.P1011253352831908355.a, A051938.P16307721232726486466.a] []

end A051938

/-! ## A051938.P12315899888759702091

`∑[A040006(n)+n]`
-/

namespace A051938.P12315899888759702091
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040006 n + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051938.P12315899888759702091

namespace A051938

/-- `∑[A040006(n)+n]` -/
def P12315899888759702091.Spec : Prop :=
  ∀ n, P12315899888759702091.a n = A051938 (n + 6)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12315899888759702091.correct : P12315899888759702091.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A051938] [A051938.P12315899888759702091.f1, A051938.P12315899888759702091.a, A051938.P16307721232726486466.a] [A040006, A040006.P13128849029103673888.a]

end A051938

/-! ## A051938.P13321809771693036466

`∑[A374359(n+1)+n+1]`
-/

namespace A051938.P13321809771693036466
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374359 (n + 1) + (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051938.P13321809771693036466

namespace A051938

/-- `∑[A374359(n+1)+n+1]` -/
def P13321809771693036466.Spec : Prop :=
  ∀ n, P13321809771693036466.a n = A051938 (n + 6)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13321809771693036466.correct : P13321809771693036466.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A051938] [A051938.P13321809771693036466.f1, A051938.P13321809771693036466.a, A051938.P16307721232726486466.a] [A374359, A374359.P3813628406924281627.a]

end A051938

/-! ## A051938.P7069894471129379417

`A273220(n+2)%A167469(n+1)`
-/

namespace A051938.P7069894471129379417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A273220 (n + 2)) (A167469 (n + 1))

end

end A051938.P7069894471129379417

namespace A051938

/-- `A273220(n+2)%A167469(n+1)` -/
def P7069894471129379417.Spec : Prop :=
  ∀ n, P7069894471129379417.a n = A051938 (n + 6)

end A051938

/-! ## A051938.P12096039074783802843

`record[∑[n+3]-10*n]`
-/

namespace A051938.P12096039074783802843
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - (10 * n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A051938.P12096039074783802843

namespace A051938

/-- `record[∑[n+3]-10*n]` -/
def P12096039074783802843.Spec : Prop :=
  ∀ n, P12096039074783802843.a n = A051938 (n + 6)

end A051938

/-! ## A051938.P8275441401459469921

`∑[A373011(2*(n+1))]`
-/

namespace A051938.P8275441401459469921
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373011 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051938.P8275441401459469921

namespace A051938

/-- `∑[A373011(2*(n+1))]` -/
def P8275441401459469921.Spec : Prop :=
  ∀ n, P8275441401459469921.a n = A051938 (n + 6)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8275441401459469921.correct : P8275441401459469921.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A051938] [A051938.P8275441401459469921.f1, A051938.P8275441401459469921.a, A051938.P16307721232726486466.a] [A373011, A373011.P18277648109206096857.a]

end A051938

/-! ## A051938.P16454437467160557013

`∑[dr(∑[3^n])+n+2]`
-/

namespace A051938.P16454437467160557013
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) + (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051938.P16454437467160557013

namespace A051938

/-- `∑[dr(∑[3^n])+n+2]` -/
def P16454437467160557013.Spec : Prop :=
  ∀ n, (P16454437467160557013.a n : ℤ) = A051938 (n + 6)

end A051938

/-!
# A051939: Truncated triangular pyramid numbers: a(n) = (n-5)*(n^2 + 8*n - 66)/6.

The programs for A051939, the canonical program `A051939.P12772201178984180736` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A051939 has offset 6).

The definition of A051939 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+1)*((n+6)²+8*(n+6)-66)/6` (program `A051939.P10276668743130899142`, by `A051939.P10276668743130899142.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A051939.P4541914072877231373

`ogf((3+x-3x^2)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A051939.P4541914072877231373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 1, -3] [1, -4, 6, -4, 1] n

end

end A051939.P4541914072877231373

namespace A051939

/-- `ogf((3+x-3x^2)/(1-4x+6x^2-4x^3+x^4))` -/
def P4541914072877231373.Spec : Prop :=
  ∀ n, P4541914072877231373.a n = A051939 (n + 6)

/-- Found by the tactic `generating_function`. -/
theorem P4541914072877231373.correct : P4541914072877231373.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A051939, Nat.add_sub_cancel, A051939.P4541914072877231373.a, A051939.P12772201178984180736.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A051939

/-! ## A051939.P10276668743130899142

`(n+1)*((n+6)²+8*(n+6)-66)/6`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A051939.P10276668743130899142
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℤ) * (((n + 6) ^ 2 + 8 * (n + 6) : ℤ) - 66) : ℚ) / 6

end

end A051939.P10276668743130899142

namespace A051939

/-- `(n+1)*((n+6)²+8*(n+6)-66)/6` -/
def P10276668743130899142.Spec : Prop :=
  ∀ n, P10276668743130899142.a n = (A051939 (n + 6) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P10276668743130899142.correct : P10276668743130899142.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A051939, Nat.add_sub_cancel, A051939.P10276668743130899142.a, A051939.P12772201178984180736.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A051939, Nat.add_sub_cancel, A051939.P10276668743130899142.a, A051939.P12772201178984180736.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A051939

/-! ## A051939.P12772201178984180736

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=3, a(1)=13, a(2)=31, a(3)=58`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A051939

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P12772201178984180736.Spec : Prop :=
  ∀ n, P12772201178984180736.a n = A051939 (n + 6)

theorem P12772201178984180736.correct : P12772201178984180736.Spec := by
  intro n
  simp only [A051939, Nat.add_sub_cancel]

end A051939

/-! ## A051939.P165903463849063668

`∑[∑[1+a(n-1)]]` with `a(0)=3, a(1)=7`
-/

namespace A051939.P165903463849063668
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [3, 7] fun n f2 =>
  1 + f2 (n - 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051939.P165903463849063668

namespace A051939

/-- `∑[∑[1+a(n-1)]]` -/
def P165903463849063668.Spec : Prop :=
  ∀ n, (P165903463849063668.a n : ℤ) = A051939 (n + 6)

/-- Found by the tactic `keepers_merged`. -/
theorem P165903463849063668.correct : P165903463849063668.Spec := by
  sequence_tactic Tactics.keepers_merged [A051939] [A051939.P165903463849063668.f2, A051939.P165903463849063668.f1, A051939.P165903463849063668.a, A051939.P12772201178984180736.a] []

end A051939

/-! ## A051939.P13044180986851170356

`∑[∑[ogf((3+x-3x^2)/(1-2x+x^2))]]`
-/

namespace A051939.P13044180986851170356
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 1, -3] [1, -2, 1] n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051939.P13044180986851170356

namespace A051939

/-- `∑[∑[ogf((3+x-3x^2)/(1-2x+x^2))]]` -/
def P13044180986851170356.Spec : Prop :=
  ∀ n, P13044180986851170356.a n = A051939 (n + 6)

/-- Found by the tactic `keepers_merged`. -/
theorem P13044180986851170356.correct : P13044180986851170356.Spec := by
  sequence_tactic Tactics.keepers_merged [A051939] [A051939.P13044180986851170356.f2, A051939.P13044180986851170356.f1, A051939.P13044180986851170356.a, A051939.P12772201178984180736.a] []

end A051939

/-! ## A051939.P16352398643217200032

`3*(n+1)²+C(n+2, 3)`
-/

namespace A051939.P16352398643217200032
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * (n + 1) ^ 2 + Nat.choose (n + 2) 3

end

end A051939.P16352398643217200032

namespace A051939

/-- `3*(n+1)²+C(n+2, 3)` -/
def P16352398643217200032.Spec : Prop :=
  ∀ n, (P16352398643217200032.a n : ℤ) = A051939 (n + 6)

/-- Found by the tactic `keepers_merged`. -/
theorem P16352398643217200032.correct : P16352398643217200032.Spec := by
  sequence_tactic Tactics.keepers_merged [A051939] [A051939.P16352398643217200032.a, A051939.P12772201178984180736.a] []

end A051939

/-! ## A051939.P9944150811686574078

`∑[∑[n+3]+n]+lcm(n, n+1)`
-/

namespace A051939.P9944150811686574078
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + Nat.lcm n (n + 1)

end

end A051939.P9944150811686574078

namespace A051939

/-- `∑[∑[n+3]+n]+lcm(n, n+1)` -/
def P9944150811686574078.Spec : Prop :=
  ∀ n, (P9944150811686574078.a n : ℤ) = A051939 (n + 6)

end A051939

/-! ## A051939.P6255712067168382912

`∑[C(n+3, 2)]+(n+1)*2*n`
-/

namespace A051939.P6255712067168382912
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 3) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n + 1) * (2 * n)

end

end A051939.P6255712067168382912

namespace A051939

/-- `∑[C(n+3, 2)]+(n+1)*2*n` -/
def P6255712067168382912.Spec : Prop :=
  ∀ n, (P6255712067168382912.a n : ℤ) = A051939 (n + 6)

/-- Found by the tactic `offset_window_closers`. -/
theorem P6255712067168382912.correct : P6255712067168382912.Spec := by
  sequence_tactic Tactics.offset_window_closers [A051939] [A051939.P6255712067168382912.f1, A051939.P6255712067168382912.a, A051939.P12772201178984180736.a] []

end A051939

/-! ## A051939.P8448939605321963648

`∑[A302537(n)+2]`
-/

namespace A051939.P8448939605321963648
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302537 n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051939.P8448939605321963648

namespace A051939

/-- `∑[A302537(n)+2]` -/
def P8448939605321963648.Spec : Prop :=
  ∀ n, P8448939605321963648.a n = A051939 (n + 6)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8448939605321963648.correct : P8448939605321963648.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A051939] [A051939.P8448939605321963648.f1, A051939.P8448939605321963648.a, A051939.P12772201178984180736.a] [A302537, A302537.P18275586766582321166.a]

end A051939

/-! ## A051939.P17967252655685786921

`∑[A056119(n)+3]`
-/

namespace A051939.P17967252655685786921
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056119 n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051939.P17967252655685786921

namespace A051939

/-- `∑[A056119(n)+3]` -/
def P17967252655685786921.Spec : Prop :=
  ∀ n, P17967252655685786921.a n = A051939 (n + 6)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17967252655685786921.correct : P17967252655685786921.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A051939] [A051939.P17967252655685786921.f1, A051939.P17967252655685786921.a, A051939.P12772201178984180736.a] [A056119, A056119.P5102318218274202597.a]

end A051939

/-! ## A051939.P6884276525561355836

`∑[A016945(n)]+∑[∑[n]]`
-/

namespace A051939.P6884276525561355836
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016945 n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

end

end A051939.P6884276525561355836

namespace A051939

/-- `∑[A016945(n)]+∑[∑[n]]` -/
def P6884276525561355836.Spec : Prop :=
  ∀ n, P6884276525561355836.a n = A051939 (n + 6)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6884276525561355836.correct : P6884276525561355836.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A051939] [A051939.P6884276525561355836.f1, A051939.P6884276525561355836.f3, A051939.P6884276525561355836.f2, A051939.P6884276525561355836.a, A051939.P12772201178984180736.a] [A016945, A016945.P12463160785118576711.a]

end A051939

/-! ## A051939.P10686995133974769422

`A096957(n)-3*(n+1)`
-/

namespace A051939.P10686995133974769422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096957 n - (3 * (n + 1) : ℤ)

end

end A051939.P10686995133974769422

namespace A051939

/-- `A096957(n)-3*(n+1)` -/
def P10686995133974769422.Spec : Prop :=
  ∀ n, P10686995133974769422.a n = A051939 (n + 6)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10686995133974769422.correct : P10686995133974769422.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A051939] [A051939.P10686995133974769422.a, A051939.P12772201178984180736.a] [A096957, A096957.P6581323205033692975.a]

end A051939

/-! ## A051939.P1885239776363881662

`∑[A155212(n)]+(n+1)²`
-/

namespace A051939.P1885239776363881662
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155212 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + ((n + 1) ^ 2 : ℤ)

end

end A051939.P1885239776363881662

namespace A051939

/-- `∑[A155212(n)]+(n+1)²` -/
def P1885239776363881662.Spec : Prop :=
  ∀ n, P1885239776363881662.a n = A051939 (n + 6)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1885239776363881662.correct : P1885239776363881662.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A051939] [A051939.P1885239776363881662.f1, A051939.P1885239776363881662.a, A051939.P12772201178984180736.a] [A155212, A155212.P18289356943293586603.a]

end A051939

/-! ## A051939.P14236159347074555845

`A033428(n+1)+∑[∑[n]]`
-/

namespace A051939.P14236159347074555845
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033428 (n + 1) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A051939.P14236159347074555845

namespace A051939

/-- `A033428(n+1)+∑[∑[n]]` -/
def P14236159347074555845.Spec : Prop :=
  ∀ n, P14236159347074555845.a n = A051939 (n + 6)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14236159347074555845.correct : P14236159347074555845.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A051939] [A051939.P14236159347074555845.f2, A051939.P14236159347074555845.f1, A051939.P14236159347074555845.a, A051939.P12772201178984180736.a] [A033428, A033428.P10473664201403486648.a]

end A051939

/-! ## A051939.P15375723332249163951

`A060488(n+3)+n²-1`
-/

namespace A051939.P15375723332249163951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060488 (n + 3) + ((n ^ 2 : ℤ) - 1)

end

end A051939.P15375723332249163951

namespace A051939

/-- `A060488(n+3)+n²-1` -/
def P15375723332249163951.Spec : Prop :=
  ∀ n, P15375723332249163951.a n = A051939 (n + 6)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15375723332249163951.correct : P15375723332249163951.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A051939] [A051939.P15375723332249163951.a, A051939.P12772201178984180736.a] [A060488, A060488.P15699752526811509753.a]

end A051939

/-! ## A051939.P2922069288743495872

`∑[∑[n+1]]+∑[A016873(n)]`
-/

namespace A051939.P2922069288743495872
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016873 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + ∑ j ∈ Finset.range (n + 1), f3 j

end

end A051939.P2922069288743495872

namespace A051939

/-- `∑[∑[n+1]]+∑[A016873(n)]` -/
def P2922069288743495872.Spec : Prop :=
  ∀ n, P2922069288743495872.a n = A051939 (n + 6)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2922069288743495872.correct : P2922069288743495872.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A051939] [A051939.P2922069288743495872.f2, A051939.P2922069288743495872.f1, A051939.P2922069288743495872.f3, A051939.P2922069288743495872.a, A051939.P12772201178984180736.a] [A016873, A016873.P366335242068170250.a]

end A051939

/-! ## A051939.P9470547266916707487

`A046092(n)+∑[∑[n+2]+1]`
-/

namespace A051939.P9470547266916707487
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046092 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A051939.P9470547266916707487

namespace A051939

/-- `A046092(n)+∑[∑[n+2]+1]` -/
def P9470547266916707487.Spec : Prop :=
  ∀ n, P9470547266916707487.a n = A051939 (n + 6)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9470547266916707487.correct : P9470547266916707487.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A051939] [A051939.P9470547266916707487.f2, A051939.P9470547266916707487.f1, A051939.P9470547266916707487.a, A051939.P12772201178984180736.a] [A046092, A046092.P16411658895297056450.a]

end A051939

/-! ## A051939.P17864664135666622484

`A033816(n)+A005586(n)`
-/

namespace A051939.P17864664135666622484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033816 n + A005586 n

end

end A051939.P17864664135666622484

namespace A051939

/-- `A033816(n)+A005586(n)` -/
def P17864664135666622484.Spec : Prop :=
  ∀ n, P17864664135666622484.a n = A051939 (n + 6)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17864664135666622484.correct : P17864664135666622484.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A051939] [A051939.P17864664135666622484.a, A051939.P12772201178984180736.a] [A005586, A005586.P9208734561395852364.a, A033816, A033816.P2874186077373317365.a]

end A051939

/-! ## A051939.P13844088222159917218

`A062748(n)+A046092(n)`
-/

namespace A051939.P13844088222159917218
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062748 n + A046092 n

end

end A051939.P13844088222159917218

namespace A051939

/-- `A062748(n)+A046092(n)` -/
def P13844088222159917218.Spec : Prop :=
  ∀ n, P13844088222159917218.a n = A051939 (n + 6)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13844088222159917218.correct : P13844088222159917218.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A051939] [A051939.P13844088222159917218.a, A051939.P12772201178984180736.a] [A046092, A046092.P16411658895297056450.a, A062748, A062748.P14956383250975312494.a, A000292, A000292.P18322089543142633594.a]

end A051939

/-! ## A051939.P6275225876877094588

`A164013(n)+A050407(n)`
-/

namespace A051939.P6275225876877094588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164013 n + A050407 n

end

end A051939.P6275225876877094588

namespace A051939

/-- `A164013(n)+A050407(n)` -/
def P6275225876877094588.Spec : Prop :=
  ∀ n, P6275225876877094588.a n = A051939 (n + 6)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6275225876877094588.correct : P6275225876877094588.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A051939] [A051939.P6275225876877094588.a, A051939.P12772201178984180736.a] [A050407, A050407.P1701616867197434212.a, A164013, A164013.P13452208721261249083.a]

end A051939

/-!
# A051940: Truncated triangular numbers: n*(n+1)/2 - 3*t*(t+1)/2 with t=4.

The programs for A051940, the canonical program `A051940.P16647939982408799639` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A051940 has offset 8).

The definition of A051940 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A051940.P16647939982408799639

`n+8+a(n-1)` with `a(0)=6`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A051940

/-- `n+8+a(n-1)` -/
def P16647939982408799639.Spec : Prop :=
  ∀ n, (P16647939982408799639.a n : ℤ) = A051940 (n + 8)

theorem P16647939982408799639.correct : P16647939982408799639.Spec := by
  intro n
  simp only [A051940, Nat.add_sub_cancel]

end A051940

/-! ## A051940.P1028966109673630582

`ogf((6-3x-2x^2)/(1-3x+3x^2-x^3))`
-/

namespace A051940.P1028966109673630582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [6, -3, -2] [1, -3, 3, -1] n

end

end A051940.P1028966109673630582

namespace A051940

/-- `ogf((6-3x-2x^2)/(1-3x+3x^2-x^3))` -/
def P1028966109673630582.Spec : Prop :=
  ∀ n, P1028966109673630582.a n = A051940 (n + 8)

/-- Found by the tactic `generating_function`. -/
theorem P1028966109673630582.correct : P1028966109673630582.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A051940, Nat.add_sub_cancel, A051940.P1028966109673630582.a, A051940.P16647939982408799639.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A051940

/-! ## A051940.P11846708595095572386

`(n+8)*(n+9)/2-30`
-/

namespace A051940.P11846708595095572386
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 8) * (n + 9) : ℚ) / 2 - 30

end

end A051940.P11846708595095572386

namespace A051940

/-- `(n+8)*(n+9)/2-30` -/
def P11846708595095572386.Spec : Prop :=
  ∀ n, P11846708595095572386.a n = (A051940 (n + 8) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P11846708595095572386.correct : P11846708595095572386.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A051940, Nat.add_sub_cancel, A051940.P11846708595095572386.a, A051940.P16647939982408799639.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A051940, Nat.add_sub_cancel, A051940.P11846708595095572386.a, A051940.P16647939982408799639.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A051940

/-! ## A051940.P7139377892684346441

`∑[8+gcd(n, n)]-2`
-/

namespace A051940.P7139377892684346441
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8 + Nat.gcd n n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 2

end

end A051940.P7139377892684346441

namespace A051940

/-- `∑[8+gcd(n, n)]-2` -/
def P7139377892684346441.Spec : Prop :=
  ∀ n, P7139377892684346441.a n = A051940 (n + 8)

end A051940

/-! ## A051940.P1777972676396478654

`∑[8+and(n, n)]-2`
-/

namespace A051940.P1777972676396478654
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8 + Nat.land n n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 2

end

end A051940.P1777972676396478654

namespace A051940

/-- `∑[8+and(n, n)]-2` -/
def P1777972676396478654.Spec : Prop :=
  ∀ n, P1777972676396478654.a n = A051940 (n + 8)

end A051940

/-! ## A051940.P18344558352896074447

`∑[8+or(n, n)]-2`
-/

namespace A051940.P18344558352896074447
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8 + Nat.lor n n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 2

end

end A051940.P18344558352896074447

namespace A051940

/-- `∑[8+or(n, n)]-2` -/
def P18344558352896074447.Spec : Prop :=
  ∀ n, P18344558352896074447.a n = A051940 (n + 8)

end A051940

/-! ## A051940.P3168794103768713425

`∑[n]+or(6, 8*n)`
-/

namespace A051940.P3168794103768713425
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + Nat.lor 6 (8 * n)

end

end A051940.P3168794103768713425

namespace A051940

/-- `∑[n]+or(6, 8*n)` -/
def P3168794103768713425.Spec : Prop :=
  ∀ n, (P3168794103768713425.a n : ℤ) = A051940 (n + 8)

end A051940

/-! ## A051940.P10739786365942195334

`∑[1+a(n-1)]` with `a(0)=6, a(1)=9`
-/

namespace A051940.P10739786365942195334
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [6, 9] fun n f1 =>
  1 + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051940.P10739786365942195334

namespace A051940

/-- `∑[1+a(n-1)]` -/
def P10739786365942195334.Spec : Prop :=
  ∀ n, (P10739786365942195334.a n : ℤ) = A051940 (n + 8)

/-- Found by the tactic `keepers_merged`. -/
theorem P10739786365942195334.correct : P10739786365942195334.Spec := by
  sequence_tactic Tactics.keepers_merged [A051940] [A051940.P10739786365942195334.f1, A051940.P10739786365942195334.a, A051940.P16647939982408799639.a] []

end A051940

/-! ## A051940.P9273800930413274850

`C(4+n, 2)+5*n`
-/

namespace A051940.P9273800930413274850
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (4 + n) 2 + 5 * n

end

end A051940.P9273800930413274850

namespace A051940

/-- `C(4+n, 2)+5*n` -/
def P9273800930413274850.Spec : Prop :=
  ∀ n, (P9273800930413274850.a n : ℤ) = A051940 (n + 8)

end A051940

/-! ## A051940.P16805211654252969944

`8+a(n-1)+n` with `a(0)=6`
-/

namespace A051940.P16805211654252969944
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [6] fun n a =>
  8 + a (n - 1) + n

end

end A051940.P16805211654252969944

namespace A051940

/-- `8+a(n-1)+n` -/
def P16805211654252969944.Spec : Prop :=
  ∀ n, (P16805211654252969944.a n : ℤ) = A051940 (n + 8)

/-- Found by the tactic `keepers_merged`. -/
theorem P16805211654252969944.correct : P16805211654252969944.Spec := by
  sequence_tactic Tactics.keepers_merged [A051940] [A051940.P16805211654252969944.a, A051940.P16647939982408799639.a] []

end A051940

/-! ## A051940.P3343316006967588367

`∑[2%(n+2)+n+6]`
-/

namespace A051940.P3343316006967588367
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 % (n + 2) + n + 6

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051940.P3343316006967588367

namespace A051940

/-- `∑[2%(n+2)+n+6]` -/
def P3343316006967588367.Spec : Prop :=
  ∀ n, (P3343316006967588367.a n : ℤ) = A051940 (n + 8)

end A051940

/-! ## A051940.P10969739560716357930

`record[a(n-1)-(9-n)]` with `a(0)=6`
-/

namespace A051940.P10969739560716357930
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [6] fun n f1 =>
  f1 (n - 1) - (9 - (n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A051940.P10969739560716357930

namespace A051940

/-- `record[a(n-1)-(9-n)]` -/
def P10969739560716357930.Spec : Prop :=
  ∀ n, P10969739560716357930.a n = A051940 (n + 8)

end A051940

/-! ## A051940.P5532660953853565938

`record[(3-n)²-C(n+3, 2)]`
-/

namespace A051940.P5532660953853565938
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 - (n : ℤ)) ^ 2 - (Nat.choose (n + 3) 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A051940.P5532660953853565938

namespace A051940

/-- `record[(3-n)²-C(n+3, 2)]` -/
def P5532660953853565938.Spec : Prop :=
  ∀ n, P5532660953853565938.a n = A051940 (n + 8)

end A051940

/-! ## A051940.P4944574155682056332

`∑[2*ceil(atan(n+1))+4+n]`
-/

namespace A051940.P4944574155682056332
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ⌈Real.arctan (n + 1 : ℝ)⌉ + 4 + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051940.P4944574155682056332

namespace A051940

/-- `∑[2*ceil(atan(n+1))+4+n]` -/
def P4944574155682056332.Spec : Prop :=
  ∀ n, P4944574155682056332.a n = A051940 (n + 8)

end A051940

/-! ## A051940.P5086371590113593912

`floor((n+3)²-lcm(n-2, n-3)/2)`
-/

namespace A051940.P5086371590113593912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((n + 3) ^ 2 : ℚ) - (Int.lcm ((n : ℤ) - 2) ((n : ℤ) - 3) : ℚ) / 2⌋

end

end A051940.P5086371590113593912

namespace A051940

/-- `floor((n+3)²-lcm(n-2, n-3)/2)` -/
def P5086371590113593912.Spec : Prop :=
  ∀ n, P5086371590113593912.a n = A051940 (n + 8)

end A051940

/-! ## A051940.P17635436320830793794

`∑[A171463(n+1)+5]`
-/

namespace A051940.P17635436320830793794
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171463 (n + 1) + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051940.P17635436320830793794

namespace A051940

/-- `∑[A171463(n+1)+5]` -/
def P17635436320830793794.Spec : Prop :=
  ∀ n, P17635436320830793794.a n = A051940 (n + 8)

end A051940

/-! ## A051940.P536286349217047611

`∑[A114637(n+1)+6]`
-/

namespace A051940.P536286349217047611
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114637 (n + 1) + 6

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051940.P536286349217047611

namespace A051940

/-- `∑[A114637(n+1)+6]` -/
def P536286349217047611.Spec : Prop :=
  ∀ n, P536286349217047611.a n = A051940 (n + 8)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P536286349217047611.correct : P536286349217047611.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A051940] [A051940.P536286349217047611.f1, A051940.P536286349217047611.a, A051940.P16647939982408799639.a] [A114637, A114637.P14184851687716568581.a]

end A051940

/-! ## A051940.P14414631869763754683

`∑[A040002(n)+4+n]`
-/

namespace A051940.P14414631869763754683
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040002 n + 4 + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051940.P14414631869763754683

namespace A051940

/-- `∑[A040002(n)+4+n]` -/
def P14414631869763754683.Spec : Prop :=
  ∀ n, P14414631869763754683.a n = A051940 (n + 8)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14414631869763754683.correct : P14414631869763754683.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A051940] [A051940.P14414631869763754683.f1, A051940.P14414631869763754683.a, A051940.P16647939982408799639.a] [A040002, A040002.P1122124363744800785.a]

end A051940

/-! ## A051940.P371113749547339521

`∑[A122553(n)+5+n]`
-/

namespace A051940.P371113749547339521
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122553 n + 5 + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051940.P371113749547339521

namespace A051940

/-- `∑[A122553(n)+5+n]` -/
def P371113749547339521.Spec : Prop :=
  ∀ n, P371113749547339521.a n = A051940 (n + 8)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P371113749547339521.correct : P371113749547339521.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A051940] [A051940.P371113749547339521.f1, A051940.P371113749547339521.a, A051940.P16647939982408799639.a] [A122553, A122553.P3927573479016407879.a]

end A051940

/-! ## A051940.P12109794833740359957

`∑[A158388(n)+7+n]`
-/

namespace A051940.P12109794833740359957
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158388 n + 7 + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051940.P12109794833740359957

namespace A051940

/-- `∑[A158388(n)+7+n]` -/
def P12109794833740359957.Spec : Prop :=
  ∀ n, P12109794833740359957.a n = A051940 (n + 8)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12109794833740359957.correct : P12109794833740359957.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A051940] [A051940.P12109794833740359957.f1, A051940.P12109794833740359957.a, A051940.P16647939982408799639.a] [A158388, A158388.P823335204625964685.a]

end A051940

/-!
# A051941: Truncated triangular pyramid numbers: a(n) = (n-7)*(n^2 + 10*n - 108)/6, n >= 8.

The programs for A051941, the canonical program `A051941.P11683458766758865164` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A051941 has offset 8).

The definition of A051941 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+1)*((n+8)²+10*(n+8)-108)/6` (program `A051941.P17033895385584846688`, by `A051941.P17033895385584846688.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A051941.P6017759014023586477

`ogf((6-3x-2x^2)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A051941.P6017759014023586477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [6, -3, -2] [1, -4, 6, -4, 1] n

end

end A051941.P6017759014023586477

namespace A051941

/-- `ogf((6-3x-2x^2)/(1-4x+6x^2-4x^3+x^4))` -/
def P6017759014023586477.Spec : Prop :=
  ∀ n, P6017759014023586477.a n = A051941 (n + 8)

/-- Found by the tactic `generating_function`. -/
theorem P6017759014023586477.correct : P6017759014023586477.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A051941, Nat.add_sub_cancel, A051941.P6017759014023586477.a, A051941.P11683458766758865164.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A051941

/-! ## A051941.P17033895385584846688

`(n+1)*((n+8)²+10*(n+8)-108)/6`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A051941.P17033895385584846688
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℤ) * (((n + 8) ^ 2 + 10 * (n + 8) : ℤ) - 108) : ℚ) / 6

end

end A051941.P17033895385584846688

namespace A051941

/-- `(n+1)*((n+8)²+10*(n+8)-108)/6` -/
def P17033895385584846688.Spec : Prop :=
  ∀ n, P17033895385584846688.a n = (A051941 (n + 8) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P17033895385584846688.correct : P17033895385584846688.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A051941, Nat.add_sub_cancel, A051941.P17033895385584846688.a, A051941.P11683458766758865164.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A051941, Nat.add_sub_cancel, A051941.P17033895385584846688.a, A051941.P11683458766758865164.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A051941

/-! ## A051941.P11683458766758865164

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=6, a(1)=21, a(2)=46, a(3)=82`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A051941

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P11683458766758865164.Spec : Prop :=
  ∀ n, P11683458766758865164.a n = A051941 (n + 8)

theorem P11683458766758865164.correct : P11683458766758865164.Spec := by
  intro n
  simp only [A051941, Nat.add_sub_cancel]

end A051941

/-! ## A051941.P9600673207732561559

`∑[∑[1+a(n-1)]]` with `a(0)=6, a(1)=9`
-/

namespace A051941.P9600673207732561559
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [6, 9] fun n f2 =>
  1 + f2 (n - 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051941.P9600673207732561559

namespace A051941

/-- `∑[∑[1+a(n-1)]]` -/
def P9600673207732561559.Spec : Prop :=
  ∀ n, (P9600673207732561559.a n : ℤ) = A051941 (n + 8)

/-- Found by the tactic `keepers_merged`. -/
theorem P9600673207732561559.correct : P9600673207732561559.Spec := by
  sequence_tactic Tactics.keepers_merged [A051941] [A051941.P9600673207732561559.f2, A051941.P9600673207732561559.f1, A051941.P9600673207732561559.a, A051941.P11683458766758865164.a] []

end A051941

/-! ## A051941.P2943444919522837294

`∑[ogf((-6+3x+2x^2)/(-1+3x-3x^2+x^3))]`
-/

namespace A051941.P2943444919522837294
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [6, -3, -2] [1, -3, 3, -1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051941.P2943444919522837294

namespace A051941

/-- `∑[ogf((-6+3x+2x^2)/(-1+3x-3x^2+x^3))]` -/
def P2943444919522837294.Spec : Prop :=
  ∀ n, P2943444919522837294.a n = A051941 (n + 8)

/-- Found by the tactic `keepers_merged`. -/
theorem P2943444919522837294.correct : P2943444919522837294.Spec := by
  sequence_tactic Tactics.keepers_merged [A051941] [A051941.P2943444919522837294.f1, A051941.P2943444919522837294.a, A051941.P11683458766758865164.a] []

end A051941

/-! ## A051941.P1459491499643845518

`∑[9*n+6]+∑[C(n, 2)]`
-/

namespace A051941.P1459491499643845518
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9 * n + 6

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + ∑ j ∈ Finset.range (n + 1), f2 j

end

end A051941.P1459491499643845518

namespace A051941

/-- `∑[9*n+6]+∑[C(n, 2)]` -/
def P1459491499643845518.Spec : Prop :=
  ∀ n, (P1459491499643845518.a n : ℤ) = A051941 (n + 8)

/-- Found by the tactic `keepers_merged`. -/
theorem P1459491499643845518.correct : P1459491499643845518.Spec := by
  sequence_tactic Tactics.keepers_merged [A051941] [A051941.P1459491499643845518.f1, A051941.P1459491499643845518.f2, A051941.P1459491499643845518.a, A051941.P11683458766758865164.a] []

end A051941

/-! ## A051941.P16549005816800753973

`C(4*(n+1)-n, 2)+C(n+1, 3)`
-/

namespace A051941.P16549005816800753973
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ((4 * (n + 1) : ℤ) - (n : ℤ)).toNat 2 + Nat.choose (n + 1) 3

end

end A051941.P16549005816800753973

namespace A051941

/-- `C(4*(n+1)-n, 2)+C(n+1, 3)` -/
def P16549005816800753973.Spec : Prop :=
  ∀ n, (P16549005816800753973.a n : ℤ) = A051941 (n + 8)

end A051941

/-! ## A051941.P7068634433503923908

`∑[∑[n+3]+n+2]+lcm(2*n+1, n+1)`
-/

namespace A051941.P7068634433503923908
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + Nat.lcm (2 * n + 1) (n + 1)

end

end A051941.P7068634433503923908

namespace A051941

/-- `∑[∑[n+3]+n+2]+lcm(2*n+1, n+1)` -/
def P7068634433503923908.Spec : Prop :=
  ∀ n, (P7068634433503923908.a n : ℤ) = A051941 (n + 8)

end A051941

/-! ## A051941.P8513595960696845474

`A096957(n)+∑[2*n]`
-/

namespace A051941.P8513595960696845474
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096957 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A051941.P8513595960696845474

namespace A051941

/-- `A096957(n)+∑[2*n]` -/
def P8513595960696845474.Spec : Prop :=
  ∀ n, P8513595960696845474.a n = A051941 (n + 8)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8513595960696845474.correct : P8513595960696845474.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A051941] [A051941.P8513595960696845474.f1, A051941.P8513595960696845474.a, A051941.P11683458766758865164.a] [A096957, A096957.P6581323205033692975.a]

end A051941

/-! ## A051941.P6991320714829499693

`∑[∑[n+1]]+∑[A016969(n)+n]`
-/

namespace A051941.P6991320714829499693
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016969 n + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + ∑ j ∈ Finset.range (n + 1), f3 j

end

end A051941.P6991320714829499693

namespace A051941

/-- `∑[∑[n+1]]+∑[A016969(n)+n]` -/
def P6991320714829499693.Spec : Prop :=
  ∀ n, P6991320714829499693.a n = A051941 (n + 8)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6991320714829499693.correct : P6991320714829499693.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A051941] [A051941.P6991320714829499693.f2, A051941.P6991320714829499693.f1, A051941.P6991320714829499693.f3, A051941.P6991320714829499693.a, A051941.P11683458766758865164.a] [A016969, A016969.P9377817521032485226.a]

end A051941

/-! ## A051941.P9162896834054696381

`3*(n+1)²+∑[A000217(n+2)]`
-/

namespace A051941.P9162896834054696381
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * (n + 1) ^ 2 : ℤ) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051941.P9162896834054696381

namespace A051941

/-- `3*(n+1)²+∑[A000217(n+2)]` -/
def P9162896834054696381.Spec : Prop :=
  ∀ n, P9162896834054696381.a n = A051941 (n + 8)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9162896834054696381.correct : P9162896834054696381.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A051941] [A051941.P9162896834054696381.f1, A051941.P9162896834054696381.a, A051941.P11683458766758865164.a] [A000217, A000217.P10269402890581615239.a]

end A051941

/-! ## A051941.P7721847908947745275

`A161680(n)+A087863(n)`
-/

namespace A051941.P7721847908947745275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161680 n + A087863 n

end

end A051941.P7721847908947745275

namespace A051941

/-- `A161680(n)+A087863(n)` -/
def P7721847908947745275.Spec : Prop :=
  ∀ n, P7721847908947745275.a n = A051941 (n + 8)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7721847908947745275.correct : P7721847908947745275.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A051941] [A051941.P7721847908947745275.a, A051941.P11683458766758865164.a] [A087863, A087863.P10061681790655702229.a, A161680, A161680.P17206074215489759881.a]

end A051941

/-! ## A051941.P12208471153687650804

`A046092(n)+A023545(n+1)`
-/

namespace A051941.P12208471153687650804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046092 n + A023545 (n + 1)

end

end A051941.P12208471153687650804

namespace A051941

/-- `A046092(n)+A023545(n+1)` -/
def P12208471153687650804.Spec : Prop :=
  ∀ n, P12208471153687650804.a n = A051941 (n + 8)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12208471153687650804.correct : P12208471153687650804.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A051941] [A051941.P12208471153687650804.a, A051941.P11683458766758865164.a] [A023545, A023545.P13939464609245961382.a, A046092, A046092.P16411658895297056450.a]

end A051941

/-! ## A051941.P10918055851513379874

`A101853(n+1)+A045943(n)`
-/

namespace A051941.P10918055851513379874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101853 (n + 1) + A045943 n

end

end A051941.P10918055851513379874

namespace A051941

/-- `A101853(n+1)+A045943(n)` -/
def P10918055851513379874.Spec : Prop :=
  ∀ n, P10918055851513379874.a n = A051941 (n + 8)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10918055851513379874.correct : P10918055851513379874.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A051941] [A051941.P10918055851513379874.a, A051941.P11683458766758865164.a] [A045943, A045943.P17051650107671239344.a, A101853, A101853.P7519071076366296963.a]

end A051941

/-! ## A051941.P13162196811994428697

`A188554(n+1)+A060626(n)`
-/

namespace A051941.P13162196811994428697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188554 (n + 1) + A060626 n

end

end A051941.P13162196811994428697

namespace A051941

/-- `A188554(n+1)+A060626(n)` -/
def P13162196811994428697.Spec : Prop :=
  ∀ n, P13162196811994428697.a n = A051941 (n + 8)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13162196811994428697.correct : P13162196811994428697.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A051941] [A051941.P13162196811994428697.a, A051941.P11683458766758865164.a] [A060626, A060626.P7741157105463878735.a, A188554, A188554.P14290473559890551000.a]

end A051941

/-! ## A051941.P8234525803357481874

`A222001(n+1)+A067725(n)`
-/

namespace A051941.P8234525803357481874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222001 (n + 1) + A067725 n

end

end A051941.P8234525803357481874

namespace A051941

/-- `A222001(n+1)+A067725(n)` -/
def P8234525803357481874.Spec : Prop :=
  ∀ n, P8234525803357481874.a n = A051941 (n + 8)

end A051941

/-! ## A051941.P8894480766338361882

`A180863(n+2)+A005581(n)`
-/

namespace A051941.P8894480766338361882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180863 (n + 2) + A005581 n

end

end A051941.P8894480766338361882

namespace A051941

/-- `A180863(n+2)+A005581(n)` -/
def P8894480766338361882.Spec : Prop :=
  ∀ n, P8894480766338361882.a n = A051941 (n + 8)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8894480766338361882.correct : P8894480766338361882.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A051941] [A051941.P8894480766338361882.a, A051941.P11683458766758865164.a] [A005581, A005581.P11014497433873413039.a, A180863, A180863.P2140346056879836369.a]

end A051941

/-! ## A051941.P14253179786556466999

`A085788(n+1)-A135036(n+1)`
-/

namespace A051941.P14253179786556466999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085788 (n + 1) - A135036 (n + 1)

end

end A051941.P14253179786556466999

namespace A051941

/-- `A085788(n+1)-A135036(n+1)` -/
def P14253179786556466999.Spec : Prop :=
  ∀ n, P14253179786556466999.a n = A051941 (n + 8)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14253179786556466999.correct : P14253179786556466999.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A051941] [A051941.P14253179786556466999.a, A051941.P11683458766758865164.a] [A085788, A085788.P121239800999454845.a, A135036, A135036.P12580897130464135907.a]

end A051941

/-! ## A051941.P3735187899942375695

`A023545(n+1)+2*A002378(n)`
-/

namespace A051941.P3735187899942375695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023545 (n + 1) + 2 * A002378 n

end

end A051941.P3735187899942375695

namespace A051941

/-- `A023545(n+1)+2*A002378(n)` -/
def P3735187899942375695.Spec : Prop :=
  ∀ n, P3735187899942375695.a n = A051941 (n + 8)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3735187899942375695.correct : P3735187899942375695.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A051941] [A051941.P3735187899942375695.a, A051941.P11683458766758865164.a] [A002378, A002378.P6342434596694243671.a, A023545, A023545.P13939464609245961382.a]

end A051941

/-! ## A051941.P13456952239164099177

`A126264(n+1)-A167541(n+6)`
-/

namespace A051941.P13456952239164099177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126264 (n + 1) - A167541 (n + 6)

end

end A051941.P13456952239164099177

namespace A051941

/-- `A126264(n+1)-A167541(n+6)` -/
def P13456952239164099177.Spec : Prop :=
  ∀ n, P13456952239164099177.a n = A051941 (n + 8)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13456952239164099177.correct : P13456952239164099177.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A051941] [A051941.P13456952239164099177.a, A051941.P11683458766758865164.a] [A126264, A126264.P6649181285063801082.a, A167541, A167541.P4716564935759560404.a]

end A051941

/-!
# A051942: a(n) = n*(n+1)/2 - 45.

The programs for A051942, the canonical program `A051942.P11124709069933566050` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A051942 has offset 9).

The definition of A051942 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+9)*(n+10)/2-45` (program `A051942.P10424792099910250988`, by `A051942.P10424792099910250988.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A051942.P9587323414164365345

`n*(n+19)/2`
-/

namespace A051942.P9587323414164365345
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n * (n + 19) : ℚ) / 2

end

end A051942.P9587323414164365345

namespace A051942

/-- `n*(n+19)/2` -/
def P9587323414164365345.Spec : Prop :=
  ∀ n, P9587323414164365345.a n = (A051942 (n + 9) : ℚ)

/-- Found by the tactic `induction_first_order`. -/
theorem P9587323414164365345.correct : P9587323414164365345.Spec := by
  intro n
  induction n with
  | zero => simp [A051942, A051942.P9587323414164365345.a, A051942.P11124709069933566050.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A051942, Nat.add_sub_cancel, A051942.P9587323414164365345.a, A051942.P11124709069933566050.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A051942

/-! ## A051942.P11124709069933566050

`n+9+a(n-1)` with `a(0)=0`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A051942

/-- `n+9+a(n-1)` -/
def P11124709069933566050.Spec : Prop :=
  ∀ n, (P11124709069933566050.a n : ℤ) = A051942 (n + 9)

theorem P11124709069933566050.correct : P11124709069933566050.Spec := by
  intro n
  simp only [A051942, Nat.add_sub_cancel]

end A051942

/-! ## A051942.P12159623249547728363

`ogf((10x-9x^2)/(1-3x+3x^2-x^3))`
-/

namespace A051942.P12159623249547728363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 10, -9] [1, -3, 3, -1] n

end

end A051942.P12159623249547728363

namespace A051942

/-- `ogf((10x-9x^2)/(1-3x+3x^2-x^3))` -/
def P12159623249547728363.Spec : Prop :=
  ∀ n, P12159623249547728363.a n = A051942 (n + 9)

/-- Found by the tactic `generating_function`. -/
theorem P12159623249547728363.correct : P12159623249547728363.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A051942, Nat.add_sub_cancel, A051942.P12159623249547728363.a, A051942.P11124709069933566050.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A051942

/-! ## A051942.P10424792099910250988

`(n+9)*(n+10)/2-45`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A051942.P10424792099910250988
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 9) * (n + 10) : ℚ) / 2 - 45

end

end A051942.P10424792099910250988

namespace A051942

/-- `(n+9)*(n+10)/2-45` -/
def P10424792099910250988.Spec : Prop :=
  ∀ n, P10424792099910250988.a n = (A051942 (n + 9) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P10424792099910250988.correct : P10424792099910250988.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A051942, Nat.add_sub_cancel, A051942.P10424792099910250988.a, A051942.P11124709069933566050.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A051942, Nat.add_sub_cancel, A051942.P10424792099910250988.a, A051942.P11124709069933566050.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A051942

/-! ## A051942.P13210592285789403283

`10*n+C(n, 2)`
-/

namespace A051942.P13210592285789403283
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10 * n + Nat.choose n 2

end

end A051942.P13210592285789403283

namespace A051942

/-- `10*n+C(n, 2)` -/
def P13210592285789403283.Spec : Prop :=
  ∀ n, (P13210592285789403283.a n : ℤ) = A051942 (n + 9)

/-- Found by the tactic `keepers_merged`. -/
theorem P13210592285789403283.correct : P13210592285789403283.Spec := by
  sequence_tactic Tactics.keepers_merged [A051942] [A051942.P13210592285789403283.a, A051942.P11124709069933566050.a] []

end A051942

/-! ## A051942.P6898591623712999887

`∑[dr(9*n)+n]`
-/

namespace A051942.P6898591623712999887
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (9 * n : ℤ) + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051942.P6898591623712999887

namespace A051942

/-- `∑[dr(9*n)+n]` -/
def P6898591623712999887.Spec : Prop :=
  ∀ n, (P6898591623712999887.a n : ℤ) = A051942 (n + 9)

end A051942

/-! ## A051942.P12629525426118789786

`record[(n-19)*n/2]`
-/

namespace A051942.P12629525426118789786
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 19 : ℚ) * ((n : ℚ) / 2)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A051942.P12629525426118789786

namespace A051942

/-- `record[(n-19)*n/2]` -/
def P12629525426118789786.Spec : Prop :=
  ∀ n, P12629525426118789786.a n = (A051942 (n + 9) : ℚ)

end A051942

/-! ## A051942.P119780788002938344

`a(n-1)+n+9` with `a(0)=0`
-/

namespace A051942.P119780788002938344
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + n + 9

end

end A051942.P119780788002938344

namespace A051942

/-- `a(n-1)+n+9` -/
def P119780788002938344.Spec : Prop :=
  ∀ n, (P119780788002938344.a n : ℤ) = A051942 (n + 9)

/-- Found by the tactic `keepers_merged`. -/
theorem P119780788002938344.correct : P119780788002938344.Spec := by
  sequence_tactic Tactics.keepers_merged [A051942] [A051942.P119780788002938344.a, A051942.P11124709069933566050.a] []

end A051942

/-! ## A051942.P2494888361946540122

`∑[ogf((10x-9x^2)/(1-2x+x^2))]`
-/

namespace A051942.P2494888361946540122
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 10, -9] [1, -2, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051942.P2494888361946540122

namespace A051942

/-- `∑[ogf((10x-9x^2)/(1-2x+x^2))]` -/
def P2494888361946540122.Spec : Prop :=
  ∀ n, P2494888361946540122.a n = A051942 (n + 9)

/-- Found by the tactic `keepers_merged`. -/
theorem P2494888361946540122.correct : P2494888361946540122.Spec := by
  sequence_tactic Tactics.keepers_merged [A051942] [A051942.P2494888361946540122.f1, A051942.P2494888361946540122.a, A051942.P11124709069933566050.a] []

end A051942

/-! ## A051942.P921992361988170948

`∑[A180599(n)+n]`
-/

namespace A051942.P921992361988170948
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180599 n + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051942.P921992361988170948

namespace A051942

/-- `∑[A180599(n)+n]` -/
def P921992361988170948.Spec : Prop :=
  ∀ n, P921992361988170948.a n = A051942 (n + 9)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P921992361988170948.correct : P921992361988170948.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A051942] [A051942.P921992361988170948.f1, A051942.P921992361988170948.a, A051942.P11124709069933566050.a] [A180599, A180599.P8413702254160869071.a]

end A051942

/-! ## A051942.P2496302425097371712

`A131878(n)%A342914(n)`
-/

namespace A051942.P2496302425097371712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A131878 n) (A342914 n)

end

end A051942.P2496302425097371712

namespace A051942

/-- `A131878(n)%A342914(n)` -/
def P2496302425097371712.Spec : Prop :=
  ∀ n, P2496302425097371712.a n = A051942 (n + 9)

end A051942

/-! ## A051942.P12118988326454916488

`A195314(n+1)%A093485(n)`
-/

namespace A051942.P12118988326454916488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A195314 (n + 1)) (A093485 n)

end

end A051942.P12118988326454916488

namespace A051942

/-- `A195314(n+1)%A093485(n)` -/
def P12118988326454916488.Spec : Prop :=
  ∀ n, P12118988326454916488.a n = A051942 (n + 9)

end A051942

/-! ## A051942.P468298542298024185

`A262221(n)%A244805(n+1)`
-/

namespace A051942.P468298542298024185
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A262221 n) (A244805 (n + 1))

end

end A051942.P468298542298024185

namespace A051942

/-- `A262221(n)%A244805(n+1)` -/
def P468298542298024185.Spec : Prop :=
  ∀ n, P468298542298024185.a n = A051942 (n + 9)

end A051942

/-! ## A051942.P14427646272362286802

`∑[A113923(n+1)²+n]`
-/

namespace A051942.P14427646272362286802
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113923 (n + 1) ^ 2 + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051942.P14427646272362286802

namespace A051942

/-- `∑[A113923(n+1)²+n]` -/
def P14427646272362286802.Spec : Prop :=
  ∀ n, P14427646272362286802.a n = A051942 (n + 9)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14427646272362286802.correct : P14427646272362286802.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A051942] [A051942.P14427646272362286802.f1, A051942.P14427646272362286802.a, A051942.P11124709069933566050.a] [A113923, A113923.P8288984377744183507.a]

end A051942

/-! ## A051942.P13856562577223220019

`Δ[Δ[A266396(n+1)]]`
-/

namespace A051942.P13856562577223220019
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266396 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A051942.P13856562577223220019

namespace A051942

/-- `Δ[Δ[A266396(n+1)]]` -/
def P13856562577223220019.Spec : Prop :=
  ∀ n, P13856562577223220019.a n = A051942 (n + 9)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13856562577223220019.correct : P13856562577223220019.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A051942] [A051942.P13856562577223220019.f2, A051942.P13856562577223220019.f1, A051942.P13856562577223220019.a, A051942.P11124709069933566050.a] [A266396, A266396.P3074959174381630389.a]

end A051942

/-! ## A051942.P8090614522936980308

`A023451(A056126(n+1))`
-/

namespace A051942.P8090614522936980308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023451 (A056126 (n + 1)).toNat

end

end A051942.P8090614522936980308

namespace A051942

/-- `A023451(A056126(n+1))` -/
def P8090614522936980308.Spec : Prop :=
  ∀ n, P8090614522936980308.a n = A051942 (n + 9)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8090614522936980308.correct : P8090614522936980308.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A051942] [A051942.P8090614522936980308.a, A051942.P11124709069933566050.a] [A023451, A023451.P10918551651332973129.a, A056126, A056126.P6783758923766370774.a]

end A051942

/-! ## A051942.P11981725017125600674

`A023457(A051940(n+9))`
-/

namespace A051942.P11981725017125600674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023457 (A051940 (n + 9)).toNat

end

end A051942.P11981725017125600674

namespace A051942

/-- `A023457(A051940(n+9))` -/
def P11981725017125600674.Spec : Prop :=
  ∀ n, P11981725017125600674.a n = A051942 (n + 9)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11981725017125600674.correct : P11981725017125600674.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A051942] [A051942.P11981725017125600674.a, A051942.P11124709069933566050.a] [A023457, A023457.P863186941795494776.a, A051940, A051940.P16647939982408799639.a]

end A051942

/-!
# A051943: Truncated triangular pyramid numbers: a(n) = Sum_{k=9..n} (k*(k+1)/2 - 45).

The programs for A051943, the canonical program `A051943.P5459633662569305489` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A051943 has offset 9).

The definition of A051943 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A051943.P14117785444434127853

`ogf((10x-9x^2)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A051943.P14117785444434127853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 10, -9] [1, -4, 6, -4, 1] n

end

end A051943.P14117785444434127853

namespace A051943

/-- `ogf((10x-9x^2)/(1-4x+6x^2-4x^3+x^4))` -/
def P14117785444434127853.Spec : Prop :=
  ∀ n, P14117785444434127853.a n = A051943 (n + 9)

/-- Found by the tactic `generating_function`. -/
theorem P14117785444434127853.correct : P14117785444434127853.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A051943, Nat.add_sub_cancel, A051943.P14117785444434127853.a, A051943.P5459633662569305489.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A051943

/-! ## A051943.P6438518118380510123

`(n+29)*(n+1)*n/6`
-/

namespace A051943.P6438518118380510123
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 29) * (n + 1) * n : ℚ) / 6

end

end A051943.P6438518118380510123

namespace A051943

/-- `(n+29)*(n+1)*n/6` -/
def P6438518118380510123.Spec : Prop :=
  ∀ n, P6438518118380510123.a n = (A051943 (n + 9) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P6438518118380510123.correct : P6438518118380510123.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A051943, Nat.add_sub_cancel, A051943.P6438518118380510123.a, A051943.P5459633662569305489.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A051943, Nat.add_sub_cancel, A051943.P6438518118380510123.a, A051943.P5459633662569305489.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A051943

/-! ## A051943.P5459633662569305489

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=0, a(1)=10, a(2)=31, a(3)=64`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A051943

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P5459633662569305489.Spec : Prop :=
  ∀ n, P5459633662569305489.a n = A051943 (n + 9)

theorem P5459633662569305489.correct : P5459633662569305489.Spec := by
  intro n
  simp only [A051943, Nat.add_sub_cancel]

end A051943

/-! ## A051943.P3669943256558851233

`∑[C(n, 2)+10*n]`
-/

namespace A051943.P3669943256558851233
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2 + 10 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051943.P3669943256558851233

namespace A051943

/-- `∑[C(n, 2)+10*n]` -/
def P3669943256558851233.Spec : Prop :=
  ∀ n, (P3669943256558851233.a n : ℤ) = A051943 (n + 9)

/-- Found by the tactic `keepers_merged`. -/
theorem P3669943256558851233.correct : P3669943256558851233.Spec := by
  sequence_tactic Tactics.keepers_merged [A051943] [A051943.P3669943256558851233.f1, A051943.P3669943256558851233.a, A051943.P5459633662569305489.a] []

end A051943

/-! ## A051943.P13596465495321780320

`∑[∑[dr(9*n)+n]]`
-/

namespace A051943.P13596465495321780320
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (9 * n : ℤ) + n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051943.P13596465495321780320

namespace A051943

/-- `∑[∑[dr(9*n)+n]]` -/
def P13596465495321780320.Spec : Prop :=
  ∀ n, (P13596465495321780320.a n : ℤ) = A051943 (n + 9)

end A051943

/-! ## A051943.P15669319001320826267

`∑[∑[9%(n+9)+n]]`
-/

namespace A051943.P15669319001320826267
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9 % (n + 9) + n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051943.P15669319001320826267

namespace A051943

/-- `∑[∑[9%(n+9)+n]]` -/
def P15669319001320826267.Spec : Prop :=
  ∀ n, (P15669319001320826267.a n : ℤ) = A051943 (n + 9)

end A051943

/-! ## A051943.P16376137830116811969

`∑[∑[1+a(n-1)]]` with `a(0)=0, a(1)=10`
-/

namespace A051943.P16376137830116811969
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 10] fun n f2 =>
  1 + f2 (n - 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051943.P16376137830116811969

namespace A051943

/-- `∑[∑[1+a(n-1)]]` -/
def P16376137830116811969.Spec : Prop :=
  ∀ n, (P16376137830116811969.a n : ℤ) = A051943 (n + 9)

/-- Found by the tactic `keepers_merged`. -/
theorem P16376137830116811969.correct : P16376137830116811969.Spec := by
  sequence_tactic Tactics.keepers_merged [A051943] [A051943.P16376137830116811969.f2, A051943.P16376137830116811969.f1, A051943.P16376137830116811969.a, A051943.P5459633662569305489.a] []

end A051943

/-! ## A051943.P410405233205620040

`C(n+1, 3)+10*C(n+1, 2)`
-/

namespace A051943.P410405233205620040
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 1) 3 + 10 * Nat.choose (n + 1) 2

end

end A051943.P410405233205620040

namespace A051943

/-- `C(n+1, 3)+10*C(n+1, 2)` -/
def P410405233205620040.Spec : Prop :=
  ∀ n, (P410405233205620040.a n : ℤ) = A051943 (n + 9)

/-- Found by the tactic `keepers_merged`. -/
theorem P410405233205620040.correct : P410405233205620040.Spec := by
  sequence_tactic Tactics.keepers_merged [A051943] [A051943.P410405233205620040.a, A051943.P5459633662569305489.a] []

end A051943

/-! ## A051943.P14395643110616697854

`lcm(2*n+1, 2*n)+∑[∑[n+1]]+n-1`
-/

namespace A051943.P14395643110616697854
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lcm (2 * n + 1) (2 * n) : ℤ) + (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + ((n : ℤ) - 1))

end

end A051943.P14395643110616697854

namespace A051943

/-- `lcm(2*n+1, 2*n)+∑[∑[n+1]]+n-1` -/
def P14395643110616697854.Spec : Prop :=
  ∀ n, P14395643110616697854.a n = A051943 (n + 9)

end A051943

/-! ## A051943.P10159424217964239882

`∑[A132762(n)/2]`
-/

namespace A051943.P10159424217964239882
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A132762 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051943.P10159424217964239882

namespace A051943

/-- `∑[A132762(n)/2]` -/
def P10159424217964239882.Spec : Prop :=
  ∀ n, P10159424217964239882.a n = (A051943 (n + 9) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10159424217964239882.correct : P10159424217964239882.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A051943] [A051943.P10159424217964239882.f1, A051943.P10159424217964239882.a, A051943.P5459633662569305489.a] [A132762, A132762.P13283584558511949576.a]

end A051943

/-! ## A051943.P18010345851221928965

`∑[A056126(n)+n]`
-/

namespace A051943.P18010345851221928965
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056126 n + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051943.P18010345851221928965

namespace A051943

/-- `∑[A056126(n)+n]` -/
def P18010345851221928965.Spec : Prop :=
  ∀ n, P18010345851221928965.a n = A051943 (n + 9)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18010345851221928965.correct : P18010345851221928965.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A051943] [A051943.P18010345851221928965.f1, A051943.P18010345851221928965.a, A051943.P5459633662569305489.a] [A056126, A056126.P6783758923766370774.a]

end A051943

/-! ## A051943.P6085562535595560894

`∑[A140675(n)-n²]`
-/

namespace A051943.P6085562535595560894
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140675 n - (n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051943.P6085562535595560894

namespace A051943

/-- `∑[A140675(n)-n²]` -/
def P6085562535595560894.Spec : Prop :=
  ∀ n, P6085562535595560894.a n = A051943 (n + 9)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6085562535595560894.correct : P6085562535595560894.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A051943] [A051943.P6085562535595560894.f1, A051943.P6085562535595560894.a, A051943.P5459633662569305489.a] [A140675, A140675.P7366285782023610294.a]

end A051943

/-! ## A051943.P7942050073357078553

`A027468(n)+∑[∑[n]]`
-/

namespace A051943.P7942050073357078553
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027468 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A051943.P7942050073357078553

namespace A051943

/-- `A027468(n)+∑[∑[n]]` -/
def P7942050073357078553.Spec : Prop :=
  ∀ n, P7942050073357078553.a n = A051943 (n + 9)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7942050073357078553.correct : P7942050073357078553.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A051943] [A051943.P7942050073357078553.f2, A051943.P7942050073357078553.f1, A051943.P7942050073357078553.a, A051943.P5459633662569305489.a] [A027468, A027468.P13680370174338496106.a]

end A051943

/-! ## A051943.P14207125783254492302

`(n+1)/3*A132757(n)`
-/

namespace A051943.P14207125783254492302
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / 3 * (A132757 n : ℚ)

end

end A051943.P14207125783254492302

namespace A051943

/-- `(n+1)/3*A132757(n)` -/
def P14207125783254492302.Spec : Prop :=
  ∀ n, P14207125783254492302.a n = (A051943 (n + 9) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14207125783254492302.correct : P14207125783254492302.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A051943] [A051943.P14207125783254492302.a, A051943.P5459633662569305489.a] [A132757, A132757.P7887233091327332285.a]

end A051943

/-! ## A051943.P13550736610781545936

`A024966(n)+A006503(n)`
-/

namespace A051943.P13550736610781545936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024966 n + A006503 n

end

end A051943.P13550736610781545936

namespace A051943

/-- `A024966(n)+A006503(n)` -/
def P13550736610781545936.Spec : Prop :=
  ∀ n, P13550736610781545936.a n = A051943 (n + 9)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13550736610781545936.correct : P13550736610781545936.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A051943] [A051943.P13550736610781545936.a, A051943.P5459633662569305489.a] [A006503, A006503.P12448017910382800998.a, A024966, A024966.P13655130601022367739.a]

end A051943

/-! ## A051943.P12762271646622242350

`A092286(n)+A022265(n)`
-/

namespace A051943.P12762271646622242350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092286 n + A022265 n

end

end A051943.P12762271646622242350

namespace A051943

/-- `A092286(n)+A022265(n)` -/
def P12762271646622242350.Spec : Prop :=
  ∀ n, P12762271646622242350.a n = A051943 (n + 9)

end A051943

/-! ## A051943.P16649641550714688612

`A135705(n)+A004006(n)`
-/

namespace A051943.P16649641550714688612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135705 n + A004006 n

end

end A051943.P16649641550714688612

namespace A051943

/-- `A135705(n)+A004006(n)` -/
def P16649641550714688612.Spec : Prop :=
  ∀ n, P16649641550714688612.a n = A051943 (n + 9)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16649641550714688612.correct : P16649641550714688612.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A051943] [A051943.P16649641550714688612.a, A051943.P5459633662569305489.a] [A004006, A004006.P3732720668660365450.a, A135705, A135705.P9136998948891428335.a]

end A051943

/-! ## A051943.P6896256575749761611

`A186029(n)+A005586(n)`
-/

namespace A051943.P6896256575749761611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186029 n + A005586 n

end

end A051943.P6896256575749761611

namespace A051943

/-- `A186029(n)+A005586(n)` -/
def P6896256575749761611.Spec : Prop :=
  ∀ n, P6896256575749761611.a n = A051943 (n + 9)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6896256575749761611.correct : P6896256575749761611.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A051943] [A051943.P6896256575749761611.a, A051943.P5459633662569305489.a] [A005586, A005586.P9208734561395852364.a, A186029, A186029.P5831791685190948445.a]

end A051943

/-! ## A051943.P15366430955283126968

`A195319(n)+A050407(n)`
-/

namespace A051943.P15366430955283126968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195319 n + A050407 n

end

end A051943.P15366430955283126968

namespace A051943

/-- `A195319(n)+A050407(n)` -/
def P15366430955283126968.Spec : Prop :=
  ∀ n, P15366430955283126968.a n = A051943 (n + 9)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15366430955283126968.correct : P15366430955283126968.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A051943] [A051943.P15366430955283126968.a, A051943.P5459633662569305489.a] [A050407, A050407.P1701616867197434212.a, A195319, A195319.P14159989131175070761.a]

end A051943

/-! ## A051943.P2102375378044194044

`A143058(n)+A142463(n)`
-/

namespace A051943.P2102375378044194044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143058 n + A142463 n

end

end A051943.P2102375378044194044

namespace A051943

/-- `A143058(n)+A142463(n)` -/
def P2102375378044194044.Spec : Prop :=
  ∀ n, P2102375378044194044.a n = A051943 (n + 9)

end A051943

/-!
# A051944: a(n) = C(n)*(4*n+1) where C(n) = Catalan numbers (A000108).

The programs for A051944, the canonical program `A051944.P8157116428899209073` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A051944 has offset 0).

The definition of A051944 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A051944.P10897061963584374364

`A000108(n)*(4*n+1)`
-/

namespace A051944.P10897061963584374364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000108 n * (4 * n + 1 : ℤ)

end

end A051944.P10897061963584374364

namespace A051944

/-- `A000108(n)*(4*n+1)` -/
def P10897061963584374364.Spec : Prop :=
  ∀ n, P10897061963584374364.a n = A051944 n

end A051944

/-! ## A051944.P8157116428899209073

`A000984(n)+3*A001791(n)`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A051944

/-- `A000984(n)+3*A001791(n)` -/
def P8157116428899209073.Spec : Prop :=
  ∀ n, P8157116428899209073.a n = A051944 n

theorem P8157116428899209073.correct : P8157116428899209073.Spec := by
  intro n
  simp only [A051944]

end A051944

/-! ## A051944.P4186213597295733649

`(4*n+1)*C(2*n, n)/(n+1)`
-/

namespace A051944.P4186213597295733649
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((4 * n + 1) * Nat.choose (2 * n) n : ℚ) / (n + 1 : ℚ)

end

end A051944.P4186213597295733649

namespace A051944

/-- `(4*n+1)*C(2*n, n)/(n+1)` -/
def P4186213597295733649.Spec : Prop :=
  ∀ n, P4186213597295733649.a n = (A051944 n : ℚ)

end A051944

/-! ## A051944.P773279788018171428

`A107232(2*n)`
-/

namespace A051944.P773279788018171428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107232 (2 * n)

end

end A051944.P773279788018171428

namespace A051944

/-- `A107232(2*n)` -/
def P773279788018171428.Spec : Prop :=
  ∀ n, P773279788018171428.a n = A051944 n

end A051944

/-! ## A051944.P16711293966921598305

`record[Δ[A089849(n+1)]]`
-/

namespace A051944.P16711293966921598305
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089849 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A051944.P16711293966921598305

namespace A051944

/-- `record[Δ[A089849(n+1)]]` -/
def P16711293966921598305.Spec : Prop :=
  ∀ n, P16711293966921598305.a n = A051944 n

end A051944

/-! ## A051944.P14316826500101587885

`record[Δ[n²]*A126120(n)]`
-/

namespace A051944.P14316826500101587885
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((f2 (n + 1) : ℤ) - (f2 n : ℤ)) * A126120 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A051944.P14316826500101587885

namespace A051944

/-- `record[Δ[n²]*A126120(n)]` -/
def P14316826500101587885.Spec : Prop :=
  ∀ n, P14316826500101587885.a n = A051944 n

end A051944

/-! ## A051944.P8907096149897472322

`(4*n+1)*abs(A168491(n))`
-/

namespace A051944.P8907096149897472322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 * n + 1 : ℤ) * |A168491 n|

end

end A051944.P8907096149897472322

namespace A051944

/-- `(4*n+1)*abs(A168491(n))` -/
def P8907096149897472322.Spec : Prop :=
  ∀ n, P8907096149897472322.a n = A051944 n

end A051944

/-! ## A051944.P12912747636557119568

`(4*n+1)*A120588(n+1)`
-/

namespace A051944.P12912747636557119568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 * n + 1 : ℤ) * A120588 (n + 1)

end

end A051944.P12912747636557119568

namespace A051944

/-- `(4*n+1)*A120588(n+1)` -/
def P12912747636557119568.Spec : Prop :=
  ∀ n, P12912747636557119568.a n = A051944 n

end A051944

/-! ## A051944.P16889294778294750118

`(4*n+1)*A028304(2*n)`
-/

namespace A051944.P16889294778294750118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 * n + 1 : ℤ) * A028304 (2 * n)

end

end A051944.P16889294778294750118

namespace A051944

/-- `(4*n+1)*A028304(2*n)` -/
def P16889294778294750118.Spec : Prop :=
  ∀ n, P16889294778294750118.a n = A051944 n

end A051944

/-! ## A051944.P5944441190908130390

`(4*n+1)*A028329(n)/(2*(n+1))`
-/

namespace A051944.P5944441190908130390
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 * n + 1 : ℚ) * ((A028329 n : ℚ) / (2 * (n + 1) : ℚ))

end

end A051944.P5944441190908130390

namespace A051944

/-- `(4*n+1)*A028329(n)/(2*(n+1))` -/
def P5944441190908130390.Spec : Prop :=
  ∀ n, P5944441190908130390.a n = (A051944 n : ℚ)

end A051944

/-! ## A051944.P3553365137028687816

`A062561(n)+A000984(n)`
-/

namespace A051944.P3553365137028687816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062561 n + A000984 n

end

end A051944.P3553365137028687816

namespace A051944

/-- `A062561(n)+A000984(n)` -/
def P3553365137028687816.Spec : Prop :=
  ∀ n, P3553365137028687816.a n = A051944 n

/-- Found by the tactic `unfold_references`. -/
theorem P3553365137028687816.correct : P3553365137028687816.Spec := by
  intro n
  simp only [A051944, Nat.add_sub_cancel, A051944.P3553365137028687816.a, A051944.P8157116428899209073.a, A000984, A000984.P7946844122574426130.a, A001791, A001791.P9713013280951293137.a, A062561, A062561.P8999694222887573335.a, A000108, A000108.P17551949696095299361.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A051944

/-! ## A051944.P16240679054091130004

`A162551(n)+A001700(n)`
-/

namespace A051944.P16240679054091130004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162551 n + A001700 n

end

end A051944.P16240679054091130004

namespace A051944

/-- `A162551(n)+A001700(n)` -/
def P16240679054091130004.Spec : Prop :=
  ∀ n, P16240679054091130004.a n = A051944 n

end A051944

/-! ## A051944.P10105746806869227323

`A276666(n)+A051960(n)`
-/

namespace A051944.P10105746806869227323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276666 n + A051960 n

end

end A051944.P10105746806869227323

namespace A051944

/-- `A276666(n)+A051960(n)` -/
def P10105746806869227323.Spec : Prop :=
  ∀ n, P10105746806869227323.a n = A051944 n

end A051944

/-! ## A051944.P9082326649009455481

`A038665(n)-A005807(n)`
-/

namespace A051944.P9082326649009455481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038665 n - A005807 n

end

end A051944.P9082326649009455481

namespace A051944

/-- `A038665(n)-A005807(n)` -/
def P9082326649009455481.Spec : Prop :=
  ∀ n, P9082326649009455481.a n = A051944 n

end A051944

/-! ## A051944.P17012197330781407318

`A051945(n)-A001791(n)`
-/

namespace A051944.P17012197330781407318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051945 n - A001791 n

end

end A051944.P17012197330781407318

namespace A051944

/-- `A051945(n)-A001791(n)` -/
def P17012197330781407318.Spec : Prop :=
  ∀ n, P17012197330781407318.a n = A051944 n

/-- Found by the tactic `unfold_references`. -/
theorem P17012197330781407318.correct : P17012197330781407318.Spec := by
  intro n
  simp only [A051944, Nat.add_sub_cancel, A051944.P17012197330781407318.a, A051944.P8157116428899209073.a, A000984, A000984.P7946844122574426130.a, A001791, A001791.P9713013280951293137.a, A051945, A051945.P12563148972350424108.a, A000108, A000108.P17551949696095299361.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A051944

/-! ## A051944.P2681322448883209608

`A053368(n)-A000984(n)`
-/

namespace A051944.P2681322448883209608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053368 n - A000984 n

end

end A051944.P2681322448883209608

namespace A051944

/-- `A053368(n)-A000984(n)` -/
def P2681322448883209608.Spec : Prop :=
  ∀ n, P2681322448883209608.a n = A051944 n

end A051944

/-! ## A051944.P5492828825081110697

`A050476(n)-A162551(n)`
-/

namespace A051944.P5492828825081110697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050476 n - A162551 n

end

end A051944.P5492828825081110697

namespace A051944

/-- `A050476(n)-A162551(n)` -/
def P5492828825081110697.Spec : Prop :=
  ∀ n, P5492828825081110697.a n = A051944 n

/-- Found by the tactic `unfold_references`. -/
theorem P5492828825081110697.correct : P5492828825081110697.Spec := by
  intro n
  simp only [A051944, Nat.add_sub_cancel, A051944.P5492828825081110697.a, A051944.P8157116428899209073.a, A000984, A000984.P7946844122574426130.a, A001791, A001791.P9713013280951293137.a, A050476, A050476.P4852240921440524385.a, A162551, A162551.P10524967716150044895.a, A000108, A000108.P17551949696095299361.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A051944

/-! ## A051944.P16617610522440684776

`A001791(n)+Δ[A000984(n)]`
-/

namespace A051944.P16617610522440684776
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000984 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001791 n + (f1 (n + 1) - f1 n)

end

end A051944.P16617610522440684776

namespace A051944

/-- `A001791(n)+Δ[A000984(n)]` -/
def P16617610522440684776.Spec : Prop :=
  ∀ n, P16617610522440684776.a n = A051944 n

end A051944

/-! ## A051944.P3077019229013294154

`A001791(n+1)+A000245(n)`
-/

namespace A051944.P3077019229013294154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001791 (n + 1) + A000245 n

end

end A051944.P3077019229013294154

namespace A051944

/-- `A001791(n+1)+A000245(n)` -/
def P3077019229013294154.Spec : Prop :=
  ∀ n, P3077019229013294154.a n = A051944 n

end A051944

/-! ## A051944.P320772171388620622

`A051924(n+1)+A001791(n)`
-/

namespace A051944.P320772171388620622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051924 (n + 1) + A001791 n

end

end A051944.P320772171388620622

namespace A051944

/-- `A051924(n+1)+A001791(n)` -/
def P320772171388620622.Spec : Prop :=
  ∀ n, P320772171388620622.a n = A051944 n

end A051944

/-!
# A051945: a(n) = C(n)*(5*n+1) where C(n) = Catalan numbers (A000108).

The programs for A051945, the canonical program `A051945.P12563148972350424108` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A051945 has offset 0).

The definition of A051945 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A051945.P10766303427781629845

`A000108(n)*(5*n+1)`
-/

namespace A051945.P10766303427781629845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000108 n * (5 * n + 1 : ℤ)

end

end A051945.P10766303427781629845

namespace A051945

/-- `A000108(n)*(5*n+1)` -/
def P10766303427781629845.Spec : Prop :=
  ∀ n, P10766303427781629845.a n = A051945 n

end A051945

/-! ## A051945.P12563148972350424108

`A000984(n)+4*A001791(n)`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A051945

/-- `A000984(n)+4*A001791(n)` -/
def P12563148972350424108.Spec : Prop :=
  ∀ n, P12563148972350424108.a n = A051945 n

theorem P12563148972350424108.correct : P12563148972350424108.Spec := by
  intro n
  simp only [A051945]

end A051945

/-! ## A051945.P4959475672369767527

`(5*n+1)*C(2*n, n)/(n+1)`
-/

namespace A051945.P4959475672369767527
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((5 * n + 1) * Nat.choose (2 * n) n : ℚ) / (n + 1 : ℚ)

end

end A051945.P4959475672369767527

namespace A051945

/-- `(5*n+1)*C(2*n, n)/(n+1)` -/
def P4959475672369767527.Spec : Prop :=
  ∀ n, P4959475672369767527.a n = (A051945 n : ℚ)

end A051945

/-! ## A051945.P8367816712123824002

`(5*n+1)*A120588(n+1)`
-/

namespace A051945.P8367816712123824002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (5 * n + 1 : ℤ) * A120588 (n + 1)

end

end A051945.P8367816712123824002

namespace A051945

/-- `(5*n+1)*A120588(n+1)` -/
def P8367816712123824002.Spec : Prop :=
  ∀ n, P8367816712123824002.a n = A051945 n

end A051945

/-! ## A051945.P13521172669947655831

`(5*n+1)*A208355(2*n)`
-/

namespace A051945.P13521172669947655831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (5 * n + 1 : ℤ) * A208355 (2 * n)

end

end A051945.P13521172669947655831

namespace A051945

/-- `(5*n+1)*A208355(2*n)` -/
def P13521172669947655831.Spec : Prop :=
  ∀ n, P13521172669947655831.a n = A051945 n

end A051945

/-! ## A051945.P11953598544358417169

`(5*n+1)*abs(A115140(n+1))`
-/

namespace A051945.P11953598544358417169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (5 * n + 1 : ℤ) * |A115140 (n + 1)|

end

end A051945.P11953598544358417169

namespace A051945

/-- `(5*n+1)*abs(A115140(n+1))` -/
def P11953598544358417169.Spec : Prop :=
  ∀ n, P11953598544358417169.a n = A051945 n

end A051945

/-! ## A051945.P14807829553657282603

`(4*n+1+n)*A028304(2*n)`
-/

namespace A051945.P14807829553657282603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 * n + 1 + n : ℤ) * A028304 (2 * n)

end

end A051945.P14807829553657282603

namespace A051945

/-- `(4*n+1+n)*A028304(2*n)` -/
def P14807829553657282603.Spec : Prop :=
  ∀ n, P14807829553657282603.a n = A051945 n

end A051945

/-! ## A051945.P17331961623171081410

`(5*n+1)*abs(A105523(2*n+1))`
-/

namespace A051945.P17331961623171081410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (5 * n + 1 : ℤ) * |A105523 (2 * n + 1)|

end

end A051945.P17331961623171081410

namespace A051945

/-- `(5*n+1)*abs(A105523(2*n+1))` -/
def P17331961623171081410.Spec : Prop :=
  ∀ n, P17331961623171081410.a n = A051945 n

end A051945

/-! ## A051945.P18253720007538577960

`(6*n+1-n)*A097331(2*n+1)`
-/

namespace A051945.P18253720007538577960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((6 * n + 1 : ℤ) - (n : ℤ)) * A097331 (2 * n + 1)

end

end A051945.P18253720007538577960

namespace A051945

/-- `(6*n+1-n)*A097331(2*n+1)` -/
def P18253720007538577960.Spec : Prop :=
  ∀ n, P18253720007538577960.a n = A051945 n

end A051945

/-! ## A051945.P6584720358867470955

`A051944(n)+A001791(n)`
-/

namespace A051945.P6584720358867470955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051944 n + A001791 n

end

end A051945.P6584720358867470955

namespace A051945

/-- `A051944(n)+A001791(n)` -/
def P6584720358867470955.Spec : Prop :=
  ∀ n, P6584720358867470955.a n = A051945 n

/-- Found by the tactic `unfold_references`. -/
theorem P6584720358867470955.correct : P6584720358867470955.Spec := by
  intro n
  simp only [A051945, Nat.add_sub_cancel, A051945.P6584720358867470955.a, A051945.P12563148972350424108.a, A000984, A000984.P7946844122574426130.a, A001791, A001791.P9713013280951293137.a, A051944, A051944.P8157116428899209073.a, A000108, A000108.P17551949696095299361.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A051945

/-! ## A051945.P5936678914833076097

`A062561(n)+A001700(n)`
-/

namespace A051945.P5936678914833076097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062561 n + A001700 n

end

end A051945.P5936678914833076097

namespace A051945

/-- `A062561(n)+A001700(n)` -/
def P5936678914833076097.Spec : Prop :=
  ∀ n, P5936678914833076097.a n = A051945 n

end A051945

/-! ## A051945.P9883335613990676603

`A050476(n)-A001791(n)`
-/

namespace A051945.P9883335613990676603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050476 n - A001791 n

end

end A051945.P9883335613990676603

namespace A051945

/-- `A050476(n)-A001791(n)` -/
def P9883335613990676603.Spec : Prop :=
  ∀ n, P9883335613990676603.a n = A051945 n

/-- Found by the tactic `unfold_references`. -/
theorem P9883335613990676603.correct : P9883335613990676603.Spec := by
  intro n
  simp only [A051945, Nat.add_sub_cancel, A051945.P9883335613990676603.a, A051945.P12563148972350424108.a, A000984, A000984.P7946844122574426130.a, A001791, A001791.P9713013280951293137.a, A050476, A050476.P4852240921440524385.a, A000108, A000108.P17551949696095299361.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A051945

/-! ## A051945.P15318545269224431643

`A053368(n)-A000108(n)`
-/

namespace A051945.P15318545269224431643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053368 n - A000108 n

end

end A051945.P15318545269224431643

namespace A051945

/-- `A053368(n)-A000108(n)` -/
def P15318545269224431643.Spec : Prop :=
  ∀ n, P15318545269224431643.a n = A051945 n

end A051945

/-! ## A051945.P11552740650804880109

`A088218(n+1)+A062561(n)`
-/

namespace A051945.P11552740650804880109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088218 (n + 1) + A062561 n

end

end A051945.P11552740650804880109

namespace A051945

/-- `A088218(n+1)+A062561(n)` -/
def P11552740650804880109.Spec : Prop :=
  ∀ n, P11552740650804880109.a n = A051945 n

end A051945

/-! ## A051945.P888158882638904897

`A162551(n)+A051924(n+1)`
-/

namespace A051945.P888158882638904897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162551 n + A051924 (n + 1)

end

end A051945.P888158882638904897

namespace A051945

/-- `A162551(n)+A051924(n+1)` -/
def P888158882638904897.Spec : Prop :=
  ∀ n, P888158882638904897.a n = A051945 n

end A051945

/-! ## A051945.P11285725735275844508

`A276666(n)+A000984(n+1)`
-/

namespace A051945.P11285725735275844508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276666 n + A000984 (n + 1)

end

end A051945.P11285725735275844508

namespace A051945

/-- `A276666(n)+A000984(n+1)` -/
def P11285725735275844508.Spec : Prop :=
  ∀ n, P11285725735275844508.a n = A051945 n

end A051945

/-! ## A051945.P13754541206283250018

`A128650(n+2)+A000984(n)`
-/

namespace A051945.P13754541206283250018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128650 (n + 2) + A000984 n

end

end A051945.P13754541206283250018

namespace A051945

/-- `A128650(n+2)+A000984(n)` -/
def P13754541206283250018.Spec : Prop :=
  ∀ n, P13754541206283250018.a n = A051945 n

/-- Found by the tactic `unfold_references`. -/
theorem P13754541206283250018.correct : P13754541206283250018.Spec := by
  intro n
  simp only [A051945, Nat.add_sub_cancel, A051945.P13754541206283250018.a, A051945.P12563148972350424108.a, A000984, A000984.P7946844122574426130.a, A001791, A001791.P9713013280951293137.a, A128650, A128650.P16731929856799845103.a, A000108, A000108.P17551949696095299361.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A051945

/-! ## A051945.P11200526393172832785

`A024482(n+2)-A344191(n)`
-/

namespace A051945.P11200526393172832785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024482 (n + 2) - A344191 n

end

end A051945.P11200526393172832785

namespace A051945

/-- `A024482(n+2)-A344191(n)` -/
def P11200526393172832785.Spec : Prop :=
  ∀ n, P11200526393172832785.a n = A051945 n

end A051945

/-! ## A051945.P9558483163702200129

`A000984(n)+2*A162551(n)`
-/

namespace A051945.P9558483163702200129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000984 n + 2 * A162551 n

end

end A051945.P9558483163702200129

namespace A051945

/-- `A000984(n)+2*A162551(n)` -/
def P9558483163702200129.Spec : Prop :=
  ∀ n, P9558483163702200129.a n = A051945 n

/-- Found by the tactic `unfold_references`. -/
theorem P9558483163702200129.correct : P9558483163702200129.Spec := by
  intro n
  simp only [A051945, Nat.add_sub_cancel, A051945.P9558483163702200129.a, A051945.P12563148972350424108.a, A000984, A000984.P7946844122574426130.a, A001791, A001791.P9713013280951293137.a, A162551, A162551.P10524967716150044895.a, A000108, A000108.P17551949696095299361.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A051945

/-! ## A051945.P1461962701947072362

`A337499(2*n)+A162551(n)`
-/

namespace A051945.P1461962701947072362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337499 (2 * n) + A162551 n

end

end A051945.P1461962701947072362

namespace A051945

/-- `A337499(2*n)+A162551(n)` -/
def P1461962701947072362.Spec : Prop :=
  ∀ n, P1461962701947072362.a n = A051945 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1461962701947072362.correct : P1461962701947072362.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A051945] [A051945.P1461962701947072362.a, A051945.P12563148972350424108.a] [A000984, A000984.P7946844122574426130.a, A001791, A001791.P9713013280951293137.a, A162551, A162551.P10524967716150044895.a, A337499, A337499.P6194766648493342182.a, A000108, A000108.P17551949696095299361.a, A128014, A128014.P14973855882904292349.a]

end A051945

/-!
# A051946: Expansion of g.f.: (1+4*x)/(1-x)^7.

The programs for A051946, the canonical program `A051946.P8481104646593850759` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A051946 has offset 0).

The definition of A051946 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+4x)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` (program `A051946.P8481104646593850759`, by `A051946.P8481104646593850759.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A051946.P8481104646593850759

`ogf((1+4x)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A051946

/-- `ogf((1+4x)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P8481104646593850759.Spec : Prop :=
  ∀ n, P8481104646593850759.a n = A051946 n

theorem P8481104646593850759.correct : P8481104646593850759.Spec := by
  intro n
  simp only [A051946]

end A051946

/-! ## A051946.P12684602715062323112

`(5*n+6)*C(n+5, 5)/6`
-/

namespace A051946.P12684602715062323112
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((5 * n + 6) * Nat.choose (n + 5) 5 : ℚ) / 6

end

end A051946.P12684602715062323112

namespace A051946

/-- `(5*n+6)*C(n+5, 5)/6` -/
def P12684602715062323112.Spec : Prop :=
  ∀ n, P12684602715062323112.a n = (A051946 n : ℚ)

end A051946

/-! ## A051946.P9609286804084674105

`(n+1)*(n+2)*(n+3)*(n+4)*(n+5)*(5*n+6)/720`
-/

namespace A051946.P9609286804084674105
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (5 * n + 6) : ℚ) / 720

end

end A051946.P9609286804084674105

namespace A051946

/-- `(n+1)*(n+2)*(n+3)*(n+4)*(n+5)*(5*n+6)/720` -/
def P9609286804084674105.Spec : Prop :=
  ∀ n, P9609286804084674105.a n = (A051946 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P9609286804084674105.correct : P9609286804084674105.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A051946, Nat.add_sub_cancel, A051946.P9609286804084674105.a, A051946.P8481104646593850759.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A051946

/-! ## A051946.P10454498577460226572

`A034264(n+1)`
-/

namespace A051946.P10454498577460226572
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034264 (n + 1)

end

end A051946.P10454498577460226572

namespace A051946

/-- `A034264(n+1)` -/
def P10454498577460226572.Spec : Prop :=
  ∀ n, P10454498577460226572.a n = A051946 n

/-- Found by the tactic `common_recurrence`. -/
theorem P10454498577460226572.correct : P10454498577460226572.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A051946, Nat.add_sub_cancel, A051946.P10454498577460226572.a, A051946.P8481104646593850759.a, A034264, A034264.P5341029829474210347.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, 4] [1, -7, 21, -35, 35, -21, 7, -1] [1] [1, -7, 21, -35, 35, -21, 7, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [0, 1, 4] [1, -7, 21, -35, 35, -21, 7, -1] [1] [1, -7, 21, -35, 35, -21, 7, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A051946

/-! ## A051946.P3659528100071898280

`∑[(1+n)*C(n+4, 4)]`
-/

namespace A051946.P3659528100071898280
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (1 + n) * Nat.choose (n + 4) 4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051946.P3659528100071898280

namespace A051946

/-- `∑[(1+n)*C(n+4, 4)]` -/
def P3659528100071898280.Spec : Prop :=
  ∀ n, (P3659528100071898280.a n : ℤ) = A051946 n

end A051946

/-! ## A051946.P14730592239114045065

`∑[∑[∑[∑[∑[a(n-1)+5]]]]]` with `a(0)=1`
-/

namespace A051946.P14730592239114045065
noncomputable section

def f5 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f5 =>
  f5 (n - 1) + 5

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f5 j

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051946.P14730592239114045065

namespace A051946

/-- `∑[∑[∑[∑[∑[a(n-1)+5]]]]]` -/
def P14730592239114045065.Spec : Prop :=
  ∀ n, (P14730592239114045065.a n : ℤ) = A051946 n

end A051946

/-! ## A051946.P13360065719175459930

`∑[A027800(n)]`
-/

namespace A051946.P13360065719175459930
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027800 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051946.P13360065719175459930

namespace A051946

/-- `∑[A027800(n)]` -/
def P13360065719175459930.Spec : Prop :=
  ∀ n, P13360065719175459930.a n = A051946 n

end A051946

/-! ## A051946.P10997065332884097175

`A027765(n+4)-A095669(n)`
-/

namespace A051946.P10997065332884097175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027765 (n + 4) - A095669 n

end

end A051946.P10997065332884097175

namespace A051946

/-- `A027765(n+4)-A095669(n)` -/
def P10997065332884097175.Spec : Prop :=
  ∀ n, P10997065332884097175.a n = A051946 n

end A051946

/-! ## A051946.P16304484681510874631

`A253946(n+5)-A096944(n)`
-/

namespace A051946.P16304484681510874631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253946 (n + 5) - A096944 n

end

end A051946.P16304484681510874631

namespace A051946

/-- `A253946(n+5)-A096944(n)` -/
def P16304484681510874631.Spec : Prop :=
  ∀ n, P16304484681510874631.a n = A051946 n

end A051946

/-! ## A051946.P10558348210444405866

`2*A253943(n+5)-A096944(n)`
-/

namespace A051946.P10558348210444405866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A253943 (n + 5) - A096944 n

end

end A051946.P10558348210444405866

namespace A051946

/-- `2*A253943(n+5)-A096944(n)` -/
def P10558348210444405866.Spec : Prop :=
  ∀ n, P10558348210444405866.a n = A051946 n

end A051946

/-! ## A051946.P6791069608968855830

`A027790(n+2)%A112459(n+3)`
-/

namespace A051946.P6791069608968855830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A027790 (n + 2)) (A112459 (n + 3))

end

end A051946.P6791069608968855830

namespace A051946

/-- `A027790(n+2)%A112459(n+3)` -/
def P6791069608968855830.Spec : Prop :=
  ∀ n, P6791069608968855830.a n = A051946 n

end A051946

/-! ## A051946.P16668243959076098080

`A006542(n+4)+∑[∑[A000292(n)]]`
-/

namespace A051946.P16668243959076098080
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000292 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006542 (n + 4) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051946.P16668243959076098080

namespace A051946

/-- `A006542(n+4)+∑[∑[A000292(n)]]` -/
def P16668243959076098080.Spec : Prop :=
  ∀ n, P16668243959076098080.a n = A051946 n

end A051946

/-! ## A051946.P2959948546999641741

`A006542(n+4)+A271567(n)-A056118(n)`
-/

namespace A051946.P2959948546999641741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006542 (n + 4) + (A271567 n - A056118 n)

end

end A051946.P2959948546999641741

namespace A051946

/-- `A006542(n+4)+A271567(n)-A056118(n)` -/
def P2959948546999641741.Spec : Prop :=
  ∀ n, P2959948546999641741.a n = A051946 n

end A051946

/-! ## A051946.P2112330717108894771

`record[A034264(abs(1-n))]`
-/

namespace A051946.P2112330717108894771
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034264 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A051946.P2112330717108894771

namespace A051946

/-- `record[A034264(abs(1-n))]` -/
def P2112330717108894771.Spec : Prop :=
  ∀ n, P2112330717108894771.a n = A051946 n

end A051946

/-! ## A051946.P14192790754772719467

`∑[∑[A002418(n+1)]]`
-/

namespace A051946.P14192790754772719467
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002418 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051946.P14192790754772719467

namespace A051946

/-- `∑[∑[A002418(n+1)]]` -/
def P14192790754772719467.Spec : Prop :=
  ∀ n, P14192790754772719467.a n = A051946 n

end A051946

/-! ## A051946.P16922396832025527632

`∑[A085284(n+1)/(n+1)]`
-/

namespace A051946.P16922396832025527632
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A085284 (n + 1) : ℚ) / (n + 1 : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051946.P16922396832025527632

namespace A051946

/-- `∑[A085284(n+1)/(n+1)]` -/
def P16922396832025527632.Spec : Prop :=
  ∀ n, P16922396832025527632.a n = (A051946 n : ℚ)

end A051946

/-! ## A051946.P3186856781093548779

`A256860(n+2)-A257200(n+2)`
-/

namespace A051946.P3186856781093548779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256860 (n + 2) - A257200 (n + 2)

end

end A051946.P3186856781093548779

namespace A051946

/-- `A256860(n+2)-A257200(n+2)` -/
def P3186856781093548779.Spec : Prop :=
  ∀ n, P3186856781093548779.a n = A051946 n

end A051946

/-! ## A051946.P11505261911013496111

`A006542(n+5)-A034263(n+1)`
-/

namespace A051946.P11505261911013496111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006542 (n + 5) - A034263 (n + 1)

end

end A051946.P11505261911013496111

namespace A051946

/-- `A006542(n+5)-A034263(n+1)` -/
def P11505261911013496111.Spec : Prop :=
  ∀ n, P11505261911013496111.a n = A051946 n

end A051946

/-! ## A051946.P17277337337151070304

`A050484(n+1)-(A050484(n)+A027800(n+1))`
-/

namespace A051946.P17277337337151070304
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050484 (n + 1) - (A050484 n + A027800 (n + 1))

end

end A051946.P17277337337151070304

namespace A051946

/-- `A050484(n+1)-(A050484(n)+A027800(n+1))` -/
def P17277337337151070304.Spec : Prop :=
  ∀ n, P17277337337151070304.a n = A051946 n

end A051946

/-! ## A051946.P17976071453574182224

`∑[∑[A287143(2*n+1)]]`
-/

namespace A051946.P17976071453574182224
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287143 (2 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051946.P17976071453574182224

namespace A051946

/-- `∑[∑[A287143(2*n+1)]]` -/
def P17976071453574182224.Spec : Prop :=
  ∀ n, P17976071453574182224.a n = A051946 n

end A051946

/-!
# A051947: Partial sums of A034263.

The programs for A051947, the canonical program `A051947.P3958790085836637434` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A051947 has offset 0).

The definition of A051947 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A051947.P3535290584130142844

`ogf((1+3x)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`
-/

namespace A051947.P3535290584130142844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3] [1, -7, 21, -35, 35, -21, 7, -1] n

end

end A051947.P3535290584130142844

namespace A051947

/-- `ogf((1+3x)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P3535290584130142844.Spec : Prop :=
  ∀ n, P3535290584130142844.a n = A051947 n

/-- Found by the tactic `generating_function`. -/
theorem P3535290584130142844.correct : P3535290584130142844.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A051947, Nat.add_sub_cancel, A051947.P3535290584130142844.a, A051947.P3958790085836637434.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A051947

/-! ## A051947.P3155700380476815874

`C(n+5, 5)*(2*n+3)/3`
-/

namespace A051947.P3155700380476815874
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (n + 5) 5 * (2 * n + 3) : ℚ) / 3

end

end A051947.P3155700380476815874

namespace A051947

/-- `C(n+5, 5)*(2*n+3)/3` -/
def P3155700380476815874.Spec : Prop :=
  ∀ n, P3155700380476815874.a n = (A051947 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P3155700380476815874.correct : P3155700380476815874.Spec := by
  intro n
  simp only [A051947, Nat.add_sub_cancel, A051947.P3155700380476815874.a, A051947.P3958790085836637434.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A051947

/-! ## A051947.P16339056611166132582

`∑[∑[∑[∑[∑[4*n+1]]]]]`
-/

namespace A051947.P16339056611166132582
noncomputable section

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n + 1

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f5 j

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051947.P16339056611166132582

namespace A051947

/-- `∑[∑[∑[∑[∑[4*n+1]]]]]` -/
def P16339056611166132582.Spec : Prop :=
  ∀ n, (P16339056611166132582.a n : ℤ) = A051947 n

end A051947

/-! ## A051947.P5855079818780534660

`∑[∑[∑[∑[∑[a(n-1)+4]]]]]` with `a(0)=1`
-/

namespace A051947.P5855079818780534660
noncomputable section

def f5 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f5 =>
  f5 (n - 1) + 4

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f5 j

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051947.P5855079818780534660

namespace A051947

/-- `∑[∑[∑[∑[∑[a(n-1)+4]]]]]` -/
def P5855079818780534660.Spec : Prop :=
  ∀ n, (P5855079818780534660.a n : ℤ) = A051947 n

end A051947

/-! ## A051947.P6240233402218786384

`(2*n+3)/3*C(n+5, 5)`
-/

namespace A051947.P6240233402218786384
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * n + 3 : ℚ) / 3 * (Nat.choose (n + 5) 5 : ℚ)

end

end A051947.P6240233402218786384

namespace A051947

/-- `(2*n+3)/3*C(n+5, 5)` -/
def P6240233402218786384.Spec : Prop :=
  ∀ n, P6240233402218786384.a n = (A051947 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P6240233402218786384.correct : P6240233402218786384.Spec := by
  intro n
  simp only [A051947, Nat.add_sub_cancel, A051947.P6240233402218786384.a, A051947.P3958790085836637434.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A051947

/-! ## A051947.P3958790085836637434

`3*C(n+5, 6)+C(n+6, 6)`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A051947

/-- `3*C(n+5, 6)+C(n+6, 6)` -/
def P3958790085836637434.Spec : Prop :=
  ∀ n, (P3958790085836637434.a n : ℤ) = A051947 n

theorem P3958790085836637434.correct : P3958790085836637434.Spec := by
  intro n
  simp only [A051947]

end A051947

/-! ## A051947.P17754423191511081560

`2/(n+2)*A108681(n)`
-/

namespace A051947.P17754423191511081560
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 / (n + 2 : ℚ) * (A108681 n : ℚ)

end

end A051947.P17754423191511081560

namespace A051947

/-- `2/(n+2)*A108681(n)` -/
def P17754423191511081560.Spec : Prop :=
  ∀ n, P17754423191511081560.a n = (A051947 n : ℚ)

end A051947

/-! ## A051947.P12614719908494610897

`∑[A002417(n+1)]+a(n-1)` with `a(0)=1`
-/

namespace A051947.P12614719908494610897
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002417 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + a (n - 1)

end

end A051947.P12614719908494610897

namespace A051947

/-- `∑[A002417(n+1)]+a(n-1)` -/
def P12614719908494610897.Spec : Prop :=
  ∀ n, P12614719908494610897.a n = A051947 n

end A051947

/-! ## A051947.P5982688287915944699

`A259181(n)+A006414(n)`
-/

namespace A051947.P5982688287915944699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259181 n + A006414 n

end

end A051947.P5982688287915944699

namespace A051947

/-- `A259181(n)+A006414(n)` -/
def P5982688287915944699.Spec : Prop :=
  ∀ n, P5982688287915944699.a n = A051947 n

end A051947

/-! ## A051947.P4659829028493932226

`2*A114243(n)-A108683(n)`
-/

namespace A051947.P4659829028493932226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A114243 n - A108683 n

end

end A051947.P4659829028493932226

namespace A051947

/-- `2*A114243(n)-A108683(n)` -/
def P4659829028493932226.Spec : Prop :=
  ∀ n, P4659829028493932226.a n = A051947 n

end A051947

/-! ## A051947.P7969897933811741127

`A112459(n+3)-A005584(n+1)`
-/

namespace A051947.P7969897933811741127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112459 (n + 3) - A005584 (n + 1)

end

end A051947.P7969897933811741127

namespace A051947

/-- `A112459(n+3)-A005584(n+1)` -/
def P7969897933811741127.Spec : Prop :=
  ∀ n, P7969897933811741127.a n = A051947 n

end A051947

/-! ## A051947.P11778310702212550180

`A027765(n+4)-2*A005584(n+1)`
-/

namespace A051947.P11778310702212550180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027765 (n + 4) - 2 * A005584 (n + 1)

end

end A051947.P11778310702212550180

namespace A051947

/-- `A027765(n+4)-2*A005584(n+1)` -/
def P11778310702212550180.Spec : Prop :=
  ∀ n, P11778310702212550180.a n = A051947 n

end A051947

/-! ## A051947.P16692067535053610611

`2*A006542(n+4)-A213563(n+1)`
-/

namespace A051947.P16692067535053610611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A006542 (n + 4) - A213563 (n + 1)

end

end A051947.P16692067535053610611

namespace A051947

/-- `2*A006542(n+4)-A213563(n+1)` -/
def P16692067535053610611.Spec : Prop :=
  ∀ n, P16692067535053610611.a n = A051947 n

end A051947

/-! ## A051947.P8705473359173221107

`2*A112459(n+3)-A027765(n+4)`
-/

namespace A051947.P8705473359173221107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A112459 (n + 3) - A027765 (n + 4)

end

end A051947.P8705473359173221107

namespace A051947

/-- `2*A112459(n+3)-A027765(n+4)` -/
def P8705473359173221107.Spec : Prop :=
  ∀ n, P8705473359173221107.a n = A051947 n

end A051947

/-! ## A051947.P16758001006340461265

`A005716(n+4)+A096945(n)-∑[A096945(n)]`
-/

namespace A051947.P16758001006340461265
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096945 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005716 (n + 4) + (A096945 n - ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A051947.P16758001006340461265

namespace A051947

/-- `A005716(n+4)+A096945(n)-∑[A096945(n)]` -/
def P16758001006340461265.Spec : Prop :=
  ∀ n, P16758001006340461265.a n = A051947 n

end A051947

/-! ## A051947.P15907721226602817130

`A050483(n+1)-(A050483(n)+A034263(n+1))`
-/

namespace A051947.P15907721226602817130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050483 (n + 1) - (A050483 n + A034263 (n + 1))

end

end A051947.P15907721226602817130

namespace A051947

/-- `A050483(n+1)-(A050483(n)+A034263(n+1))` -/
def P15907721226602817130.Spec : Prop :=
  ∀ n, P15907721226602817130.a n = A051947 n

/-- Found by the tactic `unfold_references`. -/
theorem P15907721226602817130.correct : P15907721226602817130.Spec := by
  intro n
  simp only [A051947, Nat.add_sub_cancel, A051947.P15907721226602817130.a, A051947.P3958790085836637434.a, A034263, A034263.P5868129197671622568.a, A050483, A050483.P16899767076085891471.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A051947

/-! ## A051947.P9589315299286794638

`A005585(n+1)+A101094(n+1)-A040977(n)`
-/

namespace A051947.P9589315299286794638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005585 (n + 1) + (A101094 (n + 1) - A040977 n)

end

end A051947.P9589315299286794638

namespace A051947

/-- `A005585(n+1)+A101094(n+1)-A040977(n)` -/
def P9589315299286794638.Spec : Prop :=
  ∀ n, P9589315299286794638.a n = A051947 n

end A051947

/-! ## A051947.P15459549676582581516

`A299336(2*n)`
-/

namespace A051947.P15459549676582581516
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299336 (2 * n)

end

end A051947.P15459549676582581516

namespace A051947

/-- `A299336(2*n)` -/
def P15459549676582581516.Spec : Prop :=
  ∀ n, P15459549676582581516.a n = A051947 n

end A051947

/-! ## A051947.P2019690124174647159

`A082680(A167614(n+1))`
-/

namespace A051947.P2019690124174647159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082680 (A167614 (n + 1)).toNat

end

end A051947.P2019690124174647159

namespace A051947

/-- `A082680(A167614(n+1))` -/
def P2019690124174647159.Spec : Prop :=
  ∀ n, P2019690124174647159.a n = A051947 n

end A051947

/-!
# A051948: Numbers k such that k*sigma(k) == 2 (mod phi(k)).

The programs for A051948, the canonical program `A051948.P1768711857070250922` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A051948 has offset 1).

The definition of A051948 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1232 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A051948.P13216360351985705421

`eq[A042961(A072480(n)), A097325(n)]`
-/

namespace A051948.P13216360351985705421
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042961 (A072480 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097325 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A051948.P13216360351985705421

namespace A051948

/-- `eq[A042961(A072480(n)), A097325(n)]` -/
def P13216360351985705421.Spec : Prop :=
  ∀ n, (P13216360351985705421.a n : ℤ) = A051948 (n + 1)

end A051948

/-! ## A051948.P7972684134729975945

`eq[A105700(n), A337908(A008706(n))]`
-/

namespace A051948.P7972684134729975945
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105700 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337908 (A008706 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A051948.P7972684134729975945

namespace A051948

/-- `eq[A105700(n), A337908(A008706(n))]` -/
def P7972684134729975945.Spec : Prop :=
  ∀ n, (P7972684134729975945.a n : ℤ) = A051948 (n + 1)

end A051948

/-! ## A051948.P9117942020194664680

`eq[A258854(A142150(n)), A292438(n)]`
-/

namespace A051948.P9117942020194664680
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258854 (A142150 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292438 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A051948.P9117942020194664680

namespace A051948

/-- `eq[A258854(A142150(n)), A292438(n)]` -/
def P9117942020194664680.Spec : Prop :=
  ∀ n, (P9117942020194664680.a n : ℤ) = A051948 (n + 1)

end A051948

/-! ## A051948.P1768711857070250922

`eq[A011373(A020639(n+1)), A175126(n)]`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A051948

/-- `eq[A011373(A020639(n+1)), A175126(n)]` -/
def P1768711857070250922.Spec : Prop :=
  ∀ n, (P1768711857070250922.a n : ℤ) = A051948 (n + 1)

theorem P1768711857070250922.correct : P1768711857070250922.Spec := by
  intro n
  simp only [A051948, Nat.add_sub_cancel]

end A051948

/-! ## A051948.P2183136294727132091

`eq[A106244(A003415(n)), A175126(n)]`
-/

namespace A051948.P2183136294727132091
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106244 (A003415 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175126 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A051948.P2183136294727132091

namespace A051948

/-- `eq[A106244(A003415(n)), A175126(n)]` -/
def P2183136294727132091.Spec : Prop :=
  ∀ n, (P2183136294727132091.a n : ℤ) = A051948 (n + 1)

end A051948

/-! ## A051948.P2773475901259162743

`eq[A093391(A003415(n)), A292438(n)]`
-/

namespace A051948.P2773475901259162743
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093391 (A003415 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292438 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A051948.P2773475901259162743

namespace A051948

/-- `eq[A093391(A003415(n)), A292438(n)]` -/
def P2773475901259162743.Spec : Prop :=
  ∀ n, (P2773475901259162743.a n : ℤ) = A051948 (n + 1)

end A051948

/-! ## A051948.P17412586556228905506

`eq[A002265(A003415(n))², A325142(n)]`
-/

namespace A051948.P17412586556228905506
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 (A003415 n).toNat ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325142 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A051948.P17412586556228905506

namespace A051948

/-- `eq[A002265(A003415(n))², A325142(n)]` -/
def P17412586556228905506.Spec : Prop :=
  ∀ n, (P17412586556228905506.a n : ℤ) = A051948 (n + 1)

end A051948

/-! ## A051948.P18017320292071824987

`∪[A064690(n+1), A137922(n+1)]`
-/

namespace A051948.P18017320292071824987
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064690 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137922 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A051948.P18017320292071824987

namespace A051948

/-- `∪[A064690(n+1), A137922(n+1)]` -/
def P18017320292071824987.Spec : Prop :=
  ∀ n, (P18017320292071824987.a n : ℤ) = A051948 (n + 1)

end A051948

/-! ## A051948.P905539907526240598

`∪[A078419(n+1), A137922(n+1)]`
-/

namespace A051948.P905539907526240598
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078419 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137922 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A051948.P905539907526240598

namespace A051948

/-- `∪[A078419(n+1), A137922(n+1)]` -/
def P905539907526240598.Spec : Prop :=
  ∀ n, (P905539907526240598.a n : ℤ) = A051948 (n + 1)

end A051948

/-! ## A051948.P11287008816570512519

`∪[A137922(n+1), A246740(n+1)]`
-/

namespace A051948.P11287008816570512519
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137922 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246740 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A051948.P11287008816570512519

namespace A051948

/-- `∪[A137922(n+1), A246740(n+1)]` -/
def P11287008816570512519.Spec : Prop :=
  ∀ n, (P11287008816570512519.a n : ℤ) = A051948 (n + 1)

end A051948

/-!
# A051949: Differences of two factorial numbers.

The programs for A051949, the canonical program `A051949.P14237255743979375876` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A051949 has offset 0).

The definition of A051949 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2347 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A051949.P15982218121927911029

`record[row(n)!-A025581(n)!]`
-/

namespace A051949.P15982218121927911029
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (SequenceMachineLib.triRow n) : ℤ) - (Nat.factorial (A025581 n).toNat : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A051949.P15982218121927911029

namespace A051949

/-- `record[row(n)!-A025581(n)!]` -/
def P15982218121927911029.Spec : Prop :=
  ∀ n, P15982218121927911029.a n = A051949 n

end A051949

/-! ## A051949.P597573766788743957

`record[A002262(n)!-A155170(n)]`
-/

namespace A051949.P597573766788743957
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (A002262 n).toNat : ℤ) - A155170 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A051949.P597573766788743957

namespace A051949

/-- `record[A002262(n)!-A155170(n)]` -/
def P597573766788743957.Spec : Prop :=
  ∀ n, P597573766788743957.a n = A051949 n

end A051949

/-! ## A051949.P14237255743979375876

`record[A003056(n)!-A025581(n)!]`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A051949

/-- `record[A003056(n)!-A025581(n)!]` -/
def P14237255743979375876.Spec : Prop :=
  ∀ n, P14237255743979375876.a n = A051949 n

theorem P14237255743979375876.correct : P14237255743979375876.Spec := by
  intro n
  simp only [A051949]

end A051949

/-! ## A051949.P280353643026850656

`record[A081123(A000267(n))-A053615(n)!]`
-/

namespace A051949.P280353643026850656
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081123 (A000267 n).toNat - (Nat.factorial (A053615 n).toNat : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A051949.P280353643026850656

namespace A051949

/-- `record[A081123(A000267(n))-A053615(n)!]` -/
def P280353643026850656.Spec : Prop :=
  ∀ n, P280353643026850656.a n = A051949 n

end A051949

/-! ## A051949.P8308092839536506570

`record[A003056(n)!-A004736(n+1)!]`
-/

namespace A051949.P8308092839536506570
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (A003056 n).toNat : ℤ) - (Nat.factorial (A004736 (n + 1)).toNat : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A051949.P8308092839536506570

namespace A051949

/-- `record[A003056(n)!-A004736(n+1)!]` -/
def P8308092839536506570.Spec : Prop :=
  ∀ n, P8308092839536506570.a n = A051949 n

end A051949

/-! ## A051949.P5133473858967044819

`record[A137260(A038722(n+1))/A004736(n+1)]`
-/

namespace A051949.P5133473858967044819
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A137260 (A038722 (n + 1)).toNat : ℚ) / (A004736 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A051949.P5133473858967044819

namespace A051949

/-- `record[A137260(A038722(n+1))/A004736(n+1)]` -/
def P5133473858967044819.Spec : Prop :=
  ∀ n, P5133473858967044819.a n = (A051949 n : ℚ)

end A051949

/-! ## A051949.P8879708663531057173

`A276091(record[A073138(n)])`
-/

namespace A051949.P8879708663531057173
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073138 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276091 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A051949.P8879708663531057173

namespace A051949

/-- `A276091(record[A073138(n)])` -/
def P8879708663531057173.Spec : Prop :=
  ∀ n, P8879708663531057173.a n = A051949 n

end A051949

/-!
# A051950: Differences between values of tau(n) (A000005): a(n) = tau(n)-tau(n-1).

The programs for A051950, the canonical program `A051950.P1558606958145203364` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A051950 has offset 2).

The definition of A051950 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000005(n+2)-A000005(n+1)` (program `A051950.P1558606958145203364`, by `A051950.P1558606958145203364.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A051950.P1558606958145203364

`A000005(n+2)-A000005(n+1)`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A051950

/-- `A000005(n+2)-A000005(n+1)` -/
def P1558606958145203364.Spec : Prop :=
  ∀ n, P1558606958145203364.a n = A051950 (n + 2)

theorem P1558606958145203364.correct : P1558606958145203364.Spec := by
  intro n
  simp only [A051950, Nat.add_sub_cancel]

end A051950

/-! ## A051950.P5661068294364144722

`Δ[∏{e}[1+n, #+1]]`
-/

namespace A051950.P5661068294364144722
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), (Nat.factorization (f2 n) p + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A051950.P5661068294364144722

namespace A051950

/-- `Δ[∏{e}[1+n, #+1]]` -/
def P5661068294364144722.Spec : Prop :=
  ∀ n, P5661068294364144722.a n = A051950 (n + 2)

end A051950

/-! ## A051950.P5125790009987968432

`Δ[∑{d}[1+n, gcd(n, #)]]`
-/

namespace A051950.P5125790009987968432
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), Nat.gcd n d

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A051950.P5125790009987968432

namespace A051950

/-- `Δ[∑{d}[1+n, gcd(n, #)]]` -/
def P5125790009987968432.Spec : Prop :=
  ∀ n, P5125790009987968432.a n = A051950 (n + 2)

end A051950

/-! ## A051950.P4167950477084718168

`Δ[∑{d}[n+1, floor(atan(#))]]`
-/

namespace A051950.P4167950477084718168
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), ⌊Real.arctan (d : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A051950.P4167950477084718168

namespace A051950

/-- `Δ[∑{d}[n+1, floor(atan(#))]]` -/
def P4167950477084718168.Spec : Prop :=
  ∀ n, P4167950477084718168.a n = A051950 (n + 2)

end A051950

/-! ## A051950.P9719794668888577194

`Δ[∑{d}[n+1, ceil(acot(#))]]`
-/

namespace A051950.P9719794668888577194
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), ⌈SequenceMachineLib.acot (d : ℝ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A051950.P9719794668888577194

namespace A051950

/-- `Δ[∑{d}[n+1, ceil(acot(#))]]` -/
def P9719794668888577194.Spec : Prop :=
  ∀ n, P9719794668888577194.a n = A051950 (n + 2)

end A051950

/-! ## A051950.P534195175972487541

`Δ[∑{d}[n+1, (n+2)%#]]`
-/

namespace A051950.P534195175972487541
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), (n + 2) % d

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A051950.P534195175972487541

namespace A051950

/-- `Δ[∑{d}[n+1, (n+2)%#]]` -/
def P534195175972487541.Spec : Prop :=
  ∀ n, P534195175972487541.a n = A051950 (n + 2)

end A051950

/-! ## A051950.P14467023051897799916

`Δ[Δ[A006218(n)]]`
-/

namespace A051950.P14467023051897799916
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006218 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A051950.P14467023051897799916

namespace A051950

/-- `Δ[Δ[A006218(n)]]` -/
def P14467023051897799916.Spec : Prop :=
  ∀ n, P14467023051897799916.a n = A051950 (n + 2)

end A051950

/-! ## A051950.P7496104432395686767

`∑[A051951(n)]+1`
-/

namespace A051950.P7496104432395686767
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051951 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A051950.P7496104432395686767

namespace A051950

/-- `∑[A051951(n)]+1` -/
def P7496104432395686767.Spec : Prop :=
  ∀ n, P7496104432395686767.a n = A051950 (n + 2)

end A051950

/-! ## A051950.P15209477196846008894

`Δ[A000005(n+1)]`
-/

namespace A051950.P15209477196846008894
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A051950.P15209477196846008894

namespace A051950

/-- `Δ[A000005(n+1)]` -/
def P15209477196846008894.Spec : Prop :=
  ∀ n, P15209477196846008894.a n = A051950 (n + 2)

/-- Found by the tactic `unfold`. -/
theorem P15209477196846008894.correct : P15209477196846008894.Spec := by
  intro n
  simp only [A051950, Nat.add_sub_cancel, A051950.P15209477196846008894.f1, A051950.P15209477196846008894.a, A051950.P1558606958145203364.a, SequenceMachineLib.memo_apply]

end A051950

/-! ## A051950.P15860133389138134647

`Δ[-A378216(n+1)]`
-/

namespace A051950.P15860133389138134647
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A378216 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A051950.P15860133389138134647

namespace A051950

/-- `Δ[-A378216(n+1)]` -/
def P15860133389138134647.Spec : Prop :=
  ∀ n, P15860133389138134647.a n = A051950 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P15860133389138134647.correct : P15860133389138134647.Spec := by
  intro n
  simp only [A051950, Nat.add_sub_cancel, A051950.P15860133389138134647.f1, A051950.P15860133389138134647.a, A051950.P1558606958145203364.a, A000005, A000005.P16091521709108585461.a, A378216, A378216.P4619166357507459087.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A051950

/-! ## A051950.P14711924742226859684

`Δ[A320111(2*(n+1))]`
-/

namespace A051950.P14711924742226859684
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320111 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A051950.P14711924742226859684

namespace A051950

/-- `Δ[A320111(2*(n+1))]` -/
def P14711924742226859684.Spec : Prop :=
  ∀ n, P14711924742226859684.a n = A051950 (n + 2)

end A051950

/-! ## A051950.P3499380890835332449

`Δ[A338117(2*(n+1))]`
-/

namespace A051950.P3499380890835332449
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338117 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A051950.P3499380890835332449

namespace A051950

/-- `Δ[A338117(2*(n+1))]` -/
def P3499380890835332449.Spec : Prop :=
  ∀ n, P3499380890835332449.a n = A051950 (n + 2)

end A051950

/-! ## A051950.P2008066045246055258

`2*Δ[A000005(2*n-(n-1))/2]`
-/

namespace A051950.P2008066045246055258
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000005 ((2 * n : ℤ) - ((n : ℤ) - 1)).toNat : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 * (f1 (n + 1) - f1 n)

end

end A051950.P2008066045246055258

namespace A051950

/-- `2*Δ[A000005(2*n-(n-1))/2]` -/
def P2008066045246055258.Spec : Prop :=
  ∀ n, P2008066045246055258.a n = (A051950 (n + 2) : ℚ)

end A051950

/-! ## A051950.P16006166396722795298

`A341062(n+1)+A051951(n)`
-/

namespace A051950.P16006166396722795298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341062 (n + 1) + A051951 n

end

end A051950.P16006166396722795298

namespace A051950

/-- `A341062(n+1)+A051951(n)` -/
def P16006166396722795298.Spec : Prop :=
  ∀ n, P16006166396722795298.a n = A051950 (n + 2)

end A051950

/-! ## A051950.P5918456651039735119

`A092405(n+1)-A062011(n+1)`
-/

namespace A051950.P5918456651039735119
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092405 (n + 1) - A062011 (n + 1)

end

end A051950.P5918456651039735119

namespace A051950

/-- `A092405(n+1)-A062011(n+1)` -/
def P5918456651039735119.Spec : Prop :=
  ∀ n, P5918456651039735119.a n = A051950 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P5918456651039735119.correct : P5918456651039735119.Spec := by
  intro n
  simp only [A051950, Nat.add_sub_cancel, A051950.P5918456651039735119.a, A051950.P1558606958145203364.a, A000005, A000005.P16091521709108585461.a, A062011, A062011.P17525320077853469406.a, A092405, A092405.P13454232516479669845.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A051950

/-! ## A051950.P9983722605894072753

`A378216(n+1)-A378216(n+2)`
-/

namespace A051950.P9983722605894072753
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378216 (n + 1) - A378216 (n + 2)

end

end A051950.P9983722605894072753

namespace A051950

/-- `A378216(n+1)-A378216(n+2)` -/
def P9983722605894072753.Spec : Prop :=
  ∀ n, P9983722605894072753.a n = A051950 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P9983722605894072753.correct : P9983722605894072753.Spec := by
  intro n
  simp only [A051950, Nat.add_sub_cancel, A051950.P9983722605894072753.a, A051950.P1558606958145203364.a, A000005, A000005.P16091521709108585461.a, A378216, A378216.P4619166357507459087.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A051950

/-! ## A051950.P14152332106876614401

`Δ[A353362(n+1)+A353361(n+1)]`
-/

namespace A051950.P14152332106876614401
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353362 (n + 1) + A353361 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A051950.P14152332106876614401

namespace A051950

/-- `Δ[A353362(n+1)+A353361(n+1)]` -/
def P14152332106876614401.Spec : Prop :=
  ∀ n, P14152332106876614401.a n = A051950 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P14152332106876614401.correct : P14152332106876614401.Spec := by
  intro n
  simp only [A051950, Nat.add_sub_cancel, A051950.P14152332106876614401.f1, A051950.P14152332106876614401.a, A051950.P1558606958145203364.a, A000005, A000005.P16091521709108585461.a, A353361, A353361.P837842629900726463.f1, A353361.P837842629900726463.a, A353362, A353362.P16534089322779185243.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A353269, A353269.P15395321201713666301.a, A051731, A051731.P11318043630102858095.a, A332814, A332814.P5107622216486189293.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, A102283, A102283.P18218274576938374007.a, A156552, A156552.P8999755264744801691.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A051950

/-! ## A051950.P12401780453314115476

`A320111(2*(n+2))-A320111(2*(n+1))`
-/

namespace A051950.P12401780453314115476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320111 (2 * (n + 2)) - A320111 (2 * (n + 1))

end

end A051950.P12401780453314115476

namespace A051950

/-- `A320111(2*(n+2))-A320111(2*(n+1))` -/
def P12401780453314115476.Spec : Prop :=
  ∀ n, P12401780453314115476.a n = A051950 (n + 2)

end A051950

/-! ## A051950.P16134782881932184882

`A338117(2*(n+2))-A338117(2*(n+1))`
-/

namespace A051950.P16134782881932184882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338117 (2 * (n + 2)) - A338117 (2 * (n + 1))

end

end A051950.P16134782881932184882

namespace A051950

/-- `A338117(2*(n+2))-A338117(2*(n+1))` -/
def P16134782881932184882.Spec : Prop :=
  ∀ n, P16134782881932184882.a n = A051950 (n + 2)

end A051950

/-! ## A051950.P14651405261070560688

`A334112(n+1)+A332902(n+2)-A334112(n+2)`
-/

namespace A051950.P14651405261070560688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334112 (n + 1) + (A332902 (n + 2) - A334112 (n + 2))

end

end A051950.P14651405261070560688

namespace A051950

/-- `A334112(n+1)+A332902(n+2)-A334112(n+2)` -/
def P14651405261070560688.Spec : Prop :=
  ∀ n, P14651405261070560688.a n = A051950 (n + 2)

end A051950

/-!
# A051951: Second differences of tau(n).

The programs for A051951, the canonical program `A051951.P11397954646157849919` is in `Seq.B005.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A051951 has offset 0).

The definition of A051951 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A051951.P9294565122830150241

`Δ[Δ[∑{d}[n, ceil(acot(#))]]]`
-/

namespace A051951.P9294565122830150241
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f3 n), ⌈SequenceMachineLib.acot (d : ℝ)⌉

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A051951.P9294565122830150241

namespace A051951

/-- `Δ[Δ[∑{d}[n, ceil(acot(#))]]]` -/
def P9294565122830150241.Spec : Prop :=
  ∀ n, P9294565122830150241.a n = A051951 n

end A051951

/-! ## A051951.P517909371768020701

`Δ[Δ[∏{e}[n, #+1]]%(n+1)]%(n+1)`
-/

namespace A051951.P517909371768020701
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f3 n), (Nat.factorization (f3 n) p + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((f2 (n + 1) : ℤ) - (f2 n : ℤ)) (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) (n + 1 : ℤ)

end

end A051951.P517909371768020701

namespace A051951

/-- `Δ[Δ[∏{e}[n, #+1]]%(n+1)]%(n+1)` -/
def P517909371768020701.Spec : Prop :=
  ∀ n, P517909371768020701.a n = A051951 n

end A051951

/-! ## A051951.P10090627204083978937

`Δ[A384195(n)-a(n-1)]` with `a(0)=1, a(1)=1`
-/

namespace A051951.P10090627204083978937
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  A384195 n - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A051951.P10090627204083978937

namespace A051951

/-- `Δ[A384195(n)-a(n-1)]` -/
def P10090627204083978937.Spec : Prop :=
  ∀ n, P10090627204083978937.a n = A051951 n

end A051951

/-! ## A051951.P11160788480660290013

`Δ[Δ[A000005(gcd(n, n*a(n-1)))]]` with `a(0)=0`
-/

namespace A051951.P11160788480660290013
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f2 =>
  A000005 (Int.gcd (n : ℤ) ((n : ℤ) * f2 (n - 1)))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A051951.P11160788480660290013

namespace A051951

/-- `Δ[Δ[A000005(gcd(n, n*a(n-1)))]]` -/
def P11160788480660290013.Spec : Prop :=
  ∀ n, P11160788480660290013.a n = A051951 n

end A051951

/-! ## A051951.P11397954646157849919

`Δ[A051950(A028310(n)+1)]`

The canonical program, it is in `Seq.B005.C000`.
-/

namespace A051951

/-- `Δ[A051950(A028310(n)+1)]` -/
def P11397954646157849919.Spec : Prop :=
  ∀ n, P11397954646157849919.a n = A051951 n

theorem P11397954646157849919.correct : P11397954646157849919.Spec := by
  intro n
  simp only [A051951]

end A051951

/-! ## A051951.P3488693268344548255

`A051950(n+2)-A341062(n+1)`
-/

namespace A051951.P3488693268344548255
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051950 (n + 2) - A341062 (n + 1)

end

end A051951.P3488693268344548255

namespace A051951

/-- `A051950(n+2)-A341062(n+1)` -/
def P3488693268344548255.Spec : Prop :=
  ∀ n, P3488693268344548255.a n = A051951 n

end A051951

/-! ## A051951.P12391503240140963884

`Δ[A000005(n+1)-A032741(n)]%(n+1)`
-/

namespace A051951.P12391503240140963884
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1) - A032741 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) (n + 1 : ℤ)

end

end A051951.P12391503240140963884

namespace A051951

/-- `Δ[A000005(n+1)-A032741(n)]%(n+1)` -/
def P12391503240140963884.Spec : Prop :=
  ∀ n, P12391503240140963884.a n = A051951 n

end A051951

/-! ## A051951.P10108026612561310252

`Δ[A341062(1+n)]`
-/

namespace A051951.P10108026612561310252
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341062 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A051951.P10108026612561310252

namespace A051951

/-- `Δ[A341062(1+n)]` -/
def P10108026612561310252.Spec : Prop :=
  ∀ n, P10108026612561310252.a n = A051951 n

end A051951

/-! ## A051951.P4850708362239573004

`Δ[Δ[A032741(n)]]%(n+1)²²`
-/

namespace A051951.P4850708362239573004
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032741 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) (((n + 1) ^ 2) ^ 2 : ℤ)

end

end A051951.P4850708362239573004

namespace A051951

/-- `Δ[Δ[A032741(n)]]%(n+1)²²` -/
def P4850708362239573004.Spec : Prop :=
  ∀ n, P4850708362239573004.a n = A051951 n

end A051951

/-! ## A051951.P2396909208610748586

`Δ[A000007(n)+Δ[A032741(n)]]`
-/

namespace A051951.P2396909208610748586
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032741 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A051951.P2396909208610748586

namespace A051951

/-- `Δ[A000007(n)+Δ[A032741(n)]]` -/
def P2396909208610748586.Spec : Prop :=
  ∀ n, P2396909208610748586.a n = A051951 n

end A051951

/-! ## A051951.P17572852924085861623

`Δ[Δ[A040000(n)+A032741(n)]]`
-/

namespace A051951.P17572852924085861623
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n + A032741 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A051951.P17572852924085861623

namespace A051951

/-- `Δ[Δ[A040000(n)+A032741(n)]]` -/
def P17572852924085861623.Spec : Prop :=
  ∀ n, P17572852924085861623.a n = A051951 n

end A051951

/-! ## A051951.P3480925253752498848

`Δ[Δ[A032741(n)]-A057427(n)]`
-/

namespace A051951.P3480925253752498848
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032741 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n - A057427 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A051951.P3480925253752498848

namespace A051951

/-- `Δ[Δ[A032741(n)]-A057427(n)]` -/
def P3480925253752498848.Spec : Prop :=
  ∀ n, P3480925253752498848.a n = A051951 n

end A051951

/-! ## A051951.P2956539537593691086

`Δ[A070824(n+1)-A032741(n)]`
-/

namespace A051951.P2956539537593691086
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070824 (n + 1) - A032741 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A051951.P2956539537593691086

namespace A051951

/-- `Δ[A070824(n+1)-A032741(n)]` -/
def P2956539537593691086.Spec : Prop :=
  ∀ n, P2956539537593691086.a n = A051951 n

end A051951

/-! ## A051951.P8821643232737600960

`A341062(n+2)-A341062(n+1)`
-/

namespace A051951.P8821643232737600960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341062 (n + 2) - A341062 (n + 1)

end

end A051951.P8821643232737600960

namespace A051951

/-- `A341062(n+2)-A341062(n+1)` -/
def P8821643232737600960.Spec : Prop :=
  ∀ n, P8821643232737600960.a n = A051951 n

end A051951

/-! ## A051951.P11044459629793453993

`Δ[Δ[A032741(n)]-A157532(n+1)]`
-/

namespace A051951.P11044459629793453993
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032741 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n - A157532 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A051951.P11044459629793453993

namespace A051951

/-- `Δ[Δ[A032741(n)]-A157532(n+1)]` -/
def P11044459629793453993.Spec : Prop :=
  ∀ n, P11044459629793453993.a n = A051951 n

end A051951

/-! ## A051951.P265427098152136526

`Δ[A032741(n+1)-A032741(n)]%(n+1)`
-/

namespace A051951.P265427098152136526
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032741 (n + 1) - A032741 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) (n + 1 : ℤ)

end

end A051951.P265427098152136526

namespace A051951

/-- `Δ[A032741(n+1)-A032741(n)]%(n+1)` -/
def P265427098152136526.Spec : Prop :=
  ∀ n, P265427098152136526.a n = A051951 n

end A051951

/-! ## A051951.P17533997123573207718

`Δ[A070824(n+1)-ceil(A168014(n)/(n+1))]`
-/

namespace A051951.P17533997123573207718
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070824 (n + 1) - ⌈(A168014 n : ℚ) / (n + 1 : ℚ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A051951.P17533997123573207718

namespace A051951

/-- `Δ[A070824(n+1)-ceil(A168014(n)/(n+1))]` -/
def P17533997123573207718.Spec : Prop :=
  ∀ n, P17533997123573207718.a n = A051951 n

end A051951

/-! ## A051951.P1985742710194366171

`Δ[A070824(n+1)-(A000005((n-1)%(n+1)+1)-1)]`
-/

namespace A051951.P1985742710194366171
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070824 (n + 1) - (A000005 (Int.tmod ((n : ℤ) - 1) (n + 1 : ℤ) + 1).toNat - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A051951.P1985742710194366171

namespace A051951

/-- `Δ[A070824(n+1)-(A000005((n-1)%(n+1)+1)-1)]` -/
def P1985742710194366171.Spec : Prop :=
  ∀ n, P1985742710194366171.a n = A051951 n

end A051951

/-! ## A051951.P5782310240259516684

`Δ[A070824(n+1)-A000005(A028310(n))]`
-/

namespace A051951.P5782310240259516684
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070824 (n + 1) - A000005 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A051951.P5782310240259516684

namespace A051951

/-- `Δ[A070824(n+1)-A000005(A028310(n))]` -/
def P5782310240259516684.Spec : Prop :=
  ∀ n, P5782310240259516684.a n = A051951 n

end A051951

/-! ## A051951.P9301626357658508974

`Δ[A070824(n+1)-(A000005(A000007(n)+n)-1)]`
-/

namespace A051951.P9301626357658508974
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070824 (n + 1) - (A000005 (A000007 n + (n : ℤ)).toNat - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A051951.P9301626357658508974

namespace A051951

/-- `Δ[A070824(n+1)-(A000005(A000007(n)+n)-1)]` -/
def P9301626357658508974.Spec : Prop :=
  ∀ n, P9301626357658508974.a n = A051951 n

end A051951

/-!
# A051952: Numbers that are not a sum of 3 positive squares nor are of the form 4^a*(8b+7) and which are not multiples of 4.

The programs for A051952, there is no canonical definition to state claims against.
-/

/-! ## A051952.P8470524684589026111

`eq[and(2, n-1), A063691(n)]`
-/

namespace A051952.P8470524684589026111
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 2 ((n : ℤ) - 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063691 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A051952.P8470524684589026111

/-! ## A051952.P9251883942265780337

`∩[or(1, n)+n, A004214(n+1)]`
-/

namespace A051952.P9251883942265780337
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 n + n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004214 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A051952.P9251883942265780337

/-! ## A051952.P11545910546844449793

`1+eq[and(2, n)², A223730(n+1)]`
-/

namespace A051952.P11545910546844449793
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 2 n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223730 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A051952.P11545910546844449793

/-! ## A051952.P14291066826777801929

`A103215(A018134(n))`
-/

namespace A051952.P14291066826777801929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103215 (A018134 n).toNat

end

end A051952.P14291066826777801929

/-! ## A051952.P9525515917125016431

`A064233(A319450(n+1))`
-/

namespace A051952.P9525515917125016431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064233 (A319450 (n + 1)).toNat

end

end A051952.P9525515917125016431

/-!
# A051953: Cototient(n) := n - phi(n).

The programs for A051953, the canonical program `A051953.P11179276897610979764` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A051953 has offset 1).

The definition of A051953 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n+1-A000010(n+1)` (program `A051953.P11179276897610979764`, by `A051953.P11179276897610979764.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A051953.P4751637494938244190

`∑{d}[n+1, A062790(#)]`
-/

namespace A051953.P4751637494938244190
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A062790 d

end

end A051953.P4751637494938244190

namespace A051953

/-- `∑{d}[n+1, A062790(#)]` -/
def P4751637494938244190.Spec : Prop :=
  ∀ n, P4751637494938244190.a n = A051953 (n + 1)

end A051953

/-! ## A051953.P11179276897610979764

`n+1-A000010(n+1)`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A051953

/-- `n+1-A000010(n+1)` -/
def P11179276897610979764.Spec : Prop :=
  ∀ n, P11179276897610979764.a n = A051953 (n + 1)

theorem P11179276897610979764.correct : P11179276897610979764.Spec := by
  intro n
  simp only [A051953, Nat.add_sub_cancel]

end A051953

/-! ## A051953.P18292137869900707183

`A051612(n+1)-A001065(n+1)`
-/

namespace A051953.P18292137869900707183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051612 (n + 1) - A001065 (n + 1)

end

end A051953.P18292137869900707183

namespace A051953

/-- `A051612(n+1)-A001065(n+1)` -/
def P18292137869900707183.Spec : Prop :=
  ∀ n, P18292137869900707183.a n = A051953 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P18292137869900707183.correct : P18292137869900707183.Spec := by
  intro n
  simp only [A051953, Nat.add_sub_cancel, A051953.P18292137869900707183.a, A051953.P11179276897610979764.a, A000010, A000010.P4673923239450215316.a, A001065, A001065.P4097147489331274860.a, A051612, A051612.P4135239823752248514.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A051953

/-! ## A051953.P3721067075317962331

`A318325(n+1)-A318326(n+1)`
-/

namespace A051953.P3721067075317962331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318325 (n + 1) - A318326 (n + 1)

end

end A051953.P3721067075317962331

namespace A051953

/-- `A318325(n+1)-A318326(n+1)` -/
def P3721067075317962331.Spec : Prop :=
  ∀ n, P3721067075317962331.a n = A051953 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3721067075317962331.correct : P3721067075317962331.Spec := by
  intro n
  simp only [A051953, Nat.add_sub_cancel, A051953.P3721067075317962331.a, A051953.P11179276897610979764.a, A000010, A000010.P4673923239450215316.a, A318325, A318325.P6590032439412958240.f1, A318325.P6590032439412958240.a, A318326, A318326.P16485873540069210944.a, A003557, A003557.P6364735403900941810.a, A057427, A057427.P17645173493419391152.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A291784, A291784.P5477271466791787721.f1, A291784.P5477271466791787721.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A353629, A353629.P4050321300049934292.a, A008966, A008966.P18444031257857153223.f1, A008966.P18444031257857153223.a, A252233, A252233.P13324621536471140803.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A051953

/-! ## A051953.P12093122754958550118

`A003557(n+1)*A318305(n+1)`
-/

namespace A051953.P12093122754958550118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003557 (n + 1) * A318305 (n + 1)

end

end A051953.P12093122754958550118

namespace A051953

/-- `A003557(n+1)*A318305(n+1)` -/
def P12093122754958550118.Spec : Prop :=
  ∀ n, P12093122754958550118.a n = A051953 (n + 1)

end A051953

/-! ## A051953.P7777385236928079181

`A243823(n+1)+A010846(n+1)-1`
-/

namespace A051953.P7777385236928079181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243823 (n + 1) + A010846 (n + 1) - 1

end

end A051953.P7777385236928079181

namespace A051953

/-- `A243823(n+1)+A010846(n+1)-1` -/
def P7777385236928079181.Spec : Prop :=
  ∀ n, P7777385236928079181.a n = A051953 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7777385236928079181.correct : P7777385236928079181.Spec := by
  intro n
  simp only [A051953, Nat.add_sub_cancel, A051953.P7777385236928079181.a, A051953.P11179276897610979764.a, A000010, A000010.P4673923239450215316.a, A010846, A010846.P14508317490206257509.f1, A010846.P14508317490206257509.a, A243823, A243823.P1309405451730701218.a, A003557, A003557.P6364735403900941810.a, A045763, A045763.P9156243808986750239.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A243822, A243822.P11643441440473095318.a, A000005, A000005.P16091521709108585461.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A051953

/-! ## A051953.P7531101152490298483

`A219428(n+1)+1`
-/

namespace A051953.P7531101152490298483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219428 (n + 1) + 1

end

end A051953.P7531101152490298483

namespace A051953

/-- `A219428(n+1)+1` -/
def P7531101152490298483.Spec : Prop :=
  ∀ n, P7531101152490298483.a n = A051953 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7531101152490298483.correct : P7531101152490298483.Spec := by
  intro n
  simp only [A051953, Nat.add_sub_cancel, A051953.P7531101152490298483.a, A051953.P11179276897610979764.a, A000010, A000010.P4673923239450215316.a, A219428, A219428.P9184341513320465947.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A051953

/-! ## A051953.P7334812354254115111

`n-A109606(n+1)`
-/

namespace A051953.P7334812354254115111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A109606 (n + 1)

end

end A051953.P7334812354254115111

namespace A051953

/-- `n-A109606(n+1)` -/
def P7334812354254115111.Spec : Prop :=
  ∀ n, P7334812354254115111.a n = A051953 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7334812354254115111.correct : P7334812354254115111.Spec := by
  intro n
  simp only [A051953, Nat.add_sub_cancel, A051953.P7334812354254115111.a, A051953.P11179276897610979764.a, A000010, A000010.P4673923239450215316.a, A109606, A109606.P2415810041766612210.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A051953

/-! ## A051953.P4330070359252120047

`n+1-Δ[A002088(n)]`
-/

namespace A051953.P4330070359252120047
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002088 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - (f1 (n + 1) - f1 n)

end

end A051953.P4330070359252120047

namespace A051953

/-- `n+1-Δ[A002088(n)]` -/
def P4330070359252120047.Spec : Prop :=
  ∀ n, P4330070359252120047.a n = A051953 (n + 1)

end A051953

/-! ## A051953.P386168094968841926

`n+1-Δ[A005728(n)]`
-/

namespace A051953.P386168094968841926
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005728 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - (f1 (n + 1) - f1 n)

end

end A051953.P386168094968841926

namespace A051953

/-- `n+1-Δ[A005728(n)]` -/
def P386168094968841926.Spec : Prop :=
  ∀ n, P386168094968841926.a n = A051953 (n + 1)

end A051953

/-! ## A051953.P8909259715207140964

`1-A000010(n+1)+n`
-/

namespace A051953.P8909259715207140964
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A000010 (n + 1) + (n : ℤ)

end

end A051953.P8909259715207140964

namespace A051953

/-- `1-A000010(n+1)+n` -/
def P8909259715207140964.Spec : Prop :=
  ∀ n, P8909259715207140964.a n = A051953 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P8909259715207140964.correct : P8909259715207140964.Spec := by
  intro n
  simp only [A051953, Nat.add_sub_cancel, A051953.P8909259715207140964.a, A051953.P11179276897610979764.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A051953

/-! ## A051953.P17954806933812479392

`A053158(n+1)-(n+1)`
-/

namespace A051953.P17954806933812479392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053158 (n + 1) - (n + 1 : ℤ)

end

end A051953.P17954806933812479392

namespace A051953

/-- `A053158(n+1)-(n+1)` -/
def P17954806933812479392.Spec : Prop :=
  ∀ n, P17954806933812479392.a n = A051953 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17954806933812479392.correct : P17954806933812479392.Spec := by
  intro n
  simp only [A051953, Nat.add_sub_cancel, A051953.P17954806933812479392.a, A051953.P11179276897610979764.a, A000010, A000010.P4673923239450215316.a, A053158, A053158.P11533641159092355549.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A051953

/-! ## A051953.P9167223255108976342

`2-A039649(n+1)+n`
-/

namespace A051953.P9167223255108976342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A039649 (n + 1) + (n : ℤ)

end

end A051953.P9167223255108976342

namespace A051953

/-- `2-A039649(n+1)+n` -/
def P9167223255108976342.Spec : Prop :=
  ∀ n, P9167223255108976342.a n = A051953 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9167223255108976342.correct : P9167223255108976342.Spec := by
  intro n
  simp only [A051953, Nat.add_sub_cancel, A051953.P9167223255108976342.a, A051953.P11179276897610979764.a, A000010, A000010.P4673923239450215316.a, A039649, A039649.P16717312505280968063.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A051953

/-! ## A051953.P10488912230823727370

`A053650(n+1)/(n+1)`
-/

namespace A051953.P10488912230823727370
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A053650 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A051953.P10488912230823727370

namespace A051953

/-- `A053650(n+1)/(n+1)` -/
def P10488912230823727370.Spec : Prop :=
  ∀ n, P10488912230823727370.a n = (A051953 (n + 1) : ℚ)

end A051953

/-! ## A051953.P5093912596612944071

`(n-A074057(n+3))/2`
-/

namespace A051953.P5093912596612944071
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - A074057 (n + 3) : ℚ) / 2

end

end A051953.P5093912596612944071

namespace A051953

/-- `(n-A074057(n+3))/2` -/
def P5093912596612944071.Spec : Prop :=
  ∀ n, P5093912596612944071.a n = (A051953 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P5093912596612944071.correct : P5093912596612944071.Spec := by
  intro n
  simp only [A051953, Nat.add_sub_cancel, A051953.P5093912596612944071.a, A051953.P11179276897610979764.a, A000010, A000010.P4673923239450215316.a, A074057, A074057.P5713316463646011208.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A051953

/-! ## A051953.P15707224902101754528

`A062955(n+1)%(n+1)`
-/

namespace A051953.P15707224902101754528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A062955 (n + 1)) (n + 1 : ℤ)

end

end A051953.P15707224902101754528

namespace A051953

/-- `A062955(n+1)%(n+1)` -/
def P15707224902101754528.Spec : Prop :=
  ∀ n, P15707224902101754528.a n = A051953 (n + 1)

end A051953

/-! ## A051953.P17777312008057531517

`A258434(n+1)%(n+1)`
-/

namespace A051953.P17777312008057531517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A258434 (n + 1)) (n + 1 : ℤ)

end

end A051953.P17777312008057531517

namespace A051953

/-- `A258434(n+1)%(n+1)` -/
def P17777312008057531517.Spec : Prop :=
  ∀ n, P17777312008057531517.a n = A051953 (n + 1)

end A051953

/-! ## A051953.P3230533428770435464

`A345891(n+1)%(n+1)`
-/

namespace A051953.P3230533428770435464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A345891 (n + 1)) (n + 1 : ℤ)

end

end A051953.P3230533428770435464

namespace A051953

/-- `A345891(n+1)%(n+1)` -/
def P3230533428770435464.Spec : Prop :=
  ∀ n, P3230533428770435464.a n = A051953 (n + 1)

end A051953

/-! ## A051953.P1722572082070274108

`A046151(n+1)%(n+2)`
-/

namespace A051953.P1722572082070274108
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A046151 (n + 1)) (n + 2 : ℤ)

end

end A051953.P1722572082070274108

namespace A051953

/-- `A046151(n+1)%(n+2)` -/
def P1722572082070274108.Spec : Prop :=
  ∀ n, P1722572082070274108.a n = A051953 (n + 1)

end A051953

/-! ## A051953.P9805301978110921038

`∑{#}[n, 1-floor(1/gcd(n+1, #))]`
-/

namespace A051953.P9805301978110921038
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (1 - ⌊1 / (Nat.gcd (n + 1) k : ℚ)⌋)

end

end A051953.P9805301978110921038

namespace A051953

/-- `∑{#}[n, 1-floor(1/gcd(n+1, #))]` -/
def P9805301978110921038.Spec : Prop :=
  ∀ n, P9805301978110921038.a n = A051953 (n + 1)

end A051953

/-!
# A051954: a(n) = smallest palindrome > a(n-1) such that a(1)*a(2)*...*a(n) - 1 is a prime.

The programs for A051954, there is no canonical definition to state claims against.
-/

/-! ## A051954.P9972015444255457068

`A032573(A032581(n+2)+A032550(n+3))`
-/

namespace A051954.P9972015444255457068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032573 (A032581 (n + 2) + A032550 (n + 3)).toNat

end

end A051954.P9972015444255457068

/-! ## A051954.P3927484359123342309

`record[A035486(A204926(n+2)+A035486(n+1))]`
-/

namespace A051954.P3927484359123342309
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035486 (A204926 (n + 2) + A035486 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A051954.P3927484359123342309

/-!
# A051958: a(n) = 2*a(n-1) + 24*a(n-2), a(0)=0, a(1)=1.

The programs for A051958, the canonical program `A051958.P16733244517638860029` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A051958 has offset 0).

The definition of A051958 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*a(n-1)+24*a(n-2)` (program `A051958.P16733244517638860029`, by `A051958.P16733244517638860029.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A051958.P3343854169288807686

`ogf(x/(1-2x-24x^2))`
-/

namespace A051958.P3343854169288807686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1] [1, -2, -24] n

end

end A051958.P3343854169288807686

namespace A051958

/-- `ogf(x/(1-2x-24x^2))` -/
def P3343854169288807686.Spec : Prop :=
  ∀ n, P3343854169288807686.a n = A051958 n

/-- Found by the tactic `generating_function`. -/
theorem P3343854169288807686.correct : P3343854169288807686.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A051958, Nat.add_sub_cancel, A051958.P3343854169288807686.a, A051958.P16733244517638860029.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A051958

/-! ## A051958.P16733244517638860029

`2*a(n-1)+24*a(n-2)` with `a(0)=0, a(1)=1`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A051958

/-- `2*a(n-1)+24*a(n-2)` -/
def P16733244517638860029.Spec : Prop :=
  ∀ n, (P16733244517638860029.a n : ℤ) = A051958 n

theorem P16733244517638860029.correct : P16733244517638860029.Spec := by
  intro n
  simp only [A051958]

end A051958

/-! ## A051958.P9957750913388851125

`2^(n-1)*A015441(n)`
-/

namespace A051958.P9957750913388851125
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * (A015441 n : ℚ)

end

end A051958.P9957750913388851125

namespace A051958

/-- `2^(n-1)*A015441(n)` -/
def P9957750913388851125.Spec : Prop :=
  ∀ n, P9957750913388851125.a n = (A051958 n : ℚ)

end A051958

/-! ## A051958.P1117092869374147209

`(6^n-(-4)^n)/10`
-/

namespace A051958.P1117092869374147209
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((6 ^ n : ℤ) - (-4) ^ n : ℚ) / 10

end

end A051958.P1117092869374147209

namespace A051958

/-- `(6^n-(-4)^n)/10` -/
def P1117092869374147209.Spec : Prop :=
  ∀ n, P1117092869374147209.a n = (A051958 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P1117092869374147209.correct : P1117092869374147209.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A051958, Nat.add_sub_cancel, A051958.P1117092869374147209.a, A051958.P16733244517638860029.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A051958, Nat.add_sub_cancel, A051958.P1117092869374147209.a, A051958.P16733244517638860029.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A051958

/-! ## A051958.P3237825349400508286

`(-4)^(n-1)+6*a(n-1)` with `a(0)=0`
-/

namespace A051958.P3237825349400508286
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0] fun n a =>
  (-4 : ℚ) ^ ((n : ℤ) - 1 : ℤ) + 6 * a (n - 1)

end

end A051958.P3237825349400508286

namespace A051958

/-- `(-4)^(n-1)+6*a(n-1)` -/
def P3237825349400508286.Spec : Prop :=
  ∀ n, P3237825349400508286.a n = (A051958 n : ℚ)

end A051958

/-! ## A051958.P4271144752448248006

`A015441(n)*A131577(n)`
-/

namespace A051958.P4271144752448248006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015441 n * A131577 n

end

end A051958.P4271144752448248006

namespace A051958

/-- `A015441(n)*A131577(n)` -/
def P4271144752448248006.Spec : Prop :=
  ∀ n, P4271144752448248006.a n = A051958 n

end A051958

/-! ## A051958.P2412463996004944756

`lcm(A011782(n), A015441(n))`
-/

namespace A051958.P2412463996004944756
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A011782 n) (A015441 n)

end

end A051958.P2412463996004944756

namespace A051958

/-- `lcm(A011782(n), A015441(n))` -/
def P2412463996004944756.Spec : Prop :=
  ∀ n, (P2412463996004944756.a n : ℤ) = A051958 n

end A051958

/-! ## A051958.P7071139856754033610

`Δ[A091002(n)]*A011782(n)`
-/

namespace A051958.P7071139856754033610
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091002 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A011782 n

end

end A051958.P7071139856754033610

namespace A051958

/-- `Δ[A091002(n)]*A011782(n)` -/
def P7071139856754033610.Spec : Prop :=
  ∀ n, P7071139856754033610.a n = A051958 n

end A051958

/-! ## A051958.P11649868404286344342

`abs(A091005(n+1))*A011782(n)`
-/

namespace A051958.P11649868404286344342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A091005 (n + 1)| * A011782 n

end

end A051958.P11649868404286344342

namespace A051958

/-- `abs(A091005(n+1))*A011782(n)` -/
def P11649868404286344342.Spec : Prop :=
  ∀ n, P11649868404286344342.a n = A051958 n

end A051958

/-!
# A051959: Expansion of (1+6*x)/((1-2*x-x^2)*(1-x)^2).

The programs for A051959, the canonical program `A051959.P13350278011154144203` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A051959 has offset 0).

The definition of A051959 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+6x)/(1-4x+4x^2-x^4))` (program `A051959.P13350278011154144203`, by `A051959.P13350278011154144203.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A051959.P13350278011154144203

`ogf((1+6x)/(1-4x+4x^2-x^4))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A051959

/-- `ogf((1+6x)/(1-4x+4x^2-x^4))` -/
def P13350278011154144203.Spec : Prop :=
  ∀ n, P13350278011154144203.a n = A051959 n

theorem P13350278011154144203.correct : P13350278011154144203.Spec := by
  intro n
  simp only [A051959]

end A051959

/-! ## A051959.P1462885981387475700

`2*a(n-1)+a(n-2)+7*n+1` with `a(0)=1, a(1)=10`
-/

namespace A051959.P1462885981387475700
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 10] fun n a =>
  2 * a (n - 1) + a (n - 2) + (7 * n + 1)

end

end A051959.P1462885981387475700

namespace A051959

/-- `2*a(n-1)+a(n-2)+7*n+1` -/
def P1462885981387475700.Spec : Prop :=
  ∀ n, (P1462885981387475700.a n : ℤ) = A051959 n

/-- Found by the tactic `generating_function`. -/
theorem P1462885981387475700.correct : P1462885981387475700.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A051959, Nat.add_sub_cancel, A051959.P1462885981387475700.a, A051959.P13350278011154144203.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A051959

/-! ## A051959.P15387034512581890785

`∑[ogf((1+6x)/(1-3x+x^2+x^3))]`
-/

namespace A051959.P15387034512581890785
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 6] [1, -3, 1, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051959.P15387034512581890785

namespace A051959

/-- `∑[ogf((1+6x)/(1-3x+x^2+x^3))]` -/
def P15387034512581890785.Spec : Prop :=
  ∀ n, P15387034512581890785.a n = A051959 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15387034512581890785.correct : P15387034512581890785.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A051959, Nat.add_sub_cancel, A051959.P15387034512581890785.f1, A051959.P15387034512581890785.a, A051959.P13350278011154144203.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 6] [1, -4, 4, 0, -1] [1] [1, -4, 4, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 6] [1, -3, 1, 1] [1] [1, -3, 1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A051959

/-! ## A051959.P17873775831172240313

`∑[∑[2*a(n-1)+a(n-2)]]` with `a(0)=1, a(1)=8`
-/

namespace A051959.P17873775831172240313
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 8] fun n f2 =>
  2 * f2 (n - 1) + f2 (n - 2)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051959.P17873775831172240313

namespace A051959

/-- `∑[∑[2*a(n-1)+a(n-2)]]` -/
def P17873775831172240313.Spec : Prop :=
  ∀ n, (P17873775831172240313.a n : ℤ) = A051959 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P17873775831172240313.correct : P17873775831172240313.Spec := by
  sequence_tactic Tactics.offset_window_closers [A051959] [A051959.P17873775831172240313.f2, A051959.P17873775831172240313.f1, A051959.P17873775831172240313.a, A051959.P13350278011154144203.a] []

end A051959

/-! ## A051959.P441760372628948802

`∑[∑[a(n-1)+a(n-1)+a(n-2)]]` with `a(0)=1, a(1)=8`
-/

namespace A051959.P441760372628948802
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 8] fun n f2 =>
  f2 (n - 1) + (f2 (n - 1) + f2 (n - 2))

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051959.P441760372628948802

namespace A051959

/-- `∑[∑[a(n-1)+a(n-1)+a(n-2)]]` -/
def P441760372628948802.Spec : Prop :=
  ∀ n, (P441760372628948802.a n : ℤ) = A051959 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P441760372628948802.correct : P441760372628948802.Spec := by
  sequence_tactic Tactics.offset_window_closers [A051959] [A051959.P441760372628948802.f2, A051959.P441760372628948802.f1, A051959.P441760372628948802.a, A051959.P13350278011154144203.a] []

end A051959

/-! ## A051959.P16685729416925784316

`∑[A048771(n)]`
-/

namespace A051959.P16685729416925784316
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048771 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051959.P16685729416925784316

namespace A051959

/-- `∑[A048771(n)]` -/
def P16685729416925784316.Spec : Prop :=
  ∀ n, P16685729416925784316.a n = A051959 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16685729416925784316.correct : P16685729416925784316.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A051959, Nat.add_sub_cancel, A051959.P16685729416925784316.f1, A051959.P16685729416925784316.a, A051959.P13350278011154144203.a, A048771, A048771.P14185889891628416090.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 6] [1, -4, 4, 0, -1] [1] [1, -4, 4, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A051959

/-! ## A051959.P17674665284690473815

`∑[∑[A048695(n)]]`
-/

namespace A051959.P17674665284690473815
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048695 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051959.P17674665284690473815

namespace A051959

/-- `∑[∑[A048695(n)]]` -/
def P17674665284690473815.Spec : Prop :=
  ∀ n, P17674665284690473815.a n = A051959 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17674665284690473815.correct : P17674665284690473815.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A051959] [A051959.P17674665284690473815.f2, A051959.P17674665284690473815.f1, A051959.P17674665284690473815.a, A051959.P13350278011154144203.a] [A048695, A048695.P12312906506144184987.a]

end A051959

/-! ## A051959.P17156340932349305320

`∑[∑[A048696(n)-A000129(n)]]`
-/

namespace A051959.P17156340932349305320
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048696 n - A000129 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051959.P17156340932349305320

namespace A051959

/-- `∑[∑[A048696(n)-A000129(n)]]` -/
def P17156340932349305320.Spec : Prop :=
  ∀ n, P17156340932349305320.a n = A051959 n

end A051959

/-! ## A051959.P15787587746042394881

`∑[A048772(n)-∑[A000129(n)]]`
-/

namespace A051959.P15787587746042394881
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000129 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048772 n - ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051959.P15787587746042394881

namespace A051959

/-- `∑[A048772(n)-∑[A000129(n)]]` -/
def P15787587746042394881.Spec : Prop :=
  ∀ n, P15787587746042394881.a n = A051959 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15787587746042394881.correct : P15787587746042394881.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A051959] [A051959.P15787587746042394881.f2, A051959.P15787587746042394881.f1, A051959.P15787587746042394881.a, A051959.P13350278011154144203.a] [A000129, A000129.P3563729298025900801.a, A048772, A048772.P11156229129801561525.a]

end A051959

/-! ## A051959.P3865385553258875101

`A048739(n)+∑[A048772(n)-A048739(n)]`
-/

namespace A051959.P3865385553258875101
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048772 n - A048739 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048739 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051959.P3865385553258875101

namespace A051959

/-- `A048739(n)+∑[A048772(n)-A048739(n)]` -/
def P3865385553258875101.Spec : Prop :=
  ∀ n, P3865385553258875101.a n = A051959 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3865385553258875101.correct : P3865385553258875101.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A051959] [A051959.P3865385553258875101.f1, A051959.P3865385553258875101.a, A051959.P13350278011154144203.a] [A048739, A048739.P4331701808788193341.a, A048772, A048772.P11156229129801561525.a]

end A051959

/-! ## A051959.P18223606039978521137

`∑[∑[A048654(n)+A048655(n)-A001333(n)]]`
-/

namespace A051959.P18223606039978521137
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048654 n + (A048655 n - A001333 n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051959.P18223606039978521137

namespace A051959

/-- `∑[∑[A048654(n)+A048655(n)-A001333(n)]]` -/
def P18223606039978521137.Spec : Prop :=
  ∀ n, P18223606039978521137.a n = A051959 n

end A051959

/-!
# A051960: a(n) = C(n)*(3n+2) where C(n) = Catalan numbers = A000108.

The programs for A051960, the canonical program `A051960.P3694803677626322338` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A051960 has offset 0).

The definition of A051960 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A051960.P10716721964516503449

`A000108(n)*(3*n+2)`
-/

namespace A051960.P10716721964516503449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000108 n * (3 * n + 2 : ℤ)

end

end A051960.P10716721964516503449

namespace A051960

/-- `A000108(n)*(3*n+2)` -/
def P10716721964516503449.Spec : Prop :=
  ∀ n, P10716721964516503449.a n = A051960 n

end A051960

/-! ## A051960.P3694803677626322338

`A051924(n+1)+A000108(n)`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A051960

/-- `A051924(n+1)+A000108(n)` -/
def P3694803677626322338.Spec : Prop :=
  ∀ n, P3694803677626322338.a n = A051960 n

theorem P3694803677626322338.correct : P3694803677626322338.Spec := by
  intro n
  simp only [A051960]

end A051960

/-! ## A051960.P13252259137363980727

`2*A000984(n)+A001791(n)`
-/

namespace A051960.P13252259137363980727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000984 n + A001791 n

end

end A051960.P13252259137363980727

namespace A051960

/-- `2*A000984(n)+A001791(n)` -/
def P13252259137363980727.Spec : Prop :=
  ∀ n, P13252259137363980727.a n = A051960 n

end A051960

/-! ## A051960.P6423895841505964782

`C(2*n, n)+C(2*n+1, n)`
-/

namespace A051960.P6423895841505964782
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 * n) n + Nat.choose (2 * n + 1) n

end

end A051960.P6423895841505964782

namespace A051960

/-- `C(2*n, n)+C(2*n+1, n)` -/
def P6423895841505964782.Spec : Prop :=
  ∀ n, (P6423895841505964782.a n : ℤ) = A051960 n

end A051960

/-! ## A051960.P7588684559547251686

`record[a(n-1)/(floor(n/2)/n-1)]+∏[4-2/(n+1)]/2` with `a(0)=1`
-/

namespace A051960.P7588684559547251686
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f1 =>
  f1 (n - 1) / ((⌊(n : ℚ) / 2⌋ : ℚ) / (n : ℚ) - 1)

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  4 - 2 / (n + 1 : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + (∏ j ∈ Finset.range (n + 1), f2 j) / 2

end

end A051960.P7588684559547251686

namespace A051960

/-- `record[a(n-1)/(floor(n/2)/n-1)]+∏[4-2/(n+1)]/2` -/
def P7588684559547251686.Spec : Prop :=
  ∀ n, P7588684559547251686.a n = (A051960 n : ℚ)

end A051960

/-! ## A051960.P784339127273795651

`A050168(Δ[n²])`
-/

namespace A051960.P784339127273795651
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050168 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A051960.P784339127273795651

namespace A051960

/-- `A050168(Δ[n²])` -/
def P784339127273795651.Spec : Prop :=
  ∀ n, P784339127273795651.a n = A051960 n

end A051960

/-! ## A051960.P15173202271210651035

`Δ[A072100(Δ[n²])]`
-/

namespace A051960.P15173202271210651035
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072100 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A051960.P15173202271210651035

namespace A051960

/-- `Δ[A072100(Δ[n²])]` -/
def P15173202271210651035.Spec : Prop :=
  ∀ n, P15173202271210651035.a n = A051960 n

end A051960

/-! ## A051960.P11689892002525673305

`A208976(2*n)+1`
-/

namespace A051960.P11689892002525673305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208976 (2 * n) + 1

end

end A051960.P11689892002525673305

namespace A051960

/-- `A208976(2*n)+1` -/
def P11689892002525673305.Spec : Prop :=
  ∀ n, P11689892002525673305.a n = A051960 n

end A051960

/-! ## A051960.P10684723519900927620

`A028283(n+1)/2`
-/

namespace A051960.P10684723519900927620
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028283 (n + 1) : ℚ) / 2

end

end A051960.P10684723519900927620

namespace A051960

/-- `A028283(n+1)/2` -/
def P10684723519900927620.Spec : Prop :=
  ∀ n, P10684723519900927620.a n = (A051960 n : ℚ)

end A051960

/-! ## A051960.P2391265236845067512

`Δ[Δ[n*A155587(n)]]`
-/

namespace A051960.P2391265236845067512
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A155587 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A051960.P2391265236845067512

namespace A051960

/-- `Δ[Δ[n*A155587(n)]]` -/
def P2391265236845067512.Spec : Prop :=
  ∀ n, P2391265236845067512.a n = A051960 n

end A051960

/-! ## A051960.P7738350983744682675

`Δ[Δ[n*A166588(2*n)]]`
-/

namespace A051960.P7738350983744682675
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A166588 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A051960.P7738350983744682675

namespace A051960

/-- `Δ[Δ[n*A166588(2*n)]]` -/
def P7738350983744682675.Spec : Prop :=
  ∀ n, P7738350983744682675.a n = A051960 n

end A051960

/-! ## A051960.P9491609131771043006

`A001700(n)+A000984(n)`
-/

namespace A051960.P9491609131771043006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001700 n + A000984 n

end

end A051960.P9491609131771043006

namespace A051960

/-- `A001700(n)+A000984(n)` -/
def P9491609131771043006.Spec : Prop :=
  ∀ n, P9491609131771043006.a n = A051960 n

end A051960

/-! ## A051960.P17001777704117162290

`A028329(n)+A001791(n)`
-/

namespace A051960.P17001777704117162290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028329 n + A001791 n

end

end A051960.P17001777704117162290

namespace A051960

/-- `A028329(n)+A001791(n)` -/
def P17001777704117162290.Spec : Prop :=
  ∀ n, P17001777704117162290.a n = A051960 n

end A051960

/-! ## A051960.P1561006766191667352

`A165205(n)+A088218(n)`
-/

namespace A051960.P1561006766191667352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165205 n + A088218 n

end

end A051960.P1561006766191667352

namespace A051960

/-- `A165205(n)+A088218(n)` -/
def P1561006766191667352.Spec : Prop :=
  ∀ n, P1561006766191667352.a n = A051960 n

end A051960

/-! ## A051960.P9967999311184235676

`A323229(n)+A134760(n)`
-/

namespace A051960.P9967999311184235676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323229 n + A134760 n

end

end A051960.P9967999311184235676

namespace A051960

/-- `A323229(n)+A134760(n)` -/
def P9967999311184235676.Spec : Prop :=
  ∀ n, P9967999311184235676.a n = A051960 n

end A051960

/-! ## A051960.P14741279028149719048

`A038665(n)-A077587(n)`
-/

namespace A051960.P14741279028149719048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038665 n - A077587 n

end

end A051960.P14741279028149719048

namespace A051960

/-- `A038665(n)-A077587(n)` -/
def P14741279028149719048.Spec : Prop :=
  ∀ n, P14741279028149719048.a n = A051960 n

end A051960

/-! ## A051960.P13610646324095938383

`A053368(n)-A162551(n)`
-/

namespace A051960.P13610646324095938383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053368 n - A162551 n

end

end A051960.P13610646324095938383

namespace A051960

/-- `A053368(n)-A162551(n)` -/
def P13610646324095938383.Spec : Prop :=
  ∀ n, P13610646324095938383.a n = A051960 n

end A051960

/-! ## A051960.P11500486510912150278

`A134762(n)-A120304(n)`
-/

namespace A051960.P11500486510912150278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134762 n - A120304 n

end

end A051960.P11500486510912150278

namespace A051960

/-- `A134762(n)-A120304(n)` -/
def P11500486510912150278.Spec : Prop :=
  ∀ n, P11500486510912150278.a n = A051960 n

end A051960

/-! ## A051960.P12949226373673343456

`A184937(n)-A088218(n)`
-/

namespace A051960.P12949226373673343456
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184937 n - A088218 n

end

end A051960.P12949226373673343456

namespace A051960

/-- `A184937(n)-A088218(n)` -/
def P12949226373673343456.Spec : Prop :=
  ∀ n, P12949226373673343456.a n = A051960 n

end A051960

/-! ## A051960.P5130741303090400648

`A051944(n)-A276666(n)`
-/

namespace A051960.P5130741303090400648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051944 n - A276666 n

end

end A051960.P5130741303090400648

namespace A051960

/-- `A051944(n)-A276666(n)` -/
def P5130741303090400648.Spec : Prop :=
  ∀ n, P5130741303090400648.a n = A051960 n

end A051960

/-!
# A051961: Smallest number w such that A051953(w) = w - phi(w) is the n-th prime.

The programs for A051961, there is no canonical definition to state claims against.
-/

/-! ## A051961.P10113732616288422955

`A063507(A000040(n+1))`
-/

namespace A051961.P10113732616288422955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063507 (A000040 (n + 1)).toNat

end

end A051961.P10113732616288422955

/-! ## A051961.P17488670471057949315

`A063507(Δ[A007504(n)])`
-/

namespace A051961.P17488670471057949315
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063507 (f1 (n + 1) - f1 n).toNat

end

end A051961.P17488670471057949315

/-! ## A051961.P2556538058732932231

`A268597(A006093(n+1))`
-/

namespace A051961.P2556538058732932231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268597 (A006093 (n + 1)).toNat

end

end A051961.P2556538058732932231

/-!
# A051966: Discriminants of real quadratic fields with class number 2 and related continued fraction period length of 1.

The programs for A051966, there is no canonical definition to state claims against.
-/

/-! ## A051966.P12948739773577219782

`∩[A053330(n+1), A379723(n+1)]`
-/

namespace A051966.P12948739773577219782
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053330 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379723 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A051966.P12948739773577219782

/-!
# A051969: Discriminants of real quadratic fields with class number 2 and related continued fraction period length of 4.

The programs for A051969, there is no canonical definition to state claims against.
-/

/-! ## A051969.P7363507064074858840

`A359352(A360399(2*n+5))+A062051(n)`
-/

namespace A051969.P7363507064074858840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359352 (A360399 (2 * n + 5)).toNat + A062051 n

end

end A051969.P7363507064074858840

/-!
# A051990: Discriminants of real quadratic fields of ERD-type with class groups of exponent 2 and discriminants of the form D = r^2*k^2+k, k odd.

The programs for A051990, there is no canonical definition to state claims against.
-/

/-! ## A051990.P11087205230203336485

`A051996(n+1)+(A051993(n+1)*A051996(n+1))²`
-/

namespace A051990.P11087205230203336485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051996 (n + 1) + (A051993 (n + 1) * A051996 (n + 1)) ^ 2

end

end A051990.P11087205230203336485

/-! ## A051990.P3140519262277626132

`A053330(lt[A003172(n+1), A081472(n+1)])`
-/

namespace A051990.P3140519262277626132
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003172 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081472 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053330 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A051990.P3140519262277626132

/-!
# A051991: Discriminants of real quadratic fields of ERD-type with class groups of exponent 2 and discriminants of the form D = r^2*k^2+2k, k odd.

The programs for A051991, there is no canonical definition to state claims against.
-/

/-! ## A051991.P4363590113315543451

`A276886(A276885(2*n+5))-A276883(n+1)`
-/

namespace A051991.P4363590113315543451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276886 (A276885 (2 * n + 5)).toNat - A276883 (n + 1)

end

end A051991.P4363590113315543451

/-!
# A051992: Discriminants of real quadratic fields of ERD-type with class groups of exponent 2 and discriminants of the form D = r^2*k^2+4k, k odd.

The programs for A051992, there is no canonical definition to state claims against.
-/

/-! ## A051992.P6936712611044343806

`∩[A053330(n+1), A107996(n+1)]`
-/

namespace A051992.P6936712611044343806
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053330 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107996 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A051992.P6936712611044343806

/-! ## A051992.P6667078282873232129

`∩[A094619(n+1), A222947(n)]`
-/

namespace A051992.P6667078282873232129
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094619 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222947 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A051992.P6667078282873232129

/-! ## A051992.P9273637564649422836

`∩[A053330(n+3), A222947(2*(n+2))]`
-/

namespace A051992.P9273637564649422836
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053330 (n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222947 (2 * (n + 2))

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A051992.P9273637564649422836

/-!
# A051993: Consider real quadratic fields of ERD-type with class groups of exponent 2 and discriminants of the form D = r^2*k^2+k, k odd; sequence gives values of r.

The programs for A051993, there is no canonical definition to state claims against.
-/

/-! ## A051993.P5232414697211335669

`A006703(A051996(n+1)+A051990(n+1))`
-/

namespace A051993.P5232414697211335669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006703 (A051996 (n + 1) + A051990 (n + 1)).toNat

end

end A051993.P5232414697211335669

/-! ## A051993.P12736061727612198230

`A010341(A051996(n+1)+A051990(n+1))`
-/

namespace A051993.P12736061727612198230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010341 (A051996 (n + 1) + A051990 (n + 1)).toNat

end

end A051993.P12736061727612198230

/-! ## A051993.P13658424571219222584

`A006703(4*A051990(n+1))`
-/

namespace A051993.P13658424571219222584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006703 (4 * A051990 (n + 1)).toNat

end

end A051993.P13658424571219222584

/-! ## A051993.P5987966625439150313

`A010341(4*A051990(n+1))`
-/

namespace A051993.P5987966625439150313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010341 (4 * A051990 (n + 1)).toNat

end

end A051993.P5987966625439150313

/-!
# A051994: Consider real quadratic fields of ERD-type with class groups of exponent 2 and discriminants of the form D = r^2*k^2+2k, k odd; sequence gives values of r.

The programs for A051994, there is no canonical definition to state claims against.
-/

/-! ## A051994.P1251786981890353752

`A006703(A051991(n+1))`
-/

namespace A051994.P1251786981890353752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006703 (A051991 (n + 1)).toNat

end

end A051994.P1251786981890353752

/-! ## A051994.P11965699171887635039

`A010341(A051991(1+n))`
-/

namespace A051994.P11965699171887635039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010341 (A051991 (1 + n)).toNat

end

end A051994.P11965699171887635039

/-!
# A051999: Minimal value w such that A051953(w) = w - phi(w) is prime and w has n prime divisors.

The programs for A051999, there is no canonical definition to state claims against.
-/

/-! ## A051999.P6472771604521821890

`A121373(∏[2*(n+2)]/4)+∏[A027699(n+1)]`
-/

namespace A051999.P6472771604521821890
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027699 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121373 (SequenceMachineLib.roundAway (((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / 4)).toNat + ∏ j ∈ Finset.range (n + 1), f2 j

end

end A051999.P6472771604521821890

