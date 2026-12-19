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
import Seq.B000.C031
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C038
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C047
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
import Seq.B001.C009
import Seq.B001.C010
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C001
import Seq.B006.C000
import Seq.B006.C001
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
import Seq.Opaque.C015
import Seq.Opaque.C016
import Seq.Opaque.C017
import Seq.Opaque.C018
import Seq.Opaque.C020
import Seq.Opaque.C021
import Seq.Opaque.C022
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
# A133002: Numerators of Blandin-Diaz compositional Bernoulli numbers (B^S)_1,n.

The programs for A133002, there is no canonical definition to state claims against.
-/

/-! ## A133002.P6742420641644513491

`or((-1)^n, A002034(ceil(10^n/9)))`
-/

namespace A133002.P6742420641644513491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor ((-1) ^ n) (A002034 ⌈(10 ^ n : ℚ) / 9⌉.toNat)

end

end A133002.P6742420641644513491

/-!
# A133003: Denominators of Blandin-Diaz compositional Bernoulli numbers (B^S)_1,n.

The programs for A133003, there is no canonical definition to state claims against.
-/

/-! ## A133003.P10130746027827686963

`A132097(n)/A056059(ceil(10^n/9))`
-/

namespace A133003.P10130746027827686963
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A132097 n : ℚ) / (A056059 ⌈(10 ^ n : ℚ) / 9⌉.toNat : ℚ)

end

end A133003.P10130746027827686963

/-!
# A133004: Numerators of Blandin-Diaz compositional Bernoulli numbers C_2,n.

The programs for A133004, there is no canonical definition to state claims against.
-/

/-! ## A133004.P10242114190735694894

`A018531(n+1)-C(A018486(n+1), A230305(3*n+2))`
-/

namespace A133004.P10242114190735694894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018531 (n + 1) - (Nat.choose (A018486 (n + 1)).toNat (A230305 (3 * n + 2)).toNat : ℤ)

end

end A133004.P10242114190735694894

/-!
# A133008: The defining property of the sequences {A, B} = {A000028, A000379} is that they are the unique pair of sets complementary with respect to the positive integers such that p(n) = |{x : x, y in A, x < y, xy = n}| = |{x : x, y in B, x < y, xy = n}| for all n >= 1. The present sequence gives the values of p(n).

The programs for A133008, the canonical program `A133008.P17546848740536415072` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A133008 has offset 1).

The definition of A133008 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 119 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A133008.P15331254524626684635

`A036863(A061336(∑[n])+A000005(n+1)+1)`
-/

namespace A133008.P15331254524626684635
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036863 (A061336 (∑ j ∈ Finset.range (n + 1), f1 j) + A000005 (n + 1) + 1).toNat

end

end A133008.P15331254524626684635

namespace A133008

/-- `A036863(A061336(∑[n])+A000005(n+1)+1)` -/
def P15331254524626684635.Spec : Prop :=
  ∀ n, P15331254524626684635.a n = A133008 (n + 1)

end A133008

/-! ## A133008.P7207609761003957393

`val(A178012(∏{e}[n+1, #+1]), 4)`
-/

namespace A133008.P7207609761003957393
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A178012 (∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1))).toNat 4

end

end A133008.P7207609761003957393

namespace A133008

/-- `val(A178012(∏{e}[n+1, #+1]), 4)` -/
def P7207609761003957393.Spec : Prop :=
  ∀ n, (P7207609761003957393.a n : ℤ) = A133008 (n + 1)

end A133008

/-! ## A133008.P17546848740536415072

`A328311(A100587(1+n)+6)`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A133008

/-- `A328311(A100587(1+n)+6)` -/
def P17546848740536415072.Spec : Prop :=
  ∀ n, P17546848740536415072.a n = A133008 (n + 1)

theorem P17546848740536415072.correct : P17546848740536415072.Spec := by
  intro n
  simp only [A133008, Nat.add_sub_cancel]

end A133008

/-! ## A133008.P9447650500370796167

`A340691(A001694(∏{e}[n+1, #+1]))`
-/

namespace A133008.P9447650500370796167
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340691 (A001694 (∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1))).toNat

end

end A133008.P9447650500370796167

namespace A133008

/-- `A340691(A001694(∏{e}[n+1, #+1]))` -/
def P9447650500370796167.Spec : Prop :=
  ∀ n, P9447650500370796167.a n = A133008 (n + 1)

end A133008

/-! ## A133008.P7341712488853789524

`floor(A244231(A000005(n+1)²²)/3)`
-/

namespace A133008.P7341712488853789524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A244231 ((A000005 (n + 1) ^ 2) ^ 2).toNat : ℚ) / 3⌋

end

end A133008.P7341712488853789524

namespace A133008

/-- `floor(A244231(A000005(n+1)²²)/3)` -/
def P7341712488853789524.Spec : Prop :=
  ∀ n, P7341712488853789524.a n = A133008 (n + 1)

end A133008

/-! ## A133008.P5310926013616632473

`A213725(A002264(2^∏{e}[n+1, #+1]+1))`
-/

namespace A133008.P5310926013616632473
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213725 (A002264 (2 ^ (∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1)) + 1)).toNat

end

end A133008.P5310926013616632473

namespace A133008

/-- `A213725(A002264(2^∏{e}[n+1, #+1]+1))` -/
def P5310926013616632473.Spec : Prop :=
  ∀ n, P5310926013616632473.a n = A133008 (n + 1)

end A133008

/-! ## A133008.P8668658807486897077

`A060953(A001037(A000005(n+1)))`
-/

namespace A133008.P8668658807486897077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060953 (A001037 (A000005 (n + 1)).toNat).toNat

end

end A133008.P8668658807486897077

namespace A133008

/-- `A060953(A001037(A000005(n+1)))` -/
def P8668658807486897077.Spec : Prop :=
  ∀ n, P8668658807486897077.a n = A133008 (n + 1)

end A133008

/-! ## A133008.P1233140604801093467

`A124010(A007318(A070824(n+1)²))`
-/

namespace A133008.P1233140604801093467
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124010 (A007318 (A070824 (n + 1) ^ 2).toNat).toNat

end

end A133008.P1233140604801093467

namespace A133008

/-- `A124010(A007318(A070824(n+1)²))` -/
def P1233140604801093467.Spec : Prop :=
  ∀ n, P1233140604801093467.a n = A133008 (n + 1)

end A133008

/-! ## A133008.P8233678762703213814

`A055679(A244231(A000005(n+1)²²))`
-/

namespace A133008.P8233678762703213814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055679 (A244231 ((A000005 (n + 1) ^ 2) ^ 2).toNat).toNat

end

end A133008.P8233678762703213814

namespace A133008

/-- `A055679(A244231(A000005(n+1)²²))` -/
def P8233678762703213814.Spec : Prop :=
  ∀ n, P8233678762703213814.a n = A133008 (n + 1)

end A133008

/-! ## A133008.P212965044586068071

`A001222(A001222(A261045(A000005(n+1)+1)+2))`
-/

namespace A133008.P212965044586068071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A001222 (A261045 (A000005 (n + 1) + 1).toNat + 2).toNat).toNat

end

end A133008.P212965044586068071

namespace A133008

/-- `A001222(A001222(A261045(A000005(n+1)+1)+2))` -/
def P212965044586068071.Spec : Prop :=
  ∀ n, P212965044586068071.a n = A133008 (n + 1)

end A133008

/-! ## A133008.P2267621439205014392

`A296239(A000005(n+1)%A337230(n+1))`
-/

namespace A133008.P2267621439205014392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296239 (Int.tmod (A000005 (n + 1)) (A337230 (n + 1))).toNat

end

end A133008.P2267621439205014392

namespace A133008

/-- `A296239(A000005(n+1)%A337230(n+1))` -/
def P2267621439205014392.Spec : Prop :=
  ∀ n, P2267621439205014392.a n = A133008 (n + 1)

end A133008

/-!
# A133009: One defining property of the sequences {A, B} = {A000069, A001969} is that they are the unique pair of sets complementary with respect to the nonnegative integers such that q(n) = |{x : x, y in A, x < y, x + y = n}| = |{x : x, y in B, x < y, x + y = n}| for all n >= 0. The present sequence gives the values of q(n).

The programs for A133009, the canonical program `A133009.P6718915464706222468` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A133009 has offset 0).

The definition of A133009 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A133009.P6718915464706222468

`floor(A108804(n)/2)`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A133009

/-- `floor(A108804(n)/2)` -/
def P6718915464706222468.Spec : Prop :=
  ∀ n, P6718915464706222468.a n = A133009 n

theorem P6718915464706222468.correct : P6718915464706222468.Spec := by
  intro n
  simp only [A133009]

end A133009

/-! ## A133009.P11641622166399050254

`floor(A247303(n)/2)`
-/

namespace A133009.P11641622166399050254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A247303 n : ℚ) / 2⌋

end

end A133009.P11641622166399050254

namespace A133009

/-- `floor(A247303(n)/2)` -/
def P11641622166399050254.Spec : Prop :=
  ∀ n, P11641622166399050254.a n = A133009 n

end A133009

/-! ## A133009.P10839287909779776161

`A004526(A108804(n))`
-/

namespace A133009.P10839287909779776161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A108804 n).toNat

end

end A133009.P10839287909779776161

namespace A133009

/-- `A004526(A108804(n))` -/
def P10839287909779776161.Spec : Prop :=
  ∀ n, P10839287909779776161.a n = A133009 n

end A133009

/-! ## A133009.P17882446781945171228

`A002265(2*A108804(n))`
-/

namespace A133009.P17882446781945171228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 (2 * A108804 n).toNat

end

end A133009.P17882446781945171228

namespace A133009

/-- `A002265(2*A108804(n))` -/
def P17882446781945171228.Spec : Prop :=
  ∀ n, P17882446781945171228.a n = A133009 n

end A133009

/-! ## A133009.P7224111249621360611

`A110654(A247303(n)+1)-1`
-/

namespace A133009.P7224111249621360611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (A247303 n + 1).toNat - 1

end

end A133009.P7224111249621360611

namespace A133009

/-- `A110654(A247303(n)+1)-1` -/
def P7224111249621360611.Spec : Prop :=
  ∀ n, P7224111249621360611.a n = A133009 n

end A133009

/-! ## A133009.P11140241029162121305

`A080513(A247303(n)+1)-2`
-/

namespace A133009.P11140241029162121305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080513 (A247303 n + 1).toNat - 2

end

end A133009.P11140241029162121305

namespace A133009

/-- `A080513(A247303(n)+1)-2` -/
def P11140241029162121305.Spec : Prop :=
  ∀ n, P11140241029162121305.a n = A133009 n

end A133009

/-! ## A133009.P6010415042944071318

`(A108804(n)-A254379(n))/2`
-/

namespace A133009.P6010415042944071318
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A108804 n - A254379 n : ℚ) / 2

end

end A133009.P6010415042944071318

namespace A133009

/-- `(A108804(n)-A254379(n))/2` -/
def P6010415042944071318.Spec : Prop :=
  ∀ n, P6010415042944071318.a n = (A133009 n : ℚ)

end A133009

/-!
# A133010: Characteristic function of the Riemann zeta function: If n is a nearest integer to imaginary part of zero, then a(n)=1 else a(n)=0.

The programs for A133010, there is no canonical definition to state claims against.
-/

/-! ## A133010.P14304348978120862663

`1-A133011(n+1)`
-/

namespace A133010.P14304348978120862663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A133011 (n + 1)

end

end A133010.P14304348978120862663

/-! ## A133010.P5325848930909603214

`Δ[fp[A002410(n+1)]]`
-/

namespace A133010.P5325848930909603214
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002410 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A133010.P5325848930909603214

/-! ## A133010.P2427928531304053678

`char[∑[A162774(1+n)]-1]`
-/

namespace A133010.P2427928531304053678
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162774 (1 + n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A133010.P2427928531304053678

/-! ## A133010.P14758720028366294484

`char[comp[A122526(n+1)-1]]`
-/

namespace A133010.P14758720028366294484
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122526 (n + 1) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A133010.P14758720028366294484

/-! ## A133010.P8236296536501686549

`1-char[A122526(1+n)-1]`
-/

namespace A133010.P8236296536501686549
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122526 (1 + n) - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A133010.P8236296536501686549

/-! ## A133010.P1263302351009076402

`and(1, A133011(char[2]+1+n)+1)`
-/

namespace A133010.P1263302351009076402
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A133011 ((if ∃ j, f1 j = n then 1 else 0) + 1 + n) + 1)

end

end A133010.P1263302351009076402

/-!
# A133011: Characteristic function of the Riemann zeta function: If n is a nearest integer to imaginary part of zero, then a(n)=0 else a(n)=1.

The programs for A133011, there is no canonical definition to state claims against.
-/

/-! ## A133011.P12919764669642038070

`1-A133010(1+n)`
-/

namespace A133011.P12919764669642038070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A133010 (1 + n)

end

end A133011.P12919764669642038070

/-! ## A133011.P1332060231105700890

`xor(1, A133010(n+1))`
-/

namespace A133011.P1332060231105700890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A133010 (n + 1))

end

end A133011.P1332060231105700890

/-! ## A133011.P3274105140999039401

`Δ[fp[A122526(n+1)]]`
-/

namespace A133011.P3274105140999039401
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122526 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A133011.P3274105140999039401

/-! ## A133011.P14404185310443380523

`char[A122526(1+n)-1]`
-/

namespace A133011.P14404185310443380523
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122526 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A133011.P14404185310443380523

/-! ## A133011.P11178982612288887018

`char[comp[A002410(n+1)-1]]`
-/

namespace A133011.P11178982612288887018
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002410 (n + 1) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A133011.P11178982612288887018

/-! ## A133011.P7722630236197618851

`1-char[A002410(1+n)-1]`
-/

namespace A133011.P7722630236197618851
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002410 (1 + n) - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A133011.P7722630236197618851

/-! ## A133011.P3410149260586826879

`char[comp[∑[A162774(n+1)]-1]]`
-/

namespace A133011.P3410149260586826879
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162774 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A133011.P3410149260586826879

/-! ## A133011.P3465447097011687159

`1-char[∑[A162774(1+n)]-1]`
-/

namespace A133011.P3465447097011687159
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162774 (1 + n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A133011.P3465447097011687159

/-! ## A133011.P5800501551056134528

`A000007(n*A133010(n+1))`
-/

namespace A133011.P5800501551056134528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 ((n : ℤ) * A133010 (n + 1)).toNat

end

end A133011.P5800501551056134528

/-! ## A133011.P4337861352688735429

`A130706(n*A133010(n+1))`
-/

namespace A133011.P4337861352688735429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130706 ((n : ℤ) * A133010 (n + 1)).toNat

end

end A133011.P4337861352688735429

/-!
# A133012: Even imperfect numbers.

The programs for A133012, there is no canonical definition to state claims against.
-/

/-! ## A133012.P6559525356684625706

`2*comp[n*round(exp(n))]`
-/

namespace A133012.P6559525356684625706
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * SequenceMachineLib.roundAway (Real.exp (n : ℝ))

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A133012.P6559525356684625706

/-! ## A133012.P12216778466550848772

`comp[a(n-1)+2]` with `a(0)=6, a(1)=28, a(2)=0, a(3)=1`
-/

namespace A133012.P12216778466550848772
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [6, 28, 0, 1] fun n f1 =>
  f1 (n - 1) + 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A133012.P12216778466550848772

/-! ## A133012.P10580211465726140762

`comp[xor(1, -a(n-1))]` with `a(0)=6, a(1)=28, a(2)=0`
-/

namespace A133012.P10580211465726140762
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [6, 28, 0] fun n f1 =>
  Int.xor 1 (-f1 (n - 1))

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A133012.P10580211465726140762

/-! ## A133012.P6462300256339894059

`or(1, comp[∑[2^n]]+n)+1`
-/

namespace A133012.P6462300256339894059
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + n) + 1

end

end A133012.P6462300256339894059

/-! ## A133012.P18021823374956776358

`∩[2*n, comp[C(2*n, n+2)]]`
-/

namespace A133012.P18021823374956776358
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 * n) (n + 2)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ x) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = x) n

end

end A133012.P18021823374956776358

/-! ## A133012.P13827947994802663952

`comp[gcd(2, n)*∑[2^n]]+n+2`
-/

namespace A133012.P13827947994802663952
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 2 n * (∑ j ∈ Finset.range (n + 1), f2 j)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + (n + 2)

end

end A133012.P13827947994802663952

/-! ## A133012.P2545559020722385050

`fp[(n+3)*a(n-2)]+2*n+1` with `a(0)=0, a(1)=2`
-/

namespace A133012.P2545559020722385050
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 2] fun n f1 =>
  (n + 3) * f1 (n - 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0 + (2 * n + 1)

end

end A133012.P2545559020722385050

/-! ## A133012.P2610185109491915393

`∩[2*n, A054027(n+1)]`
-/

namespace A133012.P2610185109491915393
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054027 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A133012.P2610185109491915393

/-! ## A133012.P7697511947420050310

`∩[2*n, A080907(n+1)]`
-/

namespace A133012.P7697511947420050310
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080907 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A133012.P7697511947420050310

/-! ## A133012.P11783226704478611655

`2*comp[A000045(or(3, n))]+2`
-/

namespace A133012.P11783226704478611655
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (Nat.lor 3 n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 2

end

end A133012.P11783226704478611655

/-!
# A133017: Decimal expansion of the constant formed by concatenating the imperfect numbers.

The programs for A133017, there is no canonical definition to state claims against.
-/

/-! ## A133017.P16404887048579318549

`A007376(n+2)-A329679(A327781(n))`
-/

namespace A133017.P16404887048579318549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007376 (n + 2) - A329679 (A327781 n).toNat

end

end A133017.P16404887048579318549

/-! ## A133017.P2367569689465924357

`A007376(A331162(2*n+1)-n)`
-/

namespace A133017.P2367569689465924357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007376 (A331162 (2 * n + 1) - (n : ℤ)).toNat

end

end A133017.P2367569689465924357

/-! ## A133017.P14929353472693843025

`A033307(A331162(2*n+1)-(n+1))`
-/

namespace A133017.P14929353472693843025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033307 (A331162 (2 * n + 1) - (n + 1 : ℤ)).toNat

end

end A133017.P14929353472693843025

/-! ## A133017.P761175002148696146

`A007376(n+2)-A010056(A000041(n))`
-/

namespace A133017.P761175002148696146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007376 (n + 2) - A010056 (A000041 n).toNat

end

end A133017.P761175002148696146

/-!
# A133018: Partition number of n, raised to power n.

The programs for A133018, there is no canonical definition to state claims against.
-/

/-! ## A133018.P10185513125837167311

`A000041(n)^n`
-/

namespace A133018.P10185513125837167311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n ^ n

end

end A133018.P10185513125837167311

/-! ## A133018.P13648367850682224292

`A213598(n)^n`
-/

namespace A133018.P13648367850682224292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213598 n ^ n

end

end A133018.P13648367850682224292

/-! ## A133018.P8632617909730562718

`A330643(n)^n`
-/

namespace A133018.P8632617909730562718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330643 n ^ n

end

end A133018.P8632617909730562718

/-! ## A133018.P11872999743852007559

`sqrt(A001255(n))^n`
-/

namespace A133018.P11872999743852007559
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A001255 n : ℝ) ^ n

end

end A133018.P11872999743852007559

/-! ## A133018.P2251219806850285406

`∑[A002865(n)]^n`
-/

namespace A133018.P2251219806850285406
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002865 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ n

end

end A133018.P2251219806850285406

/-!
# A133019: Product of n-th prime and n-th prime written backwards.

The programs for A133019, there is no canonical definition to state claims against.
-/

/-! ## A133019.P11892490503690496060

`A000040(n+1)*A004087(n+1)`
-/

namespace A133019.P11892490503690496060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) * A004087 (n + 1)

end

end A133019.P11892490503690496060

/-! ## A133019.P14470086317874419122

`Δ[A007504(n)]*A004087(n+1)`
-/

namespace A133019.P14470086317874419122
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A004087 (n + 1)

end

end A133019.P14470086317874419122

/-! ## A133019.P18135099215301565541

`abs(Δ[A008348(n)]*A004087(n+1))`
-/

namespace A133019.P18135099215301565541
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008348 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(f1 (n + 1) - f1 n) * A004087 (n + 1)|

end

end A133019.P18135099215301565541

/-! ## A133019.P12012570856704388917

`sqrt(A001248(n+1))*A004087(n+1)`
-/

namespace A133019.P12012570856704388917
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A001248 (n + 1) : ℝ) * (A004087 (n + 1) : ℝ)

end

end A133019.P12012570856704388917

/-! ## A133019.P6958241800664811653

`∑[A054541(n+1)]*A004087(n+1)`
-/

namespace A133019.P6958241800664811653
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054541 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A004087 (n + 1)

end

end A133019.P6958241800664811653

/-! ## A133019.P16536774308148750996

`(A006093(n+1)+1)*A004087(n+1)`
-/

namespace A133019.P16536774308148750996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A006093 (n + 1) + 1) * A004087 (n + 1)

end

end A133019.P16536774308148750996

/-! ## A133019.P11187255841640080637

`(A040976(n+1)+2)*A004087(n+1)`
-/

namespace A133019.P11187255841640080637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A040976 (n + 1) + 2) * A004087 (n + 1)

end

end A133019.P11187255841640080637

/-! ## A133019.P5514124293795139959

`(A007504(n+1)-A007504(n))*A004087(n+1)`
-/

namespace A133019.P5514124293795139959
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A007504 (n + 1) - A007504 n) * A004087 (n + 1)

end

end A133019.P5514124293795139959

/-! ## A133019.P5242987841216626152

`(A061227(n)-A000040(n+1))*A000040(n+1)`
-/

namespace A133019.P5242987841216626152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A061227 n - A000040 (n + 1)) * A000040 (n + 1)

end

end A133019.P5242987841216626152

/-! ## A133019.P14627661099043532593

`(A061227(n)-A004087(n+1))*A004087(n+1)`
-/

namespace A133019.P14627661099043532593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A061227 n - A004087 (n + 1)) * A004087 (n + 1)

end

end A133019.P14627661099043532593

/-! ## A133019.P3706008407489646296

`(A068396(n+1)+A004087(n+1))*A004087(n+1)`
-/

namespace A133019.P3706008407489646296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A068396 (n + 1) + A004087 (n + 1)) * A004087 (n + 1)

end

end A133019.P3706008407489646296

/-! ## A133019.P9335572098482595704

`(A000040(n+1)-A068396(n+1))*A000040(n+1)`
-/

namespace A133019.P9335572098482595704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000040 (n + 1) - A068396 (n + 1)) * A000040 (n + 1)

end

end A133019.P9335572098482595704

/-! ## A133019.P5901912497098801900

`A004087(n+1)*A008578(n+2)`
-/

namespace A133019.P5901912497098801900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004087 (n + 1) * A008578 (n + 2)

end

end A133019.P5901912497098801900

/-! ## A133019.P17144861296518429032

`∏{d}[A000040(n+1), #*A004086(#)]`
-/

namespace A133019.P17144861296518429032
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n).natAbs, (d : ℤ) * A004086 d

end

end A133019.P17144861296518429032

/-! ## A133019.P5559551567506263004

`A000040(n+1)*A004086(Δ[A007504(n)])`
-/

namespace A133019.P5559551567506263004
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) * A004086 (f1 (n + 1) - f1 n).toNat

end

end A133019.P5559551567506263004

/-! ## A133019.P14644757296781473801

`A004086(A182986(n+2))*A182986(n+2)`
-/

namespace A133019.P14644757296781473801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004086 (A182986 (n + 2)).toNat * A182986 (n + 2)

end

end A133019.P14644757296781473801

/-! ## A133019.P9405751512990293071

`record[A006530(n+2)]*A004086(A000040(n+1))`
-/

namespace A133019.P9405751512990293071
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) * A004086 (A000040 (n + 1)).toNat

end

end A133019.P9405751512990293071

/-! ## A133019.P14492364920556869998

`A000040(n+1)*A004086(A006093(n+1)+1)`
-/

namespace A133019.P14492364920556869998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) * A004086 (A006093 (n + 1) + 1).toNat

end

end A133019.P14492364920556869998

/-! ## A133019.P8752488702395274536

`(A040976(n+1)+2)*A004086(record[A020639(n+2)])`
-/

namespace A133019.P8752488702395274536
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A040976 (n + 1) + 2) * A004086 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A133019.P8752488702395274536

/-! ## A133019.P16040509109267965615

`record[A051698(n)]*A004087(n+1)`
-/

namespace A133019.P16040509109267965615
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051698 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) * A004087 (n + 1)

end

end A133019.P16040509109267965615

/-!
# A133020: Divisors of 10000.

The programs for A133020, there is no canonical definition to state claims against.
-/

/-! ## A133020.P5971059009630613558

`∩[A003592(n+1), A067937(n+1)]`
-/

namespace A133020.P5971059009630613558
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003592 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067937 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A133020.P5971059009630613558

/-! ## A133020.P13115502560383211108

`∩[A051037(n+1), A067937(n+1)]`
-/

namespace A133020.P13115502560383211108
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051037 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067937 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A133020.P13115502560383211108

/-! ## A133020.P663243752854369621

`∩[A067937(n+1), A067938(n+1)]`
-/

namespace A133020.P663243752854369621
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067937 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067938 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A133020.P663243752854369621

/-! ## A133020.P1323386996164078732

`∩[A067937(n+1), A070023(n+1)]`
-/

namespace A133020.P1323386996164078732
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067937 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070023 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A133020.P1323386996164078732

/-! ## A133020.P5170978317088768459

`∩[A067937(n+1), A159765(n+1)]`
-/

namespace A133020.P5170978317088768459
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067937 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159765 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A133020.P5170978317088768459

/-!
# A133021: Irregular triangle read by rows: row n lists divisors of n-th Fibonacci number A000045(n).

The programs for A133021, there is no canonical definition to state claims against.
-/

/-! ## A133021.P1232396176092977433

`A242944(2*n+3)%A219773(n+1)`
-/

namespace A133021.P1232396176092977433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A242944 (2 * n + 3)) (A219773 (n + 1))

end

end A133021.P1232396176092977433

/-! ## A133021.P707198274161273158

`A266285(gcd(A056023(n+1), A264693(n+1)))`
-/

namespace A133021.P707198274161273158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266285 (Int.gcd (A056023 (n + 1)) (A264693 (n + 1)))

end

end A133021.P707198274161273158

/-! ## A133021.P10316288453618151266

`gcd(A066194(A301700(n+1)), A244447(n+1))`
-/

namespace A133021.P10316288453618151266
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A066194 (A301700 (n + 1)).toNat) (A244447 (n + 1))

end

end A133021.P10316288453618151266

/-! ## A133021.P4041133353834928671

`A198380(A070032(3*n+5)^A000607(n))`
-/

namespace A133021.P4041133353834928671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198380 (SequenceMachineLib.roundAway ((A070032 (3 * n + 5) : ℚ) ^ (A000607 n : ℤ))).toNat

end

end A133021.P4041133353834928671

/-! ## A133021.P7999636840030887130

`gcd(∑[A018625(n+1)], A279312(n))`
-/

namespace A133021.P7999636840030887130
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018625 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (∑ j ∈ Finset.range (n + 1), f1 j) (A279312 n)

end

end A133021.P7999636840030887130

/-!
# A133022: Product of n-th Fibonacci number and n-th Fibonacci number written backwards.

The programs for A133022, there is no canonical definition to state claims against.
-/

/-! ## A133022.P10302984826243818934

`A000045(n)*A004091(n)`
-/

namespace A133022.P10302984826243818934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n * A004091 n

end

end A133022.P10302984826243818934

/-! ## A133022.P5850082656006528892

`abs(A004091(n)*A236191(n))`
-/

namespace A133022.P5850082656006528892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A004091 n * A236191 n|

end

end A133022.P5850082656006528892

/-! ## A133022.P3814550027082402697

`sqrt(A007598(n))*A004091(n)`
-/

namespace A133022.P3814550027082402697
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A007598 n : ℝ) * (A004091 n : ℝ)

end

end A133022.P3814550027082402697

/-! ## A133022.P8840031198751991189

`A004091(n)*A212804(n+1)`
-/

namespace A133022.P8840031198751991189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004091 n * A212804 (n + 1)

end

end A133022.P8840031198751991189

/-! ## A133022.P2919705738251759360

`A004091(n)*A324969(n+1)`
-/

namespace A133022.P2919705738251759360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004091 n * A324969 (n + 1)

end

end A133022.P2919705738251759360

/-! ## A133022.P14515326209099854021

`A004091(n)*A053602(2*n)`
-/

namespace A133022.P14515326209099854021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004091 n * A053602 (2 * n)

end

end A133022.P14515326209099854021

/-! ## A133022.P10100987676838118759

`A004091(n)*A103609(2*n)`
-/

namespace A133022.P10100987676838118759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004091 n * A103609 (2 * n)

end

end A133022.P10100987676838118759

/-! ## A133022.P3378096926518916541

`Δ[A000071(n+1)]*A004091(n)`
-/

namespace A133022.P3378096926518916541
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000071 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A004091 n

end

end A133022.P3378096926518916541

/-! ## A133022.P12121609005168961310

`A004091(n)*A039913(A000217(n))`
-/

namespace A133022.P12121609005168961310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004091 n * A039913 (A000217 n).toNat

end

end A133022.P12121609005168961310

/-! ## A133022.P14397897330897740564

`A004091(n)*A039913(A000096(n)-n)`
-/

namespace A133022.P14397897330897740564
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004091 n * A039913 (A000096 n - (n : ℤ)).toNat

end

end A133022.P14397897330897740564

/-! ## A133022.P10133731220985725870

`A004091(n)*A039913(A000096(n))`
-/

namespace A133022.P10133731220985725870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004091 n * A039913 (A000096 n).toNat

end

end A133022.P10133731220985725870

/-!
# A133023: Divisors of 2001.

The programs for A133023, there is no canonical definition to state claims against.
-/

/-! ## A133023.P5013267439983856371

`A003961(A018696(n+1))`
-/

namespace A133023.P5013267439983856371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003961 (A018696 (n + 1)).toNat

end

end A133023.P5013267439983856371

/-! ## A133023.P1481862585763040678

`record[gcd(A000125(n), A125169(n))]`
-/

namespace A133023.P1481862585763040678
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000125 n) (A125169 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A133023.P1481862585763040678

/-! ## A133023.P9614479071340509108

`∏{p}[A018569(n+1), A060863(#)]`
-/

namespace A133023.P9614479071340509108
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018569 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A060863 p

end

end A133023.P9614479071340509108

/-! ## A133023.P8399917942455980423

`∏{p}[A018696(n+1), A250469(#)]`
-/

namespace A133023.P8399917942455980423
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018696 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A250469 p

end

end A133023.P8399917942455980423

/-!
# A133024: Divisors of 8128, the 4th perfect number.

The programs for A133024, there is no canonical definition to state claims against.
-/

/-! ## A133024.P14585669110119537339

`ceil(2^(n-1/88))`
-/

namespace A133024.P14585669110119537339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(2 : ℝ) ^ ((n : ℚ) - (1 : ℚ) / 88 : ℝ)⌉

end

end A133024.P14585669110119537339

/-! ## A133024.P15023611539371735478

`2*a(n-1)-char[7]` with `a(0)=1`
-/

namespace A133024.P15023611539371735478
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * a (n - 1) - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A133024.P15023611539371735478

/-! ## A133024.P15399926447501604237

`ogf((1-x^7)/(1-2x))`
-/

namespace A133024.P15399926447501604237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 0, 0, 0, 0, 0, -1] [1, -2] n

end

end A133024.P15399926447501604237

/-! ## A133024.P16530362063157321801

`Δ[2*a(n-1)-floor(n/8)]` with `a(0)=1`
-/

namespace A133024.P16530362063157321801
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  2 * f1 (n - 1) - ⌊(n : ℚ) / 8⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A133024.P16530362063157321801

/-! ## A133024.P5054797159093096449

`a(n-1)+a(n-1)-char[7]` with `a(0)=1`
-/

namespace A133024.P5054797159093096449
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (a (n - 1) - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ))

end

end A133024.P5054797159093096449

/-!
# A133025: Divisors of 33550336, the 5th perfect number.

The programs for A133025, there is no canonical definition to state claims against.
-/

/-! ## A133025.P18005187745352968366

`2*a(n-1)-char[13]` with `a(0)=1`
-/

namespace A133025.P18005187745352968366
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  13

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * a (n - 1) - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A133025.P18005187745352968366

/-! ## A133025.P13535494233146016649

`a(n-1)+a(n-1)-char[13]` with `a(0)=1`
-/

namespace A133025.P13535494233146016649
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  13

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (a (n - 1) - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ))

end

end A133025.P13535494233146016649

/-! ## A133025.P11875088942424098238

`a(n-1)-(char[13]-a(n-1))` with `a(0)=1`
-/

namespace A133025.P11875088942424098238
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  13

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) - (((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) - a (n - 1))

end

end A133025.P11875088942424098238

/-! ## A133025.P15061452024880373444

`abs(2*a(n-1)-val(n+1, 14))` with `a(0)=1`
-/

namespace A133025.P15061452024880373444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  |2 * a (n - 1) - (SequenceMachineLib.valuation (n + 1) 14 : ℤ)|

end

end A133025.P15061452024880373444

/-! ## A133025.P11090779430200768324

`ceil(2*a(n-1)-val(n+13, 13))` with `a(0)=1`

`ceil` is left out, it is the identity on integers.
-/

namespace A133025.P11090779430200768324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * a (n - 1) - (SequenceMachineLib.valuation (n + 13) 13 : ℤ)

end

end A133025.P11090779430200768324

/-!
# A133027: Divisors of 1701.

The programs for A133027, there is no canonical definition to state claims against.
-/

/-! ## A133027.P1696927462672483382

`record[a(floor((n+1)/4))*a(n-2)]` with `a(0)=1, a(1)=1, a(2)=1, a(3)=3, a(4)=1, a(5)=3, a(6)=7`
-/

namespace A133027.P1696927462672483382
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1, 3, 1, 3, 7] fun n f1 =>
  f1 ⌊(n + 1 : ℚ) / 4⌋.toNat * f1 (n - 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A133027.P1696927462672483382

/-! ## A133027.P10250191563818337429

`a(n-2)*a(A067032(n))` with `a(0)=1, a(1)=3, a(2)=7`
-/

namespace A133027.P10250191563818337429
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3, 7] fun n a =>
  a (n - 2) * a (A067032 n).toNat

end

end A133027.P10250191563818337429

/-! ## A133027.P14061833731654729258

`a(n-2)*a(2-A228710(n))` with `a(0)=1, a(1)=3, a(2)=7`
-/

namespace A133027.P14061833731654729258
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3, 7] fun n a =>
  a (n - 2) * a (2 - A228710 n).toNat

end

end A133027.P14061833731654729258

/-! ## A133027.P1432384211835522315

`a(Δ[A051038(n+1)])*a(n-2)` with `a(0)=1, a(1)=3, a(2)=7`
-/

namespace A133027.P1432384211835522315
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051038 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3, 7] fun n a =>
  a (f1 (n + 1) - f1 n).toNat * a (n - 2)

end

end A133027.P1432384211835522315

/-!
# A133028: Even perfect numbers divided by 2.

The programs for A133028, there is no canonical definition to state claims against.
-/

/-! ## A133028.P15252164345741437119

`A000396(n+1)/2`
-/

namespace A133028.P15252164345741437119
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000396 (n + 1) : ℚ) / 2

end

end A133028.P15252164345741437119

/-! ## A133028.P11868453791732851822

`2^(A000043(n+1)-2)*A000668(n+1)`
-/

namespace A133028.P11868453791732851822
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A000043 (n + 1) - 2 : ℤ) * (A000668 (n + 1) : ℚ)

end

end A133028.P11868453791732851822

/-! ## A133028.P12232731052523232424

`A133067(n+1)+1`
-/

namespace A133028.P12232731052523232424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133067 (n + 1) + 1

end

end A133028.P12232731052523232424

/-! ## A133028.P17035876498323999691

`A139256(n+1)/4`
-/

namespace A133028.P17035876498323999691
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A139256 (n + 1) : ℚ) / 4

end

end A133028.P17035876498323999691

/-! ## A133028.P9739919251678079344

`A065125(n+2)/4`
-/

namespace A133028.P9739919251678079344
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A065125 (n + 2) : ℚ) / 4

end

end A133028.P9739919251678079344

/-!
# A133029: Divisors of 1729, the 2nd taxicab number (also called the Hardy-Ramanujan number).

The programs for A133029, there is no canonical definition to state claims against.
-/

/-! ## A133029.P17099186923274615570

`record[gcd(C(C(abs(1-n), 2), 3), 6*n+1)]`
-/

namespace A133029.P17099186923274615570
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd (Nat.choose (Nat.choose |1 - (n : ℤ)|.toNat 2) 3) (6 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A133029.P17099186923274615570

/-! ## A133029.P6614110837867415126

`∏{p}[A018730(n+1), #+2]`
-/

namespace A133029.P6614110837867415126
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018730 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (p + 2)

end

end A133029.P6614110837867415126

/-! ## A133029.P780240165424760011

`A062380(A057743(n))`
-/

namespace A133029.P780240165424760011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062380 (A057743 n).toNat

end

end A133029.P780240165424760011

/-! ## A133029.P12955725705851977034

`A166669(A194360(n))`
-/

namespace A133029.P12955725705851977034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166669 (A194360 n).toNat

end

end A133029.P12955725705851977034

/-!
# A133030: Divisors of 5130.

The programs for A133030, there is no canonical definition to state claims against.
-/

/-! ## A133030.P17295973962918266894

`record[gcd(n+1, A098077(n+10))]`
-/

namespace A133030.P17295973962918266894
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (A098077 (n + 10))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A133030.P17295973962918266894

/-!
# A133031: Triangle read by rows: row n lists divisors of n-th perfect number A000396(n).

The programs for A133031, there is no canonical definition to state claims against.
-/

/-! ## A133031.P14031996155314924145

`A226871((n+5)%A226853(3*n+4)+1)`
-/

namespace A133031.P14031996155314924145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226871 (Int.tmod (n + 5 : ℤ) (A226853 (3 * n + 4)) + 1).toNat

end

end A133031.P14031996155314924145

/-!
# A133032: a(n) = n^p(n), where p(n) is the partition number of n.

The programs for A133032, there is no canonical definition to state claims against.
-/

/-! ## A133032.P1839324961152524295

`n^A000041(n)`
-/

namespace A133032.P1839324961152524295
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) ^ (A000041 n : ℤ)

end

end A133032.P1839324961152524295

/-! ## A133032.P6799356529156681036

`n^A008635(n)`
-/

namespace A133032.P6799356529156681036
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) ^ (A008635 n : ℤ)

end

end A133032.P6799356529156681036

/-! ## A133032.P11105488857728669370

`n^A008641(n)`
-/

namespace A133032.P11105488857728669370
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) ^ (A008641 n : ℤ)

end

end A133032.P11105488857728669370

/-! ## A133032.P7597691936413335609

`n^A092885(n)`
-/

namespace A133032.P7597691936413335609
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) ^ (A092885 n : ℤ)

end

end A133032.P7597691936413335609

/-! ## A133032.P6854303949173036580

`n^A213598(n)`
-/

namespace A133032.P6854303949173036580
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) ^ (A213598 n : ℤ)

end

end A133032.P6854303949173036580

/-!
# A133033: Number of proper divisors of n-th even perfect number.

The programs for A133033, there is no canonical definition to state claims against.
-/

/-! ## A133033.P5288848293623881264

`A061645(n+1)-1`
-/

namespace A133033.P5288848293623881264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061645 (n + 1) - 1

end

end A133033.P5288848293623881264

/-! ## A133033.P16201917617783984929

`2*A090748(n+1)+1`
-/

namespace A133033.P16201917617783984929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A090748 (n + 1) + 1

end

end A133033.P16201917617783984929

/-! ## A133033.P13522272955350121971

`2*A000043(n+1)-1`
-/

namespace A133033.P13522272955350121971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000043 (n + 1) - 1

end

end A133033.P13522272955350121971

/-! ## A133033.P8148236308740753580

`A000043(n+1)+A090748(n+1)`
-/

namespace A133033.P8148236308740753580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000043 (n + 1) + A090748 (n + 1)

end

end A133033.P8148236308740753580

/-! ## A133033.P5098654081016885538

`2*A153798(n+1)+3`
-/

namespace A133033.P5098654081016885538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A153798 (n + 1) + 3

end

end A133033.P5098654081016885538

/-!
# A133034: First differences of Padovan sequence A000931.

The programs for A133034, the canonical program `A133034.P17997943347392917736` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A133034 has offset 0).

The definition of A133034 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A133034.P14097027592331567084

`ogf((-1+2x^2)/(1-x^2-x^3))`
-/

namespace A133034.P14097027592331567084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [-1, 0, 2] [1, 0, -1, -1] n

end

end A133034.P14097027592331567084

namespace A133034

/-- `ogf((-1+2x^2)/(1-x^2-x^3))` -/
def P14097027592331567084.Spec : Prop :=
  ∀ n, P14097027592331567084.a n = A133034 n

/-- Found by the tactic `generating_function`. -/
theorem P14097027592331567084.correct : P14097027592331567084.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A133034, Nat.add_sub_cancel, A133034.P14097027592331567084.a, A133034.P17997943347392917736.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A133034

/-! ## A133034.P17997943347392917736

`a(n-2)+a(n-3)` with `a(0)=-1, a(1)=0, a(2)=1`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A133034

/-- `a(n-2)+a(n-3)` -/
def P17997943347392917736.Spec : Prop :=
  ∀ n, P17997943347392917736.a n = A133034 n

theorem P17997943347392917736.correct : P17997943347392917736.Spec := by
  intro n
  simp only [A133034]

end A133034

/-! ## A133034.P17054821646772890768

`a(n-2)-floor(-a(n-3))` with `a(0)=-1, a(1)=0, a(2)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A133034.P17054821646772890768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [-1, 0, 1] fun n a =>
  a (n - 2) - (-a (n - 3))

end

end A133034.P17054821646772890768

namespace A133034

/-- `a(n-2)-floor(-a(n-3))` -/
def P17054821646772890768.Spec : Prop :=
  ∀ n, P17054821646772890768.a n = A133034 n

/-- Found by the tactic `unfold_ring`. -/
theorem P17054821646772890768.correct : P17054821646772890768.Spec := by
  intro n
  simp only [A133034, Nat.add_sub_cancel, A133034.P17054821646772890768.a, A133034.P17997943347392917736.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A133034

/-! ## A133034.P8319260718084673536

`a(n-2)-ceil(-a(n-3))` with `a(0)=-1, a(1)=0, a(2)=1`

`ceil` is left out, it is the identity on integers.
-/

namespace A133034.P8319260718084673536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [-1, 0, 1] fun n a =>
  a (n - 2) - (-a (n - 3))

end

end A133034.P8319260718084673536

namespace A133034

/-- `a(n-2)-ceil(-a(n-3))` -/
def P8319260718084673536.Spec : Prop :=
  ∀ n, P8319260718084673536.a n = A133034 n

/-- Found by the tactic `unfold_ring`. -/
theorem P8319260718084673536.correct : P8319260718084673536.Spec := by
  intro n
  simp only [A133034, Nat.add_sub_cancel, A133034.P8319260718084673536.a, A133034.P17997943347392917736.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A133034

/-! ## A133034.P11370643482123229465

`a(n-2)-round(-a(n-3))` with `a(0)=-1, a(1)=0, a(2)=1`

`round` is left out, it is the identity on integers.
-/

namespace A133034.P11370643482123229465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [-1, 0, 1] fun n a =>
  a (n - 2) - (-a (n - 3))

end

end A133034.P11370643482123229465

namespace A133034

/-- `a(n-2)-round(-a(n-3))` -/
def P11370643482123229465.Spec : Prop :=
  ∀ n, P11370643482123229465.a n = A133034 n

/-- Found by the tactic `unfold_ring`. -/
theorem P11370643482123229465.correct : P11370643482123229465.Spec := by
  intro n
  simp only [A133034, Nat.add_sub_cancel, A133034.P11370643482123229465.a, A133034.P17997943347392917736.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A133034

/-! ## A133034.P8151124351527149539

`a(n-1)-(a(n-4)-a(n-2))` with `a(0)=-1, a(1)=0, a(2)=1, a(3)=-1`
-/

namespace A133034.P8151124351527149539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [-1, 0, 1, -1] fun n a =>
  a (n - 1) - (a (n - 4) - a (n - 2))

end

end A133034.P8151124351527149539

namespace A133034

/-- `a(n-1)-(a(n-4)-a(n-2))` -/
def P8151124351527149539.Spec : Prop :=
  ∀ n, P8151124351527149539.a n = A133034 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8151124351527149539.correct : P8151124351527149539.Spec := by
  sequence_tactic Tactics.keepers_merged [A133034] [A133034.P8151124351527149539.a, A133034.P17997943347392917736.a] []

end A133034

/-! ## A133034.P9746081011527762920

`A078027((2*n+1)%(n+3))`
-/

namespace A133034.P9746081011527762920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078027 ((2 * n + 1) % (n + 3))

end

end A133034.P9746081011527762920

namespace A133034

/-- `A078027((2*n+1)%(n+3))` -/
def P9746081011527762920.Spec : Prop :=
  ∀ n, P9746081011527762920.a n = A133034 n

end A133034

/-! ## A133034.P1217880101603994775

`A078027(n)-Δ[A078027(n+1)]`
-/

namespace A133034.P1217880101603994775
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078027 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078027 n - (f1 (n + 1) - f1 n)

end

end A133034.P1217880101603994775

namespace A133034

/-- `A078027(n)-Δ[A078027(n+1)]` -/
def P1217880101603994775.Spec : Prop :=
  ∀ n, P1217880101603994775.a n = A133034 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1217880101603994775.correct : P1217880101603994775.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A133034] [A133034.P1217880101603994775.f1, A133034.P1217880101603994775.a, A133034.P17997943347392917736.a] [A078027, A078027.P18304454840992456444.a]

end A133034

/-! ## A133034.P10128242247600194846

`Δ[a(n-2)-(1-a(n-3))]` with `a(0)=2, a(1)=1, a(2)=1`
-/

namespace A133034.P10128242247600194846
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, 1, 1] fun n f1 =>
  f1 (n - 2) - (1 - f1 (n - 3))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A133034.P10128242247600194846

namespace A133034

/-- `Δ[a(n-2)-(1-a(n-3))]` -/
def P10128242247600194846.Spec : Prop :=
  ∀ n, P10128242247600194846.a n = A133034 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10128242247600194846.correct : P10128242247600194846.Spec := by
  sequence_tactic Tactics.keepers_merged [A133034] [A133034.P10128242247600194846.f1, A133034.P10128242247600194846.a, A133034.P17997943347392917736.a] []

end A133034

/-! ## A133034.P16002960024738413919

`Δ[A000931(n)]`
-/

namespace A133034.P16002960024738413919
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000931 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A133034.P16002960024738413919

namespace A133034

/-- `Δ[A000931(n)]` -/
def P16002960024738413919.Spec : Prop :=
  ∀ n, P16002960024738413919.a n = A133034 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16002960024738413919.correct : P16002960024738413919.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A133034] [A133034.P16002960024738413919.f1, A133034.P16002960024738413919.a, A133034.P17997943347392917736.a] [A000931, A000931.P8773435820604439870.a]

end A133034

/-! ## A133034.P6297507531459269404

`Δ[A078027(n+2)]`
-/

namespace A133034.P6297507531459269404
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078027 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A133034.P6297507531459269404

namespace A133034

/-- `Δ[A078027(n+2)]` -/
def P6297507531459269404.Spec : Prop :=
  ∀ n, P6297507531459269404.a n = A133034 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6297507531459269404.correct : P6297507531459269404.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A133034] [A133034.P6297507531459269404.f1, A133034.P6297507531459269404.a, A133034.P17997943347392917736.a] [A078027, A078027.P18304454840992456444.a]

end A133034

/-! ## A133034.P17680271028158147598

`Δ[abs(A124745(n+2))]`
-/

namespace A133034.P17680271028158147598
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A124745 (n + 2)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A133034.P17680271028158147598

namespace A133034

/-- `Δ[abs(A124745(n+2))]` -/
def P17680271028158147598.Spec : Prop :=
  ∀ n, P17680271028158147598.a n = A133034 n

end A133034

/-! ## A133034.P13328482148399016631

`A000931(n+1)-A000931(n)`
-/

namespace A133034.P13328482148399016631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000931 (n + 1) - A000931 n

end

end A133034.P13328482148399016631

namespace A133034

/-- `A000931(n+1)-A000931(n)` -/
def P13328482148399016631.Spec : Prop :=
  ∀ n, P13328482148399016631.a n = A133034 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13328482148399016631.correct : P13328482148399016631.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A133034] [A133034.P13328482148399016631.a, A133034.P17997943347392917736.a] [A000931, A000931.P8773435820604439870.a]

end A133034

/-! ## A133034.P5628141340383460898

`A078027(n+3)-A078027(n+2)`
-/

namespace A133034.P5628141340383460898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078027 (n + 3) - A078027 (n + 2)

end

end A133034.P5628141340383460898

namespace A133034

/-- `A078027(n+3)-A078027(n+2)` -/
def P5628141340383460898.Spec : Prop :=
  ∀ n, P5628141340383460898.a n = A133034 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5628141340383460898.correct : P5628141340383460898.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A133034] [A133034.P5628141340383460898.a, A133034.P17997943347392917736.a] [A078027, A078027.P18304454840992456444.a]

end A133034

/-! ## A133034.P11430094522750304426

`Δ[A017899(n+2)-Δ[A017899(n)]]`
-/

namespace A133034.P11430094522750304426
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017899 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017899 (n + 2) - (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A133034.P11430094522750304426

namespace A133034

/-- `Δ[A017899(n+2)-Δ[A017899(n)]]` -/
def P11430094522750304426.Spec : Prop :=
  ∀ n, P11430094522750304426.a n = A133034 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11430094522750304426.correct : P11430094522750304426.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A133034] [A133034.P11430094522750304426.f2, A133034.P11430094522750304426.f1, A133034.P11430094522750304426.a, A133034.P17997943347392917736.a] [A017899, A017899.P4348638543490423512.a]

end A133034

/-! ## A133034.P8294187832275614999

`A182097(n)-A291289(n)`
-/

namespace A133034.P8294187832275614999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182097 n - A291289 n

end

end A133034.P8294187832275614999

namespace A133034

/-- `A182097(n)-A291289(n)` -/
def P8294187832275614999.Spec : Prop :=
  ∀ n, P8294187832275614999.a n = A133034 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8294187832275614999.correct : P8294187832275614999.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A133034] [A133034.P8294187832275614999.a, A133034.P17997943347392917736.a] [A182097, A182097.P4426029162727447789.a, A291289, A291289.P3621669053393546608.a]

end A133034

/-! ## A133034.P13695129102469840864

`A182097(n)-2*A000931(n)`
-/

namespace A133034.P13695129102469840864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182097 n - 2 * A000931 n

end

end A133034.P13695129102469840864

namespace A133034

/-- `A182097(n)-2*A000931(n)` -/
def P13695129102469840864.Spec : Prop :=
  ∀ n, P13695129102469840864.a n = A133034 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13695129102469840864.correct : P13695129102469840864.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A133034] [A133034.P13695129102469840864.a, A133034.P17997943347392917736.a] [A000931, A000931.P8773435820604439870.a, A182097, A182097.P4426029162727447789.a]

end A133034

/-! ## A133034.P8185955671781758783

`Δ[A291289(n)]/2`
-/

namespace A133034.P8185955671781758783
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291289 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) / 2

end

end A133034.P8185955671781758783

namespace A133034

/-- `Δ[A291289(n)]/2` -/
def P8185955671781758783.Spec : Prop :=
  ∀ n, P8185955671781758783.a n = (A133034 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8185955671781758783.correct : P8185955671781758783.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A133034] [A133034.P8185955671781758783.f1, A133034.P8185955671781758783.a, A133034.P17997943347392917736.a] [A291289, A291289.P3621669053393546608.a]

end A133034

/-! ## A133034.P17425172257389303193

`A134816(n+1)-A276276(n+1)`
-/

namespace A133034.P17425172257389303193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134816 (n + 1) - A276276 (n + 1)

end

end A133034.P17425172257389303193

namespace A133034

/-- `A134816(n+1)-A276276(n+1)` -/
def P17425172257389303193.Spec : Prop :=
  ∀ n, P17425172257389303193.a n = A133034 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17425172257389303193.correct : P17425172257389303193.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A133034] [A133034.P17425172257389303193.a, A133034.P17997943347392917736.a] [A134816, A134816.P8825365697420007670.a, A276276, A276276.P4327462748192803369.a]

end A133034

/-! ## A133034.P3693649725550542309

`Δ[Δ[A052954(n+1)]]`
-/

namespace A133034.P3693649725550542309
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052954 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A133034.P3693649725550542309

namespace A133034

/-- `Δ[Δ[A052954(n+1)]]` -/
def P3693649725550542309.Spec : Prop :=
  ∀ n, P3693649725550542309.a n = A133034 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3693649725550542309.correct : P3693649725550542309.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A133034] [A133034.P3693649725550542309.f2, A133034.P3693649725550542309.f1, A133034.P3693649725550542309.a, A133034.P17997943347392917736.a] [A052954, A052954.P2225336564007639036.a]

end A133034

/-!
# A133035: Divisors of 1810.

The programs for A133035, there is no canonical definition to state claims against.
-/

/-! ## A133035.P14845298170614206656

`∏{p}[A344085(n+1), A005203(#)]`
-/

namespace A133035.P14845298170614206656
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344085 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A005203 p

end

end A133035.P14845298170614206656

/-! ## A133035.P10988382885263802229

`∏{p}[A245479(n+1), A166292(#)]`
-/

namespace A133035.P10988382885263802229
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245479 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A166292 p

end

end A133035.P10988382885263802229

/-! ## A133035.P12916669891081728468

`record[gcd(A004068(3*(n+1)), A135042(n))]`
-/

namespace A133035.P12916669891081728468
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A004068 (3 * (n + 1))) (A135042 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A133035.P12916669891081728468

/-! ## A133035.P14583514015761523658

`record[gcd(A005893(n+1), A005919(3*n+1))]`
-/

namespace A133035.P14583514015761523658
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A005893 (n + 1)) (A005919 (3 * n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A133035.P14583514015761523658

/-!
# A133036: Divisors of 1816.

The programs for A133036, there is no canonical definition to state claims against.
-/

/-! ## A133036.P2210177532833027509

`A269854(A018605(n+1))`
-/

namespace A133036.P2210177532833027509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269854 (A018605 (n + 1)).toNat

end

end A133036.P2210177532833027509

/-! ## A133036.P11002296159351312830

`∏{p}[A018615(n+1), A259153(#)]`
-/

namespace A133036.P11002296159351312830
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018615 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A259153 p

end

end A133036.P11002296159351312830

/-! ## A133036.P11115760628897596434

`A054842(A282034(n+1))-A054842(n)`
-/

namespace A133036.P11115760628897596434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054842 (A282034 (n + 1)).toNat - A054842 n

end

end A133036.P11115760628897596434

/-!
# A133037: a(n) = A000931(n)^2.

The programs for A133037, the canonical program `A133037.P1237939868318635299` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A133037 has offset 0).

The definition of A133037 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000931(n)²` (program `A133037.P1237939868318635299`, by `A133037.P1237939868318635299.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A133037.P10669444994459061824

`ogf((1-x-x^2-x^5)/(1-x-x^2-x^3+x^4-x^5+x^6))`
-/

namespace A133037.P10669444994459061824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, -1, 0, 0, -1] [1, -1, -1, -1, 1, -1, 1] n

end

end A133037.P10669444994459061824

namespace A133037

/-- `ogf((1-x-x^2-x^5)/(1-x-x^2-x^3+x^4-x^5+x^6))` -/
def P10669444994459061824.Spec : Prop :=
  ∀ n, P10669444994459061824.a n = A133037 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10669444994459061824.correct : P10669444994459061824.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A133037] [A133037.P10669444994459061824.a, A133037.P1237939868318635299.a] [A000931, A000931.P8773435820604439870.a]

end A133037

/-! ## A133037.P5850861920251992902

`2*a(n-2)+2*a(n-3)-a(n-7)` with `a(0)=1, a(1)=0, a(2)=0, a(3)=1, a(4)=0, a(5)=1, a(6)=1`
-/

namespace A133037.P5850861920251992902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0, 1, 0, 1, 1] fun n a =>
  2 * a (n - 2) + 2 * a (n - 3) - a (n - 7)

end

end A133037.P5850861920251992902

namespace A133037

/-- `2*a(n-2)+2*a(n-3)-a(n-7)` -/
def P5850861920251992902.Spec : Prop :=
  ∀ n, P5850861920251992902.a n = A133037 n

end A133037

/-! ## A133037.P15819677272946080848

`a(n-1)+a(n-2)+a(n-3)-a(n-4)+a(n-5)-a(n-6)` with `a(0)=1, a(1)=0, a(2)=0, a(3)=1, a(4)=0, a(5)=1`
-/

namespace A133037.P15819677272946080848
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0, 1, 0, 1] fun n a =>
  a (n - 1) + a (n - 2) + a (n - 3) - a (n - 4) + a (n - 5) - a (n - 6)

end

end A133037.P15819677272946080848

namespace A133037

/-- `a(n-1)+a(n-2)+a(n-3)-a(n-4)+a(n-5)-a(n-6)` -/
def P15819677272946080848.Spec : Prop :=
  ∀ n, P15819677272946080848.a n = A133037 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15819677272946080848.correct : P15819677272946080848.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A133037] [A133037.P15819677272946080848.a, A133037.P1237939868318635299.a] [A000931, A000931.P8773435820604439870.a]

end A133037

/-! ## A133037.P1237939868318635299

`A000931(n)²`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A133037

/-- `A000931(n)²` -/
def P1237939868318635299.Spec : Prop :=
  ∀ n, P1237939868318635299.a n = A133037 n

theorem P1237939868318635299.correct : P1237939868318635299.Spec := by
  intro n
  simp only [A133037]

end A133037

/-! ## A133037.P18384435782878894252

`Δ[a(n-2)+a(n-3)]²` with `a(0)=0, a(1)=1, a(2)=1`
-/

namespace A133037.P18384435782878894252
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 1] fun n f1 =>
  f1 (n - 2) + f1 (n - 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) ^ 2

end

end A133037.P18384435782878894252

namespace A133037

/-- `Δ[a(n-2)+a(n-3)]²` -/
def P18384435782878894252.Spec : Prop :=
  ∀ n, P18384435782878894252.a n = A133037 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18384435782878894252.correct : P18384435782878894252.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A133037] [A133037.P18384435782878894252.f1, A133037.P18384435782878894252.a, A133037.P1237939868318635299.a] [A000931, A000931.P8773435820604439870.a]

end A133037

/-! ## A133037.P11086837625563263335

`∑[a(n-2)+a(n-3)]²` with `a(0)=1, a(1)=-1, a(2)=0, a(3)=1`
-/

namespace A133037.P11086837625563263335
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, -1, 0, 1] fun n f1 =>
  f1 (n - 2) + f1 (n - 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A133037.P11086837625563263335

namespace A133037

/-- `∑[a(n-2)+a(n-3)]²` -/
def P11086837625563263335.Spec : Prop :=
  ∀ n, P11086837625563263335.a n = A133037 n

end A133037

/-! ## A133037.P387205293631967576

`(1-∑[a(n-2)-a(n-3)])²` with `a(0)=0, a(1)=1, a(2)=0`
-/

namespace A133037.P387205293631967576
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 0] fun n f1 =>
  f1 (n - 2) - f1 (n - 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - ∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A133037.P387205293631967576

namespace A133037

/-- `(1-∑[a(n-2)-a(n-3)])²` -/
def P387205293631967576.Spec : Prop :=
  ∀ n, P387205293631967576.a n = A133037 n

end A133037

/-! ## A133037.P4679593154747104867

`A078027(n+2)²`
-/

namespace A133037.P4679593154747104867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078027 (n + 2) ^ 2

end

end A133037.P4679593154747104867

namespace A133037

/-- `A078027(n+2)²` -/
def P4679593154747104867.Spec : Prop :=
  ∀ n, P4679593154747104867.a n = A133037 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4679593154747104867.correct : P4679593154747104867.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A133037] [A133037.P4679593154747104867.a, A133037.P1237939868318635299.a] [A000931, A000931.P8773435820604439870.a, A078027, A078027.P18304454840992456444.a]

end A133037

/-! ## A133037.P13076342053463470735

`A124745(n+2)²`
-/

namespace A133037.P13076342053463470735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124745 (n + 2) ^ 2

end

end A133037.P13076342053463470735

namespace A133037

/-- `A124745(n+2)²` -/
def P13076342053463470735.Spec : Prop :=
  ∀ n, P13076342053463470735.a n = A133037 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13076342053463470735.correct : P13076342053463470735.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A133037] [A133037.P13076342053463470735.a, A133037.P1237939868318635299.a] [A000931, A000931.P8773435820604439870.a, A124745, A124745.P14420194795115472129.a]

end A133037

/-! ## A133037.P18105042040154000557

`A133034(n+4)²`
-/

namespace A133037.P18105042040154000557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133034 (n + 4) ^ 2

end

end A133037.P18105042040154000557

namespace A133037

/-- `A133034(n+4)²` -/
def P18105042040154000557.Spec : Prop :=
  ∀ n, P18105042040154000557.a n = A133037 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18105042040154000557.correct : P18105042040154000557.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A133037] [A133037.P18105042040154000557.a, A133037.P1237939868318635299.a] [A000931, A000931.P8773435820604439870.a, A133034, A133034.P17997943347392917736.a]

end A133037

/-! ## A133037.P10119239221639205566

`(A291289(n)/2)²`
-/

namespace A133037.P10119239221639205566
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A291289 n : ℚ) / 2) ^ 2

end

end A133037.P10119239221639205566

namespace A133037

/-- `(A291289(n)/2)²` -/
def P10119239221639205566.Spec : Prop :=
  ∀ n, P10119239221639205566.a n = (A133037 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10119239221639205566.correct : P10119239221639205566.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A133037] [A133037.P10119239221639205566.a, A133037.P1237939868318635299.a] [A000931, A000931.P8773435820604439870.a, A291289, A291289.P3621669053393546608.a]

end A133037

/-! ## A133037.P15752429567101487726

`Δ[A052954(n+1)]²`
-/

namespace A133037.P15752429567101487726
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052954 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2

end

end A133037.P15752429567101487726

namespace A133037

/-- `Δ[A052954(n+1)]²` -/
def P15752429567101487726.Spec : Prop :=
  ∀ n, P15752429567101487726.a n = A133037 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P15752429567101487726.correct : P15752429567101487726.Spec := by
  sequence_tactic Tactics.window7_closers_references [A133037] [A133037.P15752429567101487726.f1, A133037.P15752429567101487726.a, A133037.P1237939868318635299.a] [A000931, A000931.P8773435820604439870.a, A052954, A052954.P2225336564007639036.a]

end A133037

/-! ## A133037.P5448076960126494981

`Δ[A182097(n+1)]²`
-/

namespace A133037.P5448076960126494981
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182097 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2

end

end A133037.P5448076960126494981

namespace A133037

/-- `Δ[A182097(n+1)]²` -/
def P5448076960126494981.Spec : Prop :=
  ∀ n, P5448076960126494981.a n = A133037 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P5448076960126494981.correct : P5448076960126494981.Spec := by
  sequence_tactic Tactics.window7_closers_references [A133037] [A133037.P5448076960126494981.f1, A133037.P5448076960126494981.a, A133037.P1237939868318635299.a] [A000931, A000931.P8773435820604439870.a, A182097, A182097.P4426029162727447789.a]

end A133037

/-! ## A133037.P4542775256252017398

`Δ[abs(Δ[A077883(n)])]²`
-/

namespace A133037.P4542775256252017398
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077883 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2

end

end A133037.P4542775256252017398

namespace A133037

/-- `Δ[abs(Δ[A077883(n)])]²` -/
def P4542775256252017398.Spec : Prop :=
  ∀ n, P4542775256252017398.a n = A133037 n

end A133037

/-! ## A133037.P11467965067857677828

`Δ[A127682(Δ[n²])]²`
-/

namespace A133037.P11467965067857677828
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127682 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2

end

end A133037.P11467965067857677828

namespace A133037

/-- `Δ[A127682(Δ[n²])]²` -/
def P11467965067857677828.Spec : Prop :=
  ∀ n, P11467965067857677828.a n = A133037 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11467965067857677828.correct : P11467965067857677828.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A133037] [A133037.P11467965067857677828.f2, A133037.P11467965067857677828.f1, A133037.P11467965067857677828.a, A133037.P1237939868318635299.a] [A000931, A000931.P8773435820604439870.a, A127682, A127682.P2283335698202892744.a]

end A133037

/-! ## A133037.P13365770716915310701

`Δ[Δ[Δ[A167385(n)]]]²`
-/

namespace A133037.P13365770716915310701
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167385 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2

end

end A133037.P13365770716915310701

namespace A133037

/-- `Δ[Δ[Δ[A167385(n)]]]²` -/
def P13365770716915310701.Spec : Prop :=
  ∀ n, P13365770716915310701.a n = A133037 n

end A133037

/-! ## A133037.P7176901610870200750

`Δ[Δ[A023434(n+1)]]²`
-/

namespace A133037.P7176901610870200750
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023434 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2

end

end A133037.P7176901610870200750

namespace A133037

/-- `Δ[Δ[A023434(n+1)]]²` -/
def P7176901610870200750.Spec : Prop :=
  ∀ n, P7176901610870200750.a n = A133037 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P7176901610870200750.correct : P7176901610870200750.Spec := by
  sequence_tactic Tactics.window7_closers_references [A133037] [A133037.P7176901610870200750.f2, A133037.P7176901610870200750.f1, A133037.P7176901610870200750.a, A133037.P1237939868318635299.a] [A000931, A000931.P8773435820604439870.a, A023434, A023434.P18426791889283594592.a]

end A133037

/-! ## A133037.P8733327013782105929

`(∑[A077883(n+1)]-(n+2))²`
-/

namespace A133037.P8733327013782105929
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077883 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j - (n + 2 : ℤ)) ^ 2

end

end A133037.P8733327013782105929

namespace A133037

/-- `(∑[A077883(n+1)]-(n+2))²` -/
def P8733327013782105929.Spec : Prop :=
  ∀ n, P8733327013782105929.a n = A133037 n

end A133037

/-! ## A133037.P9129905235367077676

`A000931(n)*A078027(n+2)`
-/

namespace A133037.P9129905235367077676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000931 n * A078027 (n + 2)

end

end A133037.P9129905235367077676

namespace A133037

/-- `A000931(n)*A078027(n+2)` -/
def P9129905235367077676.Spec : Prop :=
  ∀ n, P9129905235367077676.a n = A133037 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P9129905235367077676.correct : P9129905235367077676.Spec := by
  sequence_tactic Tactics.window7_closers_references [A133037] [A133037.P9129905235367077676.a, A133037.P1237939868318635299.a] [A000931, A000931.P8773435820604439870.a, A078027, A078027.P18304454840992456444.a]

end A133037

/-! ## A133037.P3716125952069359331

`A000931(n)*A133034(n+4)`
-/

namespace A133037.P3716125952069359331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000931 n * A133034 (n + 4)

end

end A133037.P3716125952069359331

namespace A133037

/-- `A000931(n)*A133034(n+4)` -/
def P3716125952069359331.Spec : Prop :=
  ∀ n, P3716125952069359331.a n = A133037 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3716125952069359331.correct : P3716125952069359331.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A133037] [A133037.P3716125952069359331.a, A133037.P1237939868318635299.a] [A000931, A000931.P8773435820604439870.a, A133034, A133034.P17997943347392917736.a]

end A133037

/-!
# A133038: Cubes of A000931.

The programs for A133038, the canonical program `A133038.P77083935429570710` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A133038 has offset 0).

The definition of A133038 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A133038.P10336985518204401801

`ogf((1-x-2x^2-2x^3+x^4-5x^5+x^6+x^7-x^8+x^9)/(1-x-2x^2-3x^3+2x^4-4x^5+4x^6+x^7+x^8+x^10))`
-/

namespace A133038.P10336985518204401801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, -2, -2, 1, -5, 1, 1, -1, 1] [1, -1, -2, -3, 2, -4, 4, 1, 1, 0, 1] n

end

end A133038.P10336985518204401801

namespace A133038

/-- `ogf((1-x-2x^2-2x^3+x^4-5x^5+x^6+x^7-x^8+x^9)/(1-x-2x^2-3x^3+2x^4-4x^5+4x^6+x^7+x^8+x^10))` -/
def P10336985518204401801.Spec : Prop :=
  ∀ n, P10336985518204401801.a n = A133038 n

end A133038

/-! ## A133038.P77083935429570710

`A000931(n)^3`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A133038

/-- `A000931(n)^3` -/
def P77083935429570710.Spec : Prop :=
  ∀ n, P77083935429570710.a n = A133038 n

theorem P77083935429570710.correct : P77083935429570710.Spec := by
  intro n
  simp only [A133038]

end A133038

/-! ## A133038.P5989774324586848863

`Δ[Δ[a(n-3)+a(n-2)]]^3` with `a(0)=2, a(1)=2, a(2)=3`
-/

namespace A133038.P5989774324586848863
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [2, 2, 3] fun n f2 =>
  f2 (n - 3) + f2 (n - 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 3

end

end A133038.P5989774324586848863

namespace A133038

/-- `Δ[Δ[a(n-3)+a(n-2)]]^3` -/
def P5989774324586848863.Spec : Prop :=
  ∀ n, P5989774324586848863.a n = A133038 n

end A133038

/-! ## A133038.P12089797581644233733

`∑[a(n-2)+a(n-3)]^3` with `a(0)=1, a(1)=-1, a(2)=0, a(3)=1`
-/

namespace A133038.P12089797581644233733
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, -1, 0, 1] fun n f1 =>
  f1 (n - 2) + f1 (n - 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 3

end

end A133038.P12089797581644233733

namespace A133038

/-- `∑[a(n-2)+a(n-3)]^3` -/
def P12089797581644233733.Spec : Prop :=
  ∀ n, P12089797581644233733.a n = A133038 n

end A133038

/-! ## A133038.P5792212447319402456

`sqrt(A133037(n))^3`
-/

namespace A133038.P5792212447319402456
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A133037 n : ℝ) ^ 3

end

end A133038.P5792212447319402456

namespace A133038

/-- `sqrt(A133037(n))^3` -/
def P5792212447319402456.Spec : Prop :=
  ∀ n, P5792212447319402456.a n = (A133038 n : ℝ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5792212447319402456.correct : P5792212447319402456.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A133038] [A133038.P5792212447319402456.a, A133038.P77083935429570710.a] [A000931, A000931.P8773435820604439870.a, A133037, A133037.P1237939868318635299.a]

end A133038

/-! ## A133038.P14355263787969610618

`A078027(n+2)^3`
-/

namespace A133038.P14355263787969610618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078027 (n + 2) ^ 3

end

end A133038.P14355263787969610618

namespace A133038

/-- `A078027(n+2)^3` -/
def P14355263787969610618.Spec : Prop :=
  ∀ n, P14355263787969610618.a n = A133038 n

end A133038

/-! ## A133038.P12815009661924282035

`A133034(n+4)^3`
-/

namespace A133038.P12815009661924282035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133034 (n + 4) ^ 3

end

end A133038.P12815009661924282035

namespace A133038

/-- `A133034(n+4)^3` -/
def P12815009661924282035.Spec : Prop :=
  ∀ n, P12815009661924282035.a n = A133038 n

end A133038

/-! ## A133038.P5268001129568540668

`(A291289(n)/2)^3`
-/

namespace A133038.P5268001129568540668
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A291289 n : ℚ) / 2) ^ 3

end

end A133038.P5268001129568540668

namespace A133038

/-- `(A291289(n)/2)^3` -/
def P5268001129568540668.Spec : Prop :=
  ∀ n, P5268001129568540668.a n = (A133038 n : ℚ)

end A133038

/-! ## A133038.P2058046394975795745

`Δ[A052954(n+1)]^3`
-/

namespace A133038.P2058046394975795745
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052954 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 3

end

end A133038.P2058046394975795745

namespace A133038

/-- `Δ[A052954(n+1)]^3` -/
def P2058046394975795745.Spec : Prop :=
  ∀ n, P2058046394975795745.a n = A133038 n

end A133038

/-! ## A133038.P15546061605194507916

`Δ[A182097(n+1)]^3`
-/

namespace A133038.P15546061605194507916
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182097 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 3

end

end A133038.P15546061605194507916

namespace A133038

/-- `Δ[A182097(n+1)]^3` -/
def P15546061605194507916.Spec : Prop :=
  ∀ n, P15546061605194507916.a n = A133038 n

end A133038

/-! ## A133038.P14927869225237990967

`Δ[abs(Δ[A077883(n)])]^3`
-/

namespace A133038.P14927869225237990967
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077883 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 3

end

end A133038.P14927869225237990967

namespace A133038

/-- `Δ[abs(Δ[A077883(n)])]^3` -/
def P14927869225237990967.Spec : Prop :=
  ∀ n, P14927869225237990967.a n = A133038 n

end A133038

/-! ## A133038.P2927723890220890213

`Δ[Δ[Δ[A167385(n)]]]^3`
-/

namespace A133038.P2927723890220890213
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167385 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 3

end

end A133038.P2927723890220890213

namespace A133038

/-- `Δ[Δ[Δ[A167385(n)]]]^3` -/
def P2927723890220890213.Spec : Prop :=
  ∀ n, P2927723890220890213.a n = A133038 n

end A133038

/-! ## A133038.P14465267762098022801

`Δ[Δ[A023434(n+1)]]^3`
-/

namespace A133038.P14465267762098022801
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023434 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 3

end

end A133038.P14465267762098022801

namespace A133038

/-- `Δ[Δ[A023434(n+1)]]^3` -/
def P14465267762098022801.Spec : Prop :=
  ∀ n, P14465267762098022801.a n = A133038 n

end A133038

/-! ## A133038.P5557992472244847258

`Δ[A127682(2*n+1)]^3`
-/

namespace A133038.P5557992472244847258
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127682 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 3

end

end A133038.P5557992472244847258

namespace A133038

/-- `Δ[A127682(2*n+1)]^3` -/
def P5557992472244847258.Spec : Prop :=
  ∀ n, P5557992472244847258.a n = A133038 n

end A133038

/-! ## A133038.P346003168841357125

`A133039(n)+A133037(n)`
-/

namespace A133038.P346003168841357125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133039 n + A133037 n

end

end A133038.P346003168841357125

namespace A133038

/-- `A133039(n)+A133037(n)` -/
def P346003168841357125.Spec : Prop :=
  ∀ n, P346003168841357125.a n = A133038 n

/-- Found by the tactic `unfold_references`. -/
theorem P346003168841357125.correct : P346003168841357125.Spec := by
  intro n
  simp only [A133038, Nat.add_sub_cancel, A133038.P346003168841357125.a, A133038.P77083935429570710.a, A000931, A000931.P8773435820604439870.a, A133037, A133037.P1237939868318635299.a, A133039, A133039.P1990365642410888.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A133038

/-! ## A133038.P5757345806471740581

`A000931(n)*A133037(n)`
-/

namespace A133038.P5757345806471740581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000931 n * A133037 n

end

end A133038.P5757345806471740581

namespace A133038

/-- `A000931(n)*A133037(n)` -/
def P5757345806471740581.Spec : Prop :=
  ∀ n, P5757345806471740581.a n = A133038 n

/-- Found by the tactic `unfold_references`. -/
theorem P5757345806471740581.correct : P5757345806471740581.Spec := by
  intro n
  simp only [A133038, Nat.add_sub_cancel, A133038.P5757345806471740581.a, A133038.P77083935429570710.a, A000931, A000931.P8773435820604439870.a, A133037, A133037.P1237939868318635299.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A133038

/-! ## A133038.P4010581285399675807

`A133039(n)+A000931(n)²`
-/

namespace A133038.P4010581285399675807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133039 n + A000931 n ^ 2

end

end A133038.P4010581285399675807

namespace A133038

/-- `A133039(n)+A000931(n)²` -/
def P4010581285399675807.Spec : Prop :=
  ∀ n, P4010581285399675807.a n = A133038 n

/-- Found by the tactic `unfold_references`. -/
theorem P4010581285399675807.correct : P4010581285399675807.Spec := by
  intro n
  simp only [A133038, Nat.add_sub_cancel, A133038.P4010581285399675807.a, A133038.P77083935429570710.a, A000931, A000931.P8773435820604439870.a, A133039, A133039.P1990365642410888.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A133038

/-! ## A133038.P13342454248877828624

`Δ[A182097(n+1)]*A133037(n)`
-/

namespace A133038.P13342454248877828624
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182097 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A133037 n

end

end A133038.P13342454248877828624

namespace A133038

/-- `Δ[A182097(n+1)]*A133037(n)` -/
def P13342454248877828624.Spec : Prop :=
  ∀ n, P13342454248877828624.a n = A133038 n

end A133038

/-! ## A133038.P12822304504384681891

`Δ[A127682(2*n+1)]*A133037(n)`
-/

namespace A133038.P12822304504384681891
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127682 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A133037 n

end

end A133038.P12822304504384681891

namespace A133038

/-- `Δ[A127682(2*n+1)]*A133037(n)` -/
def P12822304504384681891.Spec : Prop :=
  ∀ n, P12822304504384681891.a n = A133038 n

end A133038

/-! ## A133038.P5329385498148549509

`A000931(A199969(n+1))*A000931(n)*A000931(n)`
-/

namespace A133038.P5329385498148549509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000931 (A199969 (n + 1)).toNat * A000931 n * A000931 n

end

end A133038.P5329385498148549509

namespace A133038

/-- `A000931(A199969(n+1))*A000931(n)*A000931(n)` -/
def P5329385498148549509.Spec : Prop :=
  ∀ n, P5329385498148549509.a n = A133038 n

end A133038

/-!
# A133039: a(n) = P(n)^3 - P(n)^2 where P(n) = A000931(n).

The programs for A133039, the canonical program `A133039.P1990365642410888` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A133039 has offset 0).

The definition of A133039 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A133039.P1990365642410888

`A000931(n)^3-A000931(n)²`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A133039

/-- `A000931(n)^3-A000931(n)²` -/
def P1990365642410888.Spec : Prop :=
  ∀ n, P1990365642410888.a n = A133039 n

theorem P1990365642410888.correct : P1990365642410888.Spec := by
  intro n
  simp only [A133039]

end A133039

/-! ## A133039.P11109720896804741336

`A133038(n)-A133037(n)`
-/

namespace A133039.P11109720896804741336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133038 n - A133037 n

end

end A133039.P11109720896804741336

namespace A133039

/-- `A133038(n)-A133037(n)` -/
def P11109720896804741336.Spec : Prop :=
  ∀ n, P11109720896804741336.a n = A133039 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P11109720896804741336.correct : P11109720896804741336.Spec := by
  sequence_tactic Tactics.offset_window_closers [A133039] [A133039.P11109720896804741336.a, A133039.P1990365642410888.a] []

end A133039

/-! ## A133039.P2537887087567028251

`A133038(n)-A000931(n)²`
-/

namespace A133039.P2537887087567028251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133038 n - A000931 n ^ 2

end

end A133039.P2537887087567028251

namespace A133039

/-- `A133038(n)-A000931(n)²` -/
def P2537887087567028251.Spec : Prop :=
  ∀ n, P2537887087567028251.a n = A133039 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P2537887087567028251.correct : P2537887087567028251.Spec := by
  sequence_tactic Tactics.offset_window_closers [A133039] [A133039.P2537887087567028251.a, A133039.P1990365642410888.a] []

end A133039

/-! ## A133039.P9930215934522072431

`(A000931(n)-1)*A133037(n)`
-/

namespace A133039.P9930215934522072431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000931 n - 1) * A133037 n

end

end A133039.P9930215934522072431

namespace A133039

/-- `(A000931(n)-1)*A133037(n)` -/
def P9930215934522072431.Spec : Prop :=
  ∀ n, P9930215934522072431.a n = A133039 n

/-- Found by the tactic `unfold_references`. -/
theorem P9930215934522072431.correct : P9930215934522072431.Spec := by
  intro n
  simp only [A133039, Nat.add_sub_cancel, A133039.P9930215934522072431.a, A133039.P1990365642410888.a, A000931, A000931.P8773435820604439870.a, A133037, A133037.P1237939868318635299.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A133039

/-! ## A133039.P1881914146873134186

`A133034(n+4)^3-A133037(n)`
-/

namespace A133039.P1881914146873134186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133034 (n + 4) ^ 3 - A133037 n

end

end A133039.P1881914146873134186

namespace A133039

/-- `A133034(n+4)^3-A133037(n)` -/
def P1881914146873134186.Spec : Prop :=
  ∀ n, P1881914146873134186.a n = A133039 n

end A133039

/-! ## A133039.P6338337580797692658

`Δ[A182097(n+1)]^3-A133037(n)`
-/

namespace A133039.P6338337580797692658
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182097 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 3 - A133037 n

end

end A133039.P6338337580797692658

namespace A133039

/-- `Δ[A182097(n+1)]^3-A133037(n)` -/
def P6338337580797692658.Spec : Prop :=
  ∀ n, P6338337580797692658.a n = A133039 n

end A133039

/-! ## A133039.P15012607120779764644

`Δ[A127682(2*n+1)]^3-A133037(n)`
-/

namespace A133039.P15012607120779764644
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127682 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 3 - A133037 n

end

end A133039.P15012607120779764644

namespace A133039

/-- `Δ[A127682(2*n+1)]^3-A133037(n)` -/
def P15012607120779764644.Spec : Prop :=
  ∀ n, P15012607120779764644.a n = A133039 n

end A133039

/-! ## A133039.P11430235445087831456

`Δ[A127682(2*n+1)]^3-A078027(n+2)²`
-/

namespace A133039.P11430235445087831456
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127682 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 3 - A078027 (n + 2) ^ 2

end

end A133039.P11430235445087831456

namespace A133039

/-- `Δ[A127682(2*n+1)]^3-A078027(n+2)²` -/
def P11430235445087831456.Spec : Prop :=
  ∀ n, P11430235445087831456.a n = A133039 n

end A133039

/-!
# A133040: Divisors of 1900.

The programs for A133040, there is no canonical definition to state claims against.
-/

/-! ## A133040.P3899087224002098401

`eq[n, gcd(n, A076389(3*n+5))]`
-/

namespace A133040.P3899087224002098401
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n : ℤ) (A076389 (3 * n + 5))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A133040.P3899087224002098401

/-! ## A133040.P16384868751282022532

`record[gcd(n+1, A346942(A097706(n+1)))]`
-/

namespace A133040.P16384868751282022532
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (A346942 (A097706 (n + 1)).toNat)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A133040.P16384868751282022532

/-! ## A133040.P12894995525609676520

`record[gcd(A126759(n), A244631(n))]`
-/

namespace A133040.P12894995525609676520
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A126759 n) (A244631 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A133040.P12894995525609676520

/-! ## A133040.P13539081660937361072

`∪[2*A018739(n+1), A018739(n+1)]`
-/

namespace A133040.P13539081660937361072
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A018739 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018739 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A133040.P13539081660937361072

/-! ## A133040.P691112336296333837

`∪[A018739(n+1), A004277(A018739(n+1))]`
-/

namespace A133040.P691112336296333837
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018739 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A018739 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A133040.P691112336296333837

/-!
# A133041: Sum of n and partition number of n.

The programs for A133041, there is no canonical definition to state claims against.
-/

/-! ## A133041.P13591288885839162726

`n+A000041(n)`
-/

namespace A133041.P13591288885839162726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) + A000041 n

end

end A133041.P13591288885839162726

/-! ## A133041.P5571666003691108364

`∑[A232697(n)]`
-/

namespace A133041.P5571666003691108364
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232697 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A133041.P5571666003691108364

/-! ## A133041.P9554874783731760505

`n+∑[A002865(n)]`
-/

namespace A133041.P9554874783731760505
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002865 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A133041.P9554874783731760505

/-! ## A133041.P17520196873084337349

`1+n+A000065(n)`
-/

namespace A133041.P17520196873084337349
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) + A000065 n

end

end A133041.P17520196873084337349

/-! ## A133041.P3206657475370865918

`∑[A085811(n+3)]+n`
-/

namespace A133041.P3206657475370865918
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085811 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A133041.P3206657475370865918

/-! ## A133041.P11156550970506823774

`2*n-(n-A000041(2*n-n))`
-/

namespace A133041.P11156550970506823774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) - ((n : ℤ) - A000041 (2 * n - n))

end

end A133041.P11156550970506823774

/-! ## A133041.P3852131698370069308

`A058984(n)+A032766(n)`
-/

namespace A133041.P3852131698370069308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058984 n + A032766 n

end

end A133041.P3852131698370069308

/-! ## A133041.P3920916086157248037

`A000041(n)-A001489(n)`
-/

namespace A133041.P3920916086157248037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n - A001489 n

end

end A133041.P3920916086157248037

/-! ## A133041.P5026518303601859725

`A004277(n)+A000094(n+1)`
-/

namespace A133041.P5026518303601859725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 n + A000094 (n + 1)

end

end A133041.P5026518303601859725

/-! ## A133041.P10551784671104360835

`A362548(n)+A002620(n+2)`
-/

namespace A133041.P10551784671104360835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362548 n + A002620 (n + 2)

end

end A133041.P10551784671104360835

/-! ## A133041.P12862453858306047737

`A000837(n)+A018783(n)+n`
-/

namespace A133041.P12862453858306047737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000837 n + (A018783 n + (n : ℤ))

end

end A133041.P12862453858306047737

/-! ## A133041.P10680989928212386871

`A003106(n)+A039900(n)+n`
-/

namespace A133041.P10680989928212386871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003106 n + (A039900 n + (n : ℤ))

end

end A133041.P10680989928212386871

/-! ## A133041.P5729050574252617713

`A000701(n)+A046682(n)+n`
-/

namespace A133041.P5729050574252617713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000701 n + (A046682 n + (n : ℤ))

end

end A133041.P5729050574252617713

/-! ## A133041.P17174366279538371980

`A047967(n)+A000009(n)+n`
-/

namespace A133041.P17174366279538371980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047967 n + (A000009 n + (n : ℤ))

end

end A133041.P17174366279538371980

/-! ## A133041.P14722062514500183068

`A027187(n)+A027193(n)+n`
-/

namespace A133041.P14722062514500183068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027187 n + (A027193 n + (n : ℤ))

end

end A133041.P14722062514500183068

/-! ## A133041.P4938674696929439947

`A295341(n)+A000726(n)+n`
-/

namespace A133041.P4938674696929439947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295341 n + A000726 n + (n : ℤ)

end

end A133041.P4938674696929439947

/-! ## A133041.P16578466935173253393

`A139582(n)/2+n`
-/

namespace A133041.P16578466935173253393
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A139582 n : ℚ) / 2 + (n : ℚ)

end

end A133041.P16578466935173253393

/-! ## A133041.P6533477097273993697

`A194805(n+1)-A000094(n+2)`
-/

namespace A133041.P6533477097273993697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194805 (n + 1) - A000094 (n + 2)

end

end A133041.P6533477097273993697

/-! ## A133041.P2683636928172212974

`A299473(n)/3+n`
-/

namespace A133041.P2683636928172212974
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A299473 n : ℚ) / 3 + (n : ℚ)

end

end A133041.P2683636928172212974

/-! ## A133041.P164941893683079215

`A299474(n)/4+n`
-/

namespace A133041.P164941893683079215
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A299474 n : ℚ) / 4 + (n : ℚ)

end

end A133041.P164941893683079215

/-!
# A133042: Cubes of partition numbers.

The programs for A133042, there is no canonical definition to state claims against.
-/

/-! ## A133042.P4993644764281568802

`A000041(n)^3`
-/

namespace A133042.P4993644764281568802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n ^ 3

end

end A133042.P4993644764281568802

/-! ## A133042.P7432708740845781911

`sqrt(A001255(n))^3`
-/

namespace A133042.P7432708740845781911
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A001255 n : ℝ) ^ 3

end

end A133042.P7432708740845781911

/-! ## A133042.P3023191665521877419

`∑[A002865(n)]^3`
-/

namespace A133042.P3023191665521877419
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002865 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 3

end

end A133042.P3023191665521877419

/-! ## A133042.P11086268754592910484

`(1+A000065(n))^3`
-/

namespace A133042.P11086268754592910484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + A000065 n) ^ 3

end

end A133042.P11086268754592910484

/-! ## A133042.P15848522361453800787

`A035363(2*n)^3`
-/

namespace A133042.P15848522361453800787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035363 (2 * n) ^ 3

end

end A133042.P15848522361453800787

/-! ## A133042.P7855579579203576387

`A119620(2*n)^3`
-/

namespace A133042.P7855579579203576387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119620 (2 * n) ^ 3

end

end A133042.P7855579579203576387

/-! ## A133042.P6697318249680469987

`A035377(3*n)^3`
-/

namespace A133042.P6697318249680469987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035377 (3 * n) ^ 3

end

end A133042.P6697318249680469987

/-! ## A133042.P12935499097317627611

`(A139582(n)/2)^3`
-/

namespace A133042.P12935499097317627611
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A139582 n : ℚ) / 2) ^ 3

end

end A133042.P12935499097317627611

/-! ## A133042.P17771991925821773027

`(A133041(n)-n)^3`
-/

namespace A133042.P17771991925821773027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A133041 n - (n : ℤ)) ^ 3

end

end A133042.P17771991925821773027

/-! ## A133042.P8623602743424528487

`∑[A085811(n+3)]^3`
-/

namespace A133042.P8623602743424528487
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085811 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 3

end

end A133042.P8623602743424528487

/-! ## A133042.P15943860760204428260

`(A228816(n+1)/(n+1))^3`
-/

namespace A133042.P15943860760204428260
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A228816 (n + 1) : ℚ) / (n + 1 : ℚ)) ^ 3

end

end A133042.P15943860760204428260

/-! ## A133042.P6997232259682814733

`A000041(n)*A001255(n)`
-/

namespace A133042.P6997232259682814733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n * A001255 n

end

end A133042.P6997232259682814733

/-! ## A133042.P8399384591647489345

`(A000065(n)+1)*A001255(n)`
-/

namespace A133042.P8399384591647489345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000065 n + 1) * A001255 n

end

end A133042.P8399384591647489345

/-! ## A133042.P4293510908385187293

`A001255(n)*A035363(2*n)`
-/

namespace A133042.P4293510908385187293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001255 n * A035363 (2 * n)

end

end A133042.P4293510908385187293

/-! ## A133042.P14133733777581221225

`A001255(n)*A119620(2*n)`
-/

namespace A133042.P14133733777581221225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001255 n * A119620 (2 * n)

end

end A133042.P14133733777581221225

/-! ## A133042.P16223306020779831099

`(A295341(n)+A000726(n))^3`
-/

namespace A133042.P16223306020779831099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A295341 n + A000726 n) ^ 3

end

end A133042.P16223306020779831099

/-! ## A133042.P3254890021574262016

`(A133041(n)-n)*A001255(n)`
-/

namespace A133042.P3254890021574262016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A133041 n - (n : ℤ)) * A001255 n

end

end A133042.P3254890021574262016

/-! ## A133042.P2893702780722875079

`A000041(n)/(2/A139582(n))²`
-/

namespace A133042.P2893702780722875079
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000041 n : ℚ) / (2 / (A139582 n : ℚ)) ^ 2

end

end A133042.P2893702780722875079

/-! ## A133042.P3827124804318450169

`A299474(n)/(2/A000041(n))²`
-/

namespace A133042.P3827124804318450169
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A299474 n : ℚ) / (2 / (A000041 n : ℚ)) ^ 2

end

end A133042.P3827124804318450169

/-! ## A133042.P11805744087181108287

`A000041(2*n-n)²*A000041(n)`
-/

namespace A133042.P11805744087181108287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (2 * n - n) ^ 2 * A000041 n

end

end A133042.P11805744087181108287

/-!
# A133043: Number of segments needed to draw the spiral of equilateral triangles with side lengths which follow the Padovan sequence.

The programs for A133043, the canonical program `A133043.P9425134286182068633` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A133043 has offset 1).

The definition of A133043 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A133043.P9425134286182068633

`ogf((3-x-x^2+x^3-x^4)/(1-2x+x^2))`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A133043

/-- `ogf((3-x-x^2+x^3-x^4)/(1-2x+x^2))` -/
def P9425134286182068633.Spec : Prop :=
  ∀ n, P9425134286182068633.a n = A133043 (n + 1)

theorem P9425134286182068633.correct : P9425134286182068633.Spec := by
  intro n
  simp only [A133043, Nat.add_sub_cancel]

end A133043

/-!
# A133044: Area of the spiral of equilateral triangles with side lengths which follow the Padovan sequence, divided by the area of the initial triangle.

The programs for A133044, the canonical program `A133044.P12859027429085819044` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A133044 has offset 1).

The definition of A133044 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A133044.P11283907536702847893

`ogf((1+x+x^3)/(1-x-x^2-x^3+x^4-x^5+x^6))`
-/

namespace A133044.P11283907536702847893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 0, 1] [1, -1, -1, -1, 1, -1, 1] n

end

end A133044.P11283907536702847893

namespace A133044

/-- `ogf((1+x+x^3)/(1-x-x^2-x^3+x^4-x^5+x^6))` -/
def P11283907536702847893.Spec : Prop :=
  ∀ n, P11283907536702847893.a n = A133044 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P11283907536702847893.correct : P11283907536702847893.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A133044, Nat.add_sub_cancel, A133044.P11283907536702847893.a, A133044.P12859027429085819044.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A133044

/-! ## A133044.P12859027429085819044

`a(n-1)+a(n-2)+a(n-3)-a(n-4)+a(n-5)-a(n-6)` with `a(0)=1, a(1)=2, a(2)=3, a(3)=7, a(4)=11, a(5)=20`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A133044

/-- `a(n-1)+a(n-2)+a(n-3)-a(n-4)+a(n-5)-a(n-6)` -/
def P12859027429085819044.Spec : Prop :=
  ∀ n, P12859027429085819044.a n = A133044 (n + 1)

theorem P12859027429085819044.correct : P12859027429085819044.Spec := by
  intro n
  simp only [A133044, Nat.add_sub_cancel]

end A133044

/-! ## A133044.P10042604205589617081

`∑[∑[a(n-2)+a(n-3)]²]` with `a(0)=1, a(1)=0, a(2)=0`
-/

namespace A133044.P10042604205589617081
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 0] fun n f2 =>
  f2 (n - 2) + f2 (n - 3)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A133044.P10042604205589617081

namespace A133044

/-- `∑[∑[a(n-2)+a(n-3)]²]` -/
def P10042604205589617081.Spec : Prop :=
  ∀ n, (P10042604205589617081.a n : ℤ) = A133044 (n + 1)

end A133044

/-! ## A133044.P13138458290416132317

`∑[Δ[a(n-2)-a(n-3)]²]` with `a(0)=0, a(1)=1, a(2)=0`
-/

namespace A133044.P13138458290416132317
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 0] fun n f2 =>
  f2 (n - 2) - f2 (n - 3)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) - f2 n) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A133044.P13138458290416132317

namespace A133044

/-- `∑[Δ[a(n-2)-a(n-3)]²]` -/
def P13138458290416132317.Spec : Prop :=
  ∀ n, P13138458290416132317.a n = A133044 (n + 1)

end A133044

/-! ## A133044.P49585226164053478

`∑[∑[floor(a(n-2)-a(n-3))]²]` with `a(0)=1, a(1)=-2, a(2)=2`

`floor` is left out, it is the identity on integers.
-/

namespace A133044.P49585226164053478
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, -2, 2] fun n f2 =>
  f2 (n - 2) - f2 (n - 3)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A133044.P49585226164053478

namespace A133044

/-- `∑[∑[floor(a(n-2)-a(n-3))]²]` -/
def P49585226164053478.Spec : Prop :=
  ∀ n, P49585226164053478.a n = A133044 (n + 1)

end A133044

/-! ## A133044.P6192751753735711486

`∑[A133037(n+5)]`
-/

namespace A133044.P6192751753735711486
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133037 (n + 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A133044.P6192751753735711486

namespace A133044

/-- `∑[A133037(n+5)]` -/
def P6192751753735711486.Spec : Prop :=
  ∀ n, P6192751753735711486.a n = A133044 (n + 1)

end A133044

/-! ## A133044.P4139261604242338674

`∑[∑[A000931(n)]²]`
-/

namespace A133044.P4139261604242338674
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000931 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A133044.P4139261604242338674

namespace A133044

/-- `∑[∑[A000931(n)]²]` -/
def P4139261604242338674.Spec : Prop :=
  ∀ n, P4139261604242338674.a n = A133044 (n + 1)

end A133044

/-! ## A133044.P12184737061589066237

`∑[A134816(n+1)²]`
-/

namespace A133044.P12184737061589066237
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134816 (n + 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A133044.P12184737061589066237

namespace A133044

/-- `∑[A134816(n+1)²]` -/
def P12184737061589066237.Spec : Prop :=
  ∀ n, P12184737061589066237.a n = A133044 (n + 1)

end A133044

/-! ## A133044.P10144531255280701258

`∑[A182097(n+2)²]`
-/

namespace A133044.P10144531255280701258
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182097 (n + 2) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A133044.P10144531255280701258

namespace A133044

/-- `∑[A182097(n+2)²]` -/
def P10144531255280701258.Spec : Prop :=
  ∀ n, P10144531255280701258.a n = A133044 (n + 1)

end A133044

/-! ## A133044.P3167207533582050779

`∑[A078027(n+7)²]`
-/

namespace A133044.P3167207533582050779
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078027 (n + 7) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A133044.P3167207533582050779

namespace A133044

/-- `∑[A078027(n+7)²]` -/
def P3167207533582050779.Spec : Prop :=
  ∀ n, P3167207533582050779.a n = A133044 (n + 1)

end A133044

/-! ## A133044.P17326523839678754609

`∑[A133034(n+9)²]`
-/

namespace A133044.P17326523839678754609
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133034 (n + 9) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A133044.P17326523839678754609

namespace A133044

/-- `∑[A133034(n+9)²]` -/
def P17326523839678754609.Spec : Prop :=
  ∀ n, P17326523839678754609.a n = A133044 (n + 1)

end A133044

/-! ## A133044.P16372755325953702897

`∑[∑[sqrt(A133037(n))]²]`
-/

namespace A133044.P16372755325953702897
noncomputable section

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A133037 n : ℝ)

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) ^ 2

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A133044.P16372755325953702897

namespace A133044

/-- `∑[∑[sqrt(A133037(n))]²]` -/
def P16372755325953702897.Spec : Prop :=
  ∀ n, P16372755325953702897.a n = (A133044 (n + 1) : ℝ)

end A133044

/-! ## A133044.P8380453650842169787

`∑[Δ[Δ[A018917(n)]]²]`
-/

namespace A133044.P8380453650842169787
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018917 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) - f2 n) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A133044.P8380453650842169787

namespace A133044

/-- `∑[Δ[Δ[A018917(n)]]²]` -/
def P8380453650842169787.Spec : Prop :=
  ∀ n, P8380453650842169787.a n = A133044 (n + 1)

end A133044

/-! ## A133044.P7401865811343162710

`∑[Δ[A077883(n+1)]²]`
-/

namespace A133044.P7401865811343162710
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077883 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) - f2 n) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A133044.P7401865811343162710

namespace A133044

/-- `∑[Δ[A077883(n+1)]²]` -/
def P7401865811343162710.Spec : Prop :=
  ∀ n, P7401865811343162710.a n = A133044 (n + 1)

end A133044

/-! ## A133044.P13947372145106447870

`∑[Δ[A164001(n+2)]²]`
-/

namespace A133044.P13947372145106447870
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164001 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) - f2 n) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A133044.P13947372145106447870

namespace A133044

/-- `∑[Δ[A164001(n+2)]²]` -/
def P13947372145106447870.Spec : Prop :=
  ∀ n, P13947372145106447870.a n = A133044 (n + 1)

end A133044

/-! ## A133044.P6084705445738596144

`∑[(1-A052954(n+2))²]`
-/

namespace A133044.P6084705445738596144
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A052954 (n + 2)) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A133044.P6084705445738596144

namespace A133044

/-- `∑[(1-A052954(n+2))²]` -/
def P6084705445738596144.Spec : Prop :=
  ∀ n, P6084705445738596144.a n = A133044 (n + 1)

end A133044

/-! ## A133044.P10648543359063683867

`∑[A127682(2*n+3)²]`
-/

namespace A133044.P10648543359063683867
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127682 (2 * n + 3) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A133044.P10648543359063683867

namespace A133044

/-- `∑[A127682(2*n+3)²]` -/
def P10648543359063683867.Spec : Prop :=
  ∀ n, P10648543359063683867.a n = A133044 (n + 1)

end A133044

/-! ## A133044.P7380769701892190740

`A302655(2*n)+a(n-1)` with `a(0)=1`
-/

namespace A133044.P7380769701892190740
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A302655 (2 * n) + a (n - 1)

end

end A133044.P7380769701892190740

namespace A133044

/-- `A302655(2*n)+a(n-1)` -/
def P7380769701892190740.Spec : Prop :=
  ∀ n, P7380769701892190740.a n = A133044 (n + 1)

end A133044

/-! ## A133044.P10878320474781728328

`∑[(A023434(A289207(n))+1)²]`
-/

namespace A133044.P10878320474781728328
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A023434 (A289207 n).toNat + 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A133044.P10878320474781728328

namespace A133044

/-- `∑[(A023434(A289207(n))+1)²]` -/
def P10878320474781728328.Spec : Prop :=
  ∀ n, P10878320474781728328.a n = A133044 (n + 1)

end A133044

/-! ## A133044.P6484194241394593390

`∑[∑[A000931(n)]*A134816(n+1)]`
-/

namespace A133044.P6484194241394593390
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000931 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) * A134816 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A133044.P6484194241394593390

namespace A133044

/-- `∑[∑[A000931(n)]*A134816(n+1)]` -/
def P6484194241394593390.Spec : Prop :=
  ∀ n, P6484194241394593390.a n = A133044 (n + 1)

end A133044

/-!
# A133047: Starting from the standard 12 against 12 starting position in checkers, the sequence gives the number of distinct positions that can arise after n moves.

The programs for A133047, there is no canonical definition to state claims against.
-/

/-! ## A133047.P14519206149582178403

`A000716(2*n)-A337228(A000716(n))`
-/

namespace A133047.P14519206149582178403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000716 (2 * n) - A337228 (A000716 n).toNat

end

end A133047.P14519206149582178403

/-!
# A133048: Powerback(n): reverse the decimal expansion of n, drop any leading zeros, then apply the powertrain map of A133500 to the resulting number.

The programs for A133048, there is no canonical definition to state claims against.
-/

/-! ## A133048.P16090003104004979835

`A133500(A004086(n))`
-/

namespace A133048.P16090003104004979835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133500 (A004086 n).toNat

end

end A133048.P16090003104004979835

/-! ## A133048.P11915585382415696261

`A087179(A054842(n))`
-/

namespace A133048.P11915585382415696261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087179 (A054842 n).toNat

end

end A133048.P11915585382415696261

/-!
# A133049: Squares of Mersenne primes A000668(n).

The programs for A133049, there is no canonical definition to state claims against.
-/

/-! ## A133049.P9637796978108404054

`A000668(n+1)²`
-/

namespace A133049.P9637796978108404054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000668 (n + 1) ^ 2

end

end A133049.P9637796978108404054

/-! ## A133049.P1101583658640796116

`A343733(n+2)²`
-/

namespace A133049.P1101583658640796116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343733 (n + 2) ^ 2

end

end A133049.P1101583658640796116

/-! ## A133049.P3555006490076772994

`record[A249780(n+2)]`
-/

namespace A133049.P3555006490076772994
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249780 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A133049.P3555006490076772994

/-! ## A133049.P14697595838539915629

`A169628(∑[n+1])²`
-/

namespace A133049.P14697595838539915629
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169628 (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A133049.P14697595838539915629

/-! ## A133049.P10840761351425275772

`record[A016047(n+1)²]`
-/

namespace A133049.P10840761351425275772
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016047 (n + 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A133049.P10840761351425275772

/-!
# A133050: Cubes of Mersenne primes.

The programs for A133050, there is no canonical definition to state claims against.
-/

/-! ## A133050.P15808883983246369062

`A000668(n+1)^3`
-/

namespace A133050.P15808883983246369062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000668 (n + 1) ^ 3

end

end A133050.P15808883983246369062

/-! ## A133050.P16769421472521904134

`A343733(n+2)^3`
-/

namespace A133050.P16769421472521904134
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343733 (n + 2) ^ 3

end

end A133050.P16769421472521904134

/-! ## A133050.P10766193968197878506

`sqrt(A133049(n+1))^3`
-/

namespace A133050.P10766193968197878506
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A133049 (n + 1) : ℝ) ^ 3

end

end A133050.P10766193968197878506

/-! ## A133050.P11601197557704315696

`A169628(∑[n+1])^3`
-/

namespace A133050.P11601197557704315696
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169628 (∑ j ∈ Finset.range (n + 1), f1 j) ^ 3

end

end A133050.P11601197557704315696

/-! ## A133050.P7883592615672915430

`record[A016047(n+1)^3]`
-/

namespace A133050.P7883592615672915430
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016047 (n + 1) ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A133050.P7883592615672915430

/-!
# A133051: Squares of perfect numbers.

The programs for A133051, there is no canonical definition to state claims against.
-/

/-! ## A133051.P1939984823728510941

`A000396(n+1)²`
-/

namespace A133051.P1939984823728510941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000396 (n + 1) ^ 2

end

end A133051.P1939984823728510941

/-! ## A133051.P3666030317701296332

`A152953(n+1)²`
-/

namespace A133051.P3666030317701296332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152953 (n + 1) ^ 2

end

end A133051.P3666030317701296332

/-! ## A133051.P10525463479068260885

`A330837(n+1)/4`
-/

namespace A133051.P10525463479068260885
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A330837 (n + 1) : ℚ) / 4

end

end A133051.P10525463479068260885

/-! ## A133051.P10307129089753688257

`A330817(n+1)/8`
-/

namespace A133051.P10307129089753688257
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A330817 (n + 1) : ℚ) / 8

end

end A133051.P10307129089753688257

/-! ## A133051.P4729847413814552002

`Δ[A185351(2^n)]²`
-/

namespace A133051.P4729847413814552002
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185351 (2 ^ n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2

end

end A133051.P4729847413814552002

/-!
# A133052: Cubes of perfect numbers.

The programs for A133052, there is no canonical definition to state claims against.
-/

/-! ## A133052.P1369919768251917978

`A000396(n+1)^3`
-/

namespace A133052.P1369919768251917978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000396 (n + 1) ^ 3

end

end A133052.P1369919768251917978

/-! ## A133052.P18271315336927861304

`A152953(n+1)^3`
-/

namespace A133052.P18271315336927861304
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152953 (n + 1) ^ 3

end

end A133052.P18271315336927861304

/-! ## A133052.P10270972949906510846

`Δ[A185351(2^n)]^3`
-/

namespace A133052.P10270972949906510846
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185351 (2 ^ n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 3

end

end A133052.P10270972949906510846

/-! ## A133052.P7648244771401026636

`(A135627(n+1)+1)^3`
-/

namespace A133052.P7648244771401026636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A135627 (n + 1) + 1) ^ 3

end

end A133052.P7648244771401026636

/-!
# A133053: Squares of Motzkin numbers.

The programs for A133053, the canonical program `A133053.P7872907574992418741` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A133053 has offset 0).

The definition of A133053 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A133053.P7872907574992418741

`A001006(n)²`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A133053

/-- `A001006(n)²` -/
def P7872907574992418741.Spec : Prop :=
  ∀ n, P7872907574992418741.a n = A133053 n

theorem P7872907574992418741.correct : P7872907574992418741.Spec := by
  intro n
  simp only [A133053]

end A133053

/-! ## A133053.P17442137707416412140

`∑{#}[n, 1/(#+1)*C(#+1, n-#+1)*C(n, #)]²`
-/

namespace A133053.P17442137707416412140
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (∑ k ∈ Finset.range (f1 n + 1), 1 / (k + 1 : ℚ) * (Nat.choose (k + 1) ((n : ℤ) - (k : ℤ) + 1).toNat : ℚ) * (Nat.choose n k : ℚ)) ^ 2

end

end A133053.P17442137707416412140

namespace A133053

/-- `∑{#}[n, 1/(#+1)*C(#+1, n-#+1)*C(n, #)]²` -/
def P17442137707416412140.Spec : Prop :=
  ∀ n, P17442137707416412140.a n = (A133053 n : ℚ)

end A133053

/-! ## A133053.P1507299879906206263

`∑{#}[n, 1/(#+1)*C(#+1, n-#+1)*C(n, #)]^2`
-/

namespace A133053.P1507299879906206263
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (∑ k ∈ Finset.range (f1 n + 1), 1 / (k + 1 : ℚ) * (Nat.choose (k + 1) ((n : ℤ) - (k : ℤ) + 1).toNat : ℚ) * (Nat.choose n k : ℚ)) ^ 2

end

end A133053.P1507299879906206263

namespace A133053

/-- `∑{#}[n, 1/(#+1)*C(#+1, n-#+1)*C(n, #)]^2` -/
def P1507299879906206263.Spec : Prop :=
  ∀ n, P1507299879906206263.a n = (A133053 n : ℚ)

end A133053

/-! ## A133053.P12276673083940426961

`A064189(∑[n])²`
-/

namespace A133053.P12276673083940426961
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064189 (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A133053.P12276673083940426961

namespace A133053

/-- `A064189(∑[n])²` -/
def P12276673083940426961.Spec : Prop :=
  ∀ n, P12276673083940426961.a n = A133053 n

end A133053

/-! ## A133053.P15539675848984774661

`A064191(∑[n])²`
-/

namespace A133053.P15539675848984774661
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064191 (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A133053.P15539675848984774661

namespace A133053

/-- `A064191(∑[n])²` -/
def P15539675848984774661.Spec : Prop :=
  ∀ n, P15539675848984774661.a n = A133053 n

end A133053

/-! ## A133053.P13027146859921672130

`A064645(∑[n])²`
-/

namespace A133053.P13027146859921672130
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064645 (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A133053.P13027146859921672130

namespace A133053

/-- `A064645(∑[n])²` -/
def P13027146859921672130.Spec : Prop :=
  ∀ n, P13027146859921672130.a n = A133053 n

end A133053

/-! ## A133053.P16934463069756889370

`A144025(∑[n])²`
-/

namespace A133053.P16934463069756889370
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144025 (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A133053.P16934463069756889370

namespace A133053

/-- `A144025(∑[n])²` -/
def P16934463069756889370.Spec : Prop :=
  ∀ n, P16934463069756889370.a n = A133053 n

end A133053

/-! ## A133053.P1419978474270447727

`Δ[A097332(n)]²`
-/

namespace A133053.P1419978474270447727
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097332 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2

end

end A133053.P1419978474270447727

namespace A133053

/-- `Δ[A097332(n)]²` -/
def P1419978474270447727.Spec : Prop :=
  ∀ n, P1419978474270447727.a n = A133053 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P1419978474270447727.correct : P1419978474270447727.Spec := by
  sequence_tactic Tactics.window7_closers_references [A133053] [A133053.P1419978474270447727.f1, A133053.P1419978474270447727.a, A133053.P7872907574992418741.a] [A001006, A001006.P11199602840237397285.a, A097332, A097332.P7595539259687864480.f1, A097332.P7595539259687864480.a]

end A133053

/-! ## A133053.P8075058762319921949

`A166587(n+1)²`
-/

namespace A133053.P8075058762319921949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166587 (n + 1) ^ 2

end

end A133053.P8075058762319921949

namespace A133053

/-- `A166587(n+1)²` -/
def P8075058762319921949.Spec : Prop :=
  ∀ n, P8075058762319921949.a n = A133053 n

end A133053

/-! ## A133053.P2692772666070552577

`A086246(n+2)²`
-/

namespace A133053.P2692772666070552577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086246 (n + 2) ^ 2

end

end A133053.P2692772666070552577

namespace A133053

/-- `A086246(n+2)²` -/
def P2692772666070552577.Spec : Prop :=
  ∀ n, P2692772666070552577.a n = A133053 n

end A133053

/-! ## A133053.P357212968213800722

`A168049(n+2)²`
-/

namespace A133053.P357212968213800722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168049 (n + 2) ^ 2

end

end A133053.P357212968213800722

namespace A133053

/-- `A168049(n+2)²` -/
def P357212968213800722.Spec : Prop :=
  ∀ n, P357212968213800722.a n = A133053 n

end A133053

/-! ## A133053.P4473289796230093660

`A168051(n+2)²`
-/

namespace A133053.P4473289796230093660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168051 (n + 2) ^ 2

end

end A133053.P4473289796230093660

namespace A133053

/-- `A168051(n+2)²` -/
def P4473289796230093660.Spec : Prop :=
  ∀ n, P4473289796230093660.a n = A133053 n

end A133053

/-! ## A133053.P12134385851425809192

`A292440(n+2)²`
-/

namespace A133053.P12134385851425809192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292440 (n + 2) ^ 2

end

end A133053.P12134385851425809192

namespace A133053

/-- `A292440(n+2)²` -/
def P12134385851425809192.Spec : Prop :=
  ∀ n, P12134385851425809192.a n = A133053 n

end A133053

/-! ## A133053.P15509483897375868147

`A396585(∑[n]+n)`
-/

namespace A133053.P15509483897375868147
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396585 (∑ j ∈ Finset.range (n + 1), f1 j + n)

end

end A133053.P15509483897375868147

namespace A133053

/-- `A396585(∑[n]+n)` -/
def P15509483897375868147.Spec : Prop :=
  ∀ n, P15509483897375868147.a n = A133053 n

end A133053

/-! ## A133053.P16392505871953705956

`∏[ratio[A166587(n)]²]`
-/

namespace A133053.P16392505871953705956
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166587 n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((f2 (n + 1) : ℚ) / (f2 n : ℚ)) ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A133053.P16392505871953705956

namespace A133053

/-- `∏[ratio[A166587(n)]²]` -/
def P16392505871953705956.Spec : Prop :=
  ∀ n, P16392505871953705956.a n = (A133053 n : ℚ)

end A133053

/-! ## A133053.P17521694244687140753

`A091187(∑[n+1])²`
-/

namespace A133053.P17521694244687140753
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091187 (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A133053.P17521694244687140753

namespace A133053

/-- `A091187(∑[n+1])²` -/
def P17521694244687140753.Spec : Prop :=
  ∀ n, P17521694244687140753.a n = A133053 n

end A133053

/-! ## A133053.P12642003273269710120

`A091836(∑[n+1])²`
-/

namespace A133053.P12642003273269710120
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091836 (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A133053.P12642003273269710120

namespace A133053

/-- `A091836(∑[n+1])²` -/
def P12642003273269710120.Spec : Prop :=
  ∀ n, P12642003273269710120.a n = A133053 n

end A133053

/-! ## A133053.P4656912066539854337

`A091869(∑[n]+1)²`
-/

namespace A133053.P4656912066539854337
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091869 (∑ j ∈ Finset.range (n + 1), f1 j + 1) ^ 2

end

end A133053.P4656912066539854337

namespace A133053

/-- `A091869(∑[n]+1)²` -/
def P4656912066539854337.Spec : Prop :=
  ∀ n, P4656912066539854337.a n = A133053 n

end A133053

/-! ## A133053.P17934018254579503526

`A136537(∑[n]+1)²`
-/

namespace A133053.P17934018254579503526
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136537 (∑ j ∈ Finset.range (n + 1), f1 j + 1) ^ 2

end

end A133053.P17934018254579503526

namespace A133053

/-- `A136537(∑[n]+1)²` -/
def P17934018254579503526.Spec : Prop :=
  ∀ n, P17934018254579503526.a n = A133053 n

end A133053

/-! ## A133053.P17826337505006404493

`A136787(∑[n]+1)²`
-/

namespace A133053.P17826337505006404493
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136787 (∑ j ∈ Finset.range (n + 1), f1 j + 1) ^ 2

end

end A133053.P17826337505006404493

namespace A133053

/-- `A136787(∑[n]+1)²` -/
def P17826337505006404493.Spec : Prop :=
  ∀ n, P17826337505006404493.a n = A133053 n

end A133053

/-!
# A133054: Cubes of Motzkin numbers.

The programs for A133054, the canonical program `A133054.P4983043306368321640` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A133054 has offset 0).

The definition of A133054 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A133054.P4983043306368321640

`A001006(n)^3`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A133054

/-- `A001006(n)^3` -/
def P4983043306368321640.Spec : Prop :=
  ∀ n, P4983043306368321640.a n = A133054 n

theorem P4983043306368321640.correct : P4983043306368321640.Spec := by
  intro n
  simp only [A133054]

end A133054

/-! ## A133054.P11650245588258471129

`∑{#}[n, 1/(#+1)*C(#+1, n-#+1)*C(n, #)]^3`
-/

namespace A133054.P11650245588258471129
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (∑ k ∈ Finset.range (f1 n + 1), 1 / (k + 1 : ℚ) * (Nat.choose (k + 1) ((n : ℤ) - (k : ℤ) + 1).toNat : ℚ) * (Nat.choose n k : ℚ)) ^ 3

end

end A133054.P11650245588258471129

namespace A133054

/-- `∑{#}[n, 1/(#+1)*C(#+1, n-#+1)*C(n, #)]^3` -/
def P11650245588258471129.Spec : Prop :=
  ∀ n, P11650245588258471129.a n = (A133054 n : ℚ)

end A133054

/-! ## A133054.P5049253182515683548

`sqrt(A133053(n))^3`
-/

namespace A133054.P5049253182515683548
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A133053 n : ℝ) ^ 3

end

end A133054.P5049253182515683548

namespace A133054

/-- `sqrt(A133053(n))^3` -/
def P5049253182515683548.Spec : Prop :=
  ∀ n, P5049253182515683548.a n = (A133054 n : ℝ)

end A133054

/-! ## A133054.P10587185612801046367

`A064189(∑[n])^3`
-/

namespace A133054.P10587185612801046367
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064189 (∑ j ∈ Finset.range (n + 1), f1 j) ^ 3

end

end A133054.P10587185612801046367

namespace A133054

/-- `A064189(∑[n])^3` -/
def P10587185612801046367.Spec : Prop :=
  ∀ n, P10587185612801046367.a n = A133054 n

end A133054

/-! ## A133054.P6837949789526109183

`A064191(∑[n])^3`
-/

namespace A133054.P6837949789526109183
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064191 (∑ j ∈ Finset.range (n + 1), f1 j) ^ 3

end

end A133054.P6837949789526109183

namespace A133054

/-- `A064191(∑[n])^3` -/
def P6837949789526109183.Spec : Prop :=
  ∀ n, P6837949789526109183.a n = A133054 n

end A133054

/-! ## A133054.P17665066794179849406

`A064645(∑[n])^3`
-/

namespace A133054.P17665066794179849406
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064645 (∑ j ∈ Finset.range (n + 1), f1 j) ^ 3

end

end A133054.P17665066794179849406

namespace A133054

/-- `A064645(∑[n])^3` -/
def P17665066794179849406.Spec : Prop :=
  ∀ n, P17665066794179849406.a n = A133054 n

end A133054

/-! ## A133054.P16546024705309415820

`A144025(∑[n])^3`
-/

namespace A133054.P16546024705309415820
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144025 (∑ j ∈ Finset.range (n + 1), f1 j) ^ 3

end

end A133054.P16546024705309415820

namespace A133054

/-- `A144025(∑[n])^3` -/
def P16546024705309415820.Spec : Prop :=
  ∀ n, P16546024705309415820.a n = A133054 n

end A133054

/-! ## A133054.P1950376135959379825

`A258709(∑[n])^3`
-/

namespace A133054.P1950376135959379825
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258709 (∑ j ∈ Finset.range (n + 1), f1 j) ^ 3

end

end A133054.P1950376135959379825

namespace A133054

/-- `A258709(∑[n])^3` -/
def P1950376135959379825.Spec : Prop :=
  ∀ n, P1950376135959379825.a n = A133054 n

end A133054

/-! ## A133054.P16799730032625571226

`Δ[A097332(n)]^3`
-/

namespace A133054.P16799730032625571226
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097332 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 3

end

end A133054.P16799730032625571226

namespace A133054

/-- `Δ[A097332(n)]^3` -/
def P16799730032625571226.Spec : Prop :=
  ∀ n, P16799730032625571226.a n = A133054 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P16799730032625571226.correct : P16799730032625571226.Spec := by
  sequence_tactic Tactics.window7_closers_references [A133054] [A133054.P16799730032625571226.f1, A133054.P16799730032625571226.a, A133054.P4983043306368321640.a] [A001006, A001006.P11199602840237397285.a, A097332, A097332.P7595539259687864480.f1, A097332.P7595539259687864480.a]

end A133054

/-! ## A133054.P3555804523507841357

`A086246(n+2)^3`
-/

namespace A133054.P3555804523507841357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086246 (n + 2) ^ 3

end

end A133054.P3555804523507841357

namespace A133054

/-- `A086246(n+2)^3` -/
def P3555804523507841357.Spec : Prop :=
  ∀ n, P3555804523507841357.a n = A133054 n

end A133054

/-!
# A133059: Records in A133048.

The programs for A133059, there is no canonical definition to state claims against.
-/

/-! ## A133059.P11140409298434798927

`record[A133048(n)]`
-/

namespace A133059.P11140409298434798927
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133048 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A133059.P11140409298434798927

/-! ## A133059.P9116755577052012107

`record[A133500(A004086(n))]`
-/

namespace A133059.P9116755577052012107
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133500 (A004086 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A133059.P9116755577052012107

/-! ## A133059.P4570770713403618655

`A133048(A133134(1+n))`
-/

namespace A133059.P4570770713403618655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133048 (A133134 (1 + n)).toNat

end

end A133059.P4570770713403618655

/-! ## A133059.P14232013945581784839

`A133500(A004086(A133134(n+1)))`
-/

namespace A133059.P14232013945581784839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133500 (A004086 (A133134 (n + 1)).toNat).toNat

end

end A133059.P14232013945581784839

/-! ## A133059.P9950625871885646770

`record[A133500(A340479(n)-A007953(n))]`
-/

namespace A133059.P9950625871885646770
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133500 (A340479 n - A007953 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A133059.P9950625871885646770

/-! ## A133059.P8271574359167203237

`record[A133500(A160929(n+1)-A061205(n))]`
-/

namespace A133059.P8271574359167203237
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133500 (A160929 (n + 1) - A061205 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A133059.P8271574359167203237

/-!
# A133061: a(n) = 5*p^5 - 3*p^3 - 2*p^2, where p = prime(n).

The programs for A133061, the canonical program `A133061.P15010984610552863331` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A133061 has offset 1).

The definition of A133061 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A133061.P15010984610552863331

`A000040(n+1)²*(5*A000040(n+1)^3-3*A000040(n+1)-2)`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A133061

/-- `A000040(n+1)²*(5*A000040(n+1)^3-3*A000040(n+1)-2)` -/
def P15010984610552863331.Spec : Prop :=
  ∀ n, P15010984610552863331.a n = A133061 (n + 1)

theorem P15010984610552863331.correct : P15010984610552863331.Spec := by
  intro n
  simp only [A133061, Nat.add_sub_cancel]

end A133061

/-! ## A133061.P6463067667281600221

`A133062(n+1)-A069262(n+1)`
-/

namespace A133061.P6463067667281600221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133062 (n + 1) - A069262 (n + 1)

end

end A133061.P6463067667281600221

namespace A133061

/-- `A133062(n+1)-A069262(n+1)` -/
def P6463067667281600221.Spec : Prop :=
  ∀ n, P6463067667281600221.a n = A133061 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6463067667281600221.correct : P6463067667281600221.Spec := by
  intro n
  simp only [A133061, Nat.add_sub_cancel, A133061.P6463067667281600221.a, A133061.P15010984610552863331.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A069262, A069262.P1637468412186767431.a, A133062, A133062.P15933548885244344016.a, A001248, A001248.P16278241061688229202.a, A030078, A030078.P13819432151207990454.a, A050997, A050997.P5231147570234137425.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A133061

/-! ## A133061.P11311112662251733038

`A134630(p?[comp[n²]])`
-/

namespace A133061.P11311112662251733038
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134630 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A133061.P11311112662251733038

namespace A133061

/-- `A134630(p?[comp[n²]])` -/
def P11311112662251733038.Spec : Prop :=
  ∀ n, P11311112662251733038.a n = A133061 (n + 1)

end A133061

/-!
# A133062: a(n) = 5*p^5 - 3*p^3 + 2*p^2 with p = prime(n).

The programs for A133062, the canonical program `A133062.P15933548885244344016` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A133062 has offset 1).

The definition of A133062 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A133062.P15933548885244344016

`5*A050997(n+1)-3*A030078(n+1)+2*A001248(n+1)`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A133062

/-- `5*A050997(n+1)-3*A030078(n+1)+2*A001248(n+1)` -/
def P15933548885244344016.Spec : Prop :=
  ∀ n, P15933548885244344016.a n = A133062 (n + 1)

theorem P15933548885244344016.correct : P15933548885244344016.Spec := by
  intro n
  simp only [A133062, Nat.add_sub_cancel]

end A133062

/-! ## A133062.P17258159900105719139

`A134631(A000040(n+1))`
-/

namespace A133062.P17258159900105719139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134631 (A000040 (n + 1)).toNat

end

end A133062.P17258159900105719139

namespace A133062

/-- `A134631(A000040(n+1))` -/
def P17258159900105719139.Spec : Prop :=
  ∀ n, P17258159900105719139.a n = A133062 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17258159900105719139.correct : P17258159900105719139.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A133062] [A133062.P17258159900105719139.a, A133062.P15933548885244344016.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001248, A001248.P16278241061688229202.a, A030078, A030078.P13819432151207990454.a, A050997, A050997.P5231147570234137425.a, A134631, A134631.P12871885290913111396.a]

end A133062

/-! ## A133062.P2027306438874400178

`A133061(n+1)+A069262(n+1)`
-/

namespace A133062.P2027306438874400178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133061 (n + 1) + A069262 (n + 1)

end

end A133062.P2027306438874400178

namespace A133062

/-- `A133061(n+1)+A069262(n+1)` -/
def P2027306438874400178.Spec : Prop :=
  ∀ n, P2027306438874400178.a n = A133062 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2027306438874400178.correct : P2027306438874400178.Spec := by
  intro n
  simp only [A133062, Nat.add_sub_cancel, A133062.P2027306438874400178.a, A133062.P15933548885244344016.a, A001248, A001248.P16278241061688229202.a, A030078, A030078.P13819432151207990454.a, A050997, A050997.P5231147570234137425.a, A069262, A069262.P1637468412186767431.a, A133061, A133061.P15010984610552863331.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A133062

/-! ## A133062.P5203537623114143268

`A133061(n+1)+A100484(n+1)²`
-/

namespace A133062.P5203537623114143268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133061 (n + 1) + A100484 (n + 1) ^ 2

end

end A133062.P5203537623114143268

namespace A133062

/-- `A133061(n+1)+A100484(n+1)²` -/
def P5203537623114143268.Spec : Prop :=
  ∀ n, P5203537623114143268.a n = A133062 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5203537623114143268.correct : P5203537623114143268.Spec := by
  intro n
  simp only [A133062, Nat.add_sub_cancel, A133062.P5203537623114143268.a, A133062.P15933548885244344016.a, A001248, A001248.P16278241061688229202.a, A030078, A030078.P13819432151207990454.a, A050997, A050997.P5231147570234137425.a, A100484, A100484.P9678625670825099636.a, A133061, A133061.P15010984610552863331.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A133062

/-! ## A133062.P8015212565781934710

`A133061(n+1)+Δ[2*A007504(n)]²`
-/

namespace A133062.P8015212565781934710
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133061 (n + 1) + (f1 (n + 1) - f1 n) ^ 2

end

end A133062.P8015212565781934710

namespace A133062

/-- `A133061(n+1)+Δ[2*A007504(n)]²` -/
def P8015212565781934710.Spec : Prop :=
  ∀ n, P8015212565781934710.a n = A133062 (n + 1)

end A133062

/-! ## A133062.P12411807425223196217

`A133061(n+1)+(A001749(n+1)/2)²`
-/

namespace A133062.P12411807425223196217
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A133061 (n + 1) : ℚ) + ((A001749 (n + 1) : ℚ) / 2) ^ 2

end

end A133062.P12411807425223196217

namespace A133062

/-- `A133061(n+1)+(A001749(n+1)/2)²` -/
def P12411807425223196217.Spec : Prop :=
  ∀ n, P12411807425223196217.a n = (A133062 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P12411807425223196217.correct : P12411807425223196217.Spec := by
  intro n
  simp only [A133062, Nat.add_sub_cancel, A133062.P12411807425223196217.a, A133062.P15933548885244344016.a, A001248, A001248.P16278241061688229202.a, A001749, A001749.P16106244962881767471.a, A030078, A030078.P13819432151207990454.a, A050997, A050997.P5231147570234137425.a, A133061, A133061.P15010984610552863331.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A133062

/-! ## A133062.P9956944997491888106

`A133061(n+1)+(2*A008578(n+2))²`
-/

namespace A133062.P9956944997491888106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133061 (n + 1) + (2 * A008578 (n + 2)) ^ 2

end

end A133062.P9956944997491888106

namespace A133062

/-- `A133061(n+1)+(2*A008578(n+2))²` -/
def P9956944997491888106.Spec : Prop :=
  ∀ n, P9956944997491888106.a n = A133062 (n + 1)

end A133062

/-! ## A133062.P15648949868301379473

`A134631(p?[comp[n²]])`
-/

namespace A133062.P15648949868301379473
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134631 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A133062.P15648949868301379473

namespace A133062

/-- `A134631(p?[comp[n²]])` -/
def P15648949868301379473.Spec : Prop :=
  ∀ n, P15648949868301379473.a n = A133062 (n + 1)

end A133062

/-! ## A133062.P5022256307555496816

`A133061(n+1)+A016742(Δ[A007504(n)])`
-/

namespace A133062.P5022256307555496816
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133061 (n + 1) + A016742 (f1 (n + 1) - f1 n).toNat

end

end A133062.P5022256307555496816

namespace A133062

/-- `A133061(n+1)+A016742(Δ[A007504(n)])` -/
def P5022256307555496816.Spec : Prop :=
  ∀ n, P5022256307555496816.a n = A133062 (n + 1)

end A133062

/-! ## A133062.P5552960701204702895

`A133092(2*A008578(n+2))+A133061(n+1)`
-/

namespace A133062.P5552960701204702895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133092 (2 * A008578 (n + 2)).toNat + A133061 (n + 1)

end

end A133062.P5552960701204702895

namespace A133062

/-- `A133092(2*A008578(n+2))+A133061(n+1)` -/
def P5552960701204702895.Spec : Prop :=
  ∀ n, P5552960701204702895.a n = A133062 (n + 1)

end A133062

/-! ## A133062.P6253208396472356602

`A133061(n+1)+A002620(A001749(n+1))`
-/

namespace A133062.P6253208396472356602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133061 (n + 1) + A002620 (A001749 (n + 1)).toNat

end

end A133062.P6253208396472356602

namespace A133062

/-- `A133061(n+1)+A002620(A001749(n+1))` -/
def P6253208396472356602.Spec : Prop :=
  ∀ n, P6253208396472356602.a n = A133062 (n + 1)

end A133062

/-!
# A133063: a(n) = 5*p^5 + 3*p^3 - 2*p^2, where p = prime(n).

The programs for A133063, the canonical program `A133063.P14722075949095302829` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A133063 has offset 1).

The definition of A133063 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A133063.P14722075949095302829

`A000040(n+1)²*(5*A000040(n+1)^3+3*A000040(n+1)-2)`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A133063

/-- `A000040(n+1)²*(5*A000040(n+1)^3+3*A000040(n+1)-2)` -/
def P14722075949095302829.Spec : Prop :=
  ∀ n, P14722075949095302829.a n = A133063 (n + 1)

theorem P14722075949095302829.correct : P14722075949095302829.Spec := by
  intro n
  simp only [A133063, Nat.add_sub_cancel]

end A133063

/-! ## A133063.P14083284110955826098

`A133064(n+1)-A069262(n+1)`
-/

namespace A133063.P14083284110955826098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133064 (n + 1) - A069262 (n + 1)

end

end A133063.P14083284110955826098

namespace A133063

/-- `A133064(n+1)-A069262(n+1)` -/
def P14083284110955826098.Spec : Prop :=
  ∀ n, P14083284110955826098.a n = A133063 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14083284110955826098.correct : P14083284110955826098.Spec := by
  intro n
  simp only [A133063, Nat.add_sub_cancel, A133063.P14083284110955826098.a, A133063.P14722075949095302829.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A069262, A069262.P1637468412186767431.a, A133064, A133064.P314926033204113684.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A133063

/-! ## A133063.P4919361275561248401

`A134632(p?[comp[n²]])`
-/

namespace A133063.P4919361275561248401
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134632 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A133063.P4919361275561248401

namespace A133063

/-- `A134632(p?[comp[n²]])` -/
def P4919361275561248401.Spec : Prop :=
  ∀ n, P4919361275561248401.a n = A133063 (n + 1)

end A133063

/-!
# A133064: a(n) = 5*p^5 + 3*p^3 + 2*p^2, where p = prime(n).

The programs for A133064, the canonical program `A133064.P314926033204113684` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A133064 has offset 1).

The definition of A133064 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A133064.P314926033204113684

`5*A000040(n+1)^5+3*A000040(n+1)^3+2*A000040(n+1)²`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A133064

/-- `5*A000040(n+1)^5+3*A000040(n+1)^3+2*A000040(n+1)²` -/
def P314926033204113684.Spec : Prop :=
  ∀ n, P314926033204113684.a n = A133064 (n + 1)

theorem P314926033204113684.correct : P314926033204113684.Spec := by
  intro n
  simp only [A133064, Nat.add_sub_cancel]

end A133064

/-! ## A133064.P15561533441445075181

`A133063(n+1)+A069262(n+1)`
-/

namespace A133064.P15561533441445075181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133063 (n + 1) + A069262 (n + 1)

end

end A133064.P15561533441445075181

namespace A133064

/-- `A133063(n+1)+A069262(n+1)` -/
def P15561533441445075181.Spec : Prop :=
  ∀ n, P15561533441445075181.a n = A133064 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15561533441445075181.correct : P15561533441445075181.Spec := by
  intro n
  simp only [A133064, Nat.add_sub_cancel, A133064.P15561533441445075181.a, A133064.P314926033204113684.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A069262, A069262.P1637468412186767431.a, A133063, A133063.P14722075949095302829.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A133064

/-! ## A133064.P4650486124001814594

`A134633(p?[comp[n²]])`
-/

namespace A133064.P4650486124001814594
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134633 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A133064.P4650486124001814594

namespace A133064

/-- `A134633(p?[comp[n²]])` -/
def P4650486124001814594.Spec : Prop :=
  ∀ n, P4650486124001814594.a n = A133064 (n + 1)

end A133064

/-!
# A133067: Perfect numbers divided by 2, minus 1.

The programs for A133067, there is no canonical definition to state claims against.
-/

/-! ## A133067.P10661903873120979026

`A000396(n+1)/2-1`
-/

namespace A133067.P10661903873120979026
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000396 (n + 1) : ℚ) / 2 - 1

end

end A133067.P10661903873120979026

/-! ## A133067.P13106520320113311746

`A133028(1+n)-1`
-/

namespace A133067.P13106520320113311746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133028 (1 + n) - 1

end

end A133067.P13106520320113311746

/-! ## A133067.P9945784069219107785

`floor(A135627(n+1)/2)`
-/

namespace A133067.P9945784069219107785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A135627 (n + 1) : ℚ) / 2⌋

end

end A133067.P9945784069219107785

/-! ## A133067.P11412719767304129352

`(A135629(n+1)-3)/2`
-/

namespace A133067.P11412719767304129352
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A135629 (n + 1) - 3 : ℚ) / 2

end

end A133067.P11412719767304129352

/-! ## A133067.P15979669627272484914

`A139256(n+1)/4-1`
-/

namespace A133067.P15979669627272484914
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A139256 (n + 1) : ℚ) / 4 - 1

end

end A133067.P15979669627272484914

/-!
# A133068: Number of surjections from an n-element set to an eight-element set.

The programs for A133068, there is no canonical definition to state claims against.
-/

/-! ## A133068.P1527755828331275466

`A131689(eq[8, A002262(n)])`
-/

namespace A133068.P1527755828331275466
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131689 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A133068.P1527755828331275466

/-! ## A133068.P826391520240889550

`A019538(A000096(n+6)+9)`
-/

namespace A133068.P826391520240889550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019538 (A000096 (n + 6) + 9).toNat

end

end A133068.P826391520240889550

/-!
# A133069: Successive digits of twin primes A001097.

The programs for A133069, there is no canonical definition to state claims against.
-/

/-! ## A133069.P13120273300658896488

`A033308(∏{p}[n+1, #*val(n+1, #)]^A261494(n))`
-/

namespace A133069.P13120273300658896488
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033308 (SequenceMachineLib.roundAway (((∏ p ∈ Nat.primeFactors (f1 n), p * SequenceMachineLib.valuation (n + 1) p : ℕ) : ℚ) ^ (A261494 n : ℤ))).toNat

end

end A133069.P13120273300658896488

/-!
# A133070: a(n) = n^5 - n^3 - n^2.

The programs for A133070, the canonical program `A133070.P9643557693333248287` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A133070 has offset 0).

The definition of A133070 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n^5-n^3-n²` (program `A133070.P9643557693333248287`, by `A133070.P9643557693333248287.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A133070.P9643557693333248287

`n^5-n^3-n²`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A133070

/-- `n^5-n^3-n²` -/
def P9643557693333248287.Spec : Prop :=
  ∀ n, P9643557693333248287.a n = A133070 n

theorem P9643557693333248287.correct : P9643557693333248287.Spec := by
  intro n
  simp only [A133070]

end A133070

/-! ## A133070.P12316978553126660285

`ogf((-x+26x^2+72x^3+22x^4+x^5)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`
-/

namespace A133070.P12316978553126660285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, -1, 26, 72, 22, 1] [1, -6, 15, -20, 15, -6, 1] n

end

end A133070.P12316978553126660285

namespace A133070

/-- `ogf((-x+26x^2+72x^3+22x^4+x^5)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P12316978553126660285.Spec : Prop :=
  ∀ n, P12316978553126660285.a n = A133070 n

/-- Found by the tactic `generating_function`. -/
theorem P12316978553126660285.correct : P12316978553126660285.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A133070, Nat.add_sub_cancel, A133070.P12316978553126660285.a, A133070.P9643557693333248287.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A133070

/-! ## A133070.P8817939597322893794

`(2*C(n², 2)-n)*n`
-/

namespace A133070.P8817939597322893794
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 * Nat.choose (n ^ 2) 2 : ℤ) - (n : ℤ)) * (n : ℤ)

end

end A133070.P8817939597322893794

namespace A133070

/-- `(2*C(n², 2)-n)*n` -/
def P8817939597322893794.Spec : Prop :=
  ∀ n, P8817939597322893794.a n = A133070 n

/-- Found by the tactic `unfold_references`. -/
theorem P8817939597322893794.correct : P8817939597322893794.Spec := by
  intro n
  simp only [A133070, Nat.add_sub_cancel, A133070.P8817939597322893794.a, A133070.P9643557693333248287.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A133070

/-! ## A133070.P16569728367651974617

`(xor(n, -1)+n^3)*n²`
-/

namespace A133070.P16569728367651974617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.xor (n : ℤ) (-1) + (n ^ 3 : ℤ)) * (n ^ 2 : ℤ)

end

end A133070.P16569728367651974617

namespace A133070

/-- `(xor(n, -1)+n^3)*n²` -/
def P16569728367651974617.Spec : Prop :=
  ∀ n, P16569728367651974617.a n = A133070 n

end A133070

/-! ## A133070.P16505088101669074046

`(n^4-lcm(n, n+1))*n`
-/

namespace A133070.P16505088101669074046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n ^ 4 : ℤ) - (Nat.lcm n (n + 1) : ℤ)) * (n : ℤ)

end

end A133070.P16505088101669074046

namespace A133070

/-- `(n^4-lcm(n, n+1))*n` -/
def P16505088101669074046.Spec : Prop :=
  ∀ n, P16505088101669074046.a n = A133070 n

end A133070

/-! ## A133070.P11969564283415976542

`(Δ[C(n, 2)²]+xor(n, -1))*n²`
-/

namespace A133070.P11969564283415976542
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2 ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ) + Int.xor (n : ℤ) (-1)) * (n ^ 2 : ℤ)

end

end A133070.P11969564283415976542

namespace A133070

/-- `(Δ[C(n, 2)²]+xor(n, -1))*n²` -/
def P11969564283415976542.Spec : Prop :=
  ∀ n, P11969564283415976542.a n = A133070 n

end A133070

/-! ## A133070.P5542967745871150193

`(A061600(n)-2)*n²`
-/

namespace A133070.P5542967745871150193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A061600 n - 2) * (n ^ 2 : ℤ)

end

end A133070.P5542967745871150193

namespace A133070

/-- `(A061600(n)-2)*n²` -/
def P5542967745871150193.Spec : Prop :=
  ∀ n, P5542967745871150193.a n = A133070 n

/-- Found by the tactic `unfold_references`. -/
theorem P5542967745871150193.correct : P5542967745871150193.Spec := by
  intro n
  simp only [A133070, Nat.add_sub_cancel, A133070.P5542967745871150193.a, A133070.P9643557693333248287.a, A061600, A061600.P13083965175721826489.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A133070

/-! ## A133070.P13581298036906428471

`(A058895(n)-n²)*n`
-/

namespace A133070.P13581298036906428471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A058895 n - (n ^ 2 : ℤ)) * (n : ℤ)

end

end A133070.P13581298036906428471

namespace A133070

/-- `(A058895(n)-n²)*n` -/
def P13581298036906428471.Spec : Prop :=
  ∀ n, P13581298036906428471.a n = A133070 n

/-- Found by the tactic `unfold_references`. -/
theorem P13581298036906428471.correct : P13581298036906428471.Spec := by
  intro n
  simp only [A133070, Nat.add_sub_cancel, A133070.P13581298036906428471.a, A133070.P9643557693333248287.a, A058895, A058895.P10446550936280251212.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A133070

/-! ## A133070.P13842219064896337937

`n*(A060886(n)-(n+1))`
-/

namespace A133070.P13842219064896337937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A060886 n - (n + 1 : ℤ))

end

end A133070.P13842219064896337937

namespace A133070

/-- `n*(A060886(n)-(n+1))` -/
def P13842219064896337937.Spec : Prop :=
  ∀ n, P13842219064896337937.a n = A133070 n

/-- Found by the tactic `unfold_references`. -/
theorem P13842219064896337937.correct : P13842219064896337937.Spec := by
  intro n
  simp only [A133070, Nat.add_sub_cancel, A133070.P13842219064896337937.a, A133070.P9643557693333248287.a, A060886, A060886.P3465628418501274115.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A133070

/-! ## A133070.P14292560812106012733

`(n^4-A002378(n))*n`
-/

namespace A133070.P14292560812106012733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n ^ 4 : ℤ) - A002378 n) * (n : ℤ)

end

end A133070.P14292560812106012733

namespace A133070

/-- `(n^4-A002378(n))*n` -/
def P14292560812106012733.Spec : Prop :=
  ∀ n, P14292560812106012733.a n = A133070 n

/-- Found by the tactic `unfold_references`. -/
theorem P14292560812106012733.correct : P14292560812106012733.Spec := by
  intro n
  simp only [A133070, Nat.add_sub_cancel, A133070.P14292560812106012733.a, A133070.P9643557693333248287.a, A002378, A002378.P6342434596694243671.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A133070

/-! ## A133070.P12857908976551931569

`(A000578(n)-(n+1))*n²`
-/

namespace A133070.P12857908976551931569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000578 n - (n + 1 : ℤ)) * (n ^ 2 : ℤ)

end

end A133070.P12857908976551931569

namespace A133070

/-- `(A000578(n)-(n+1))*n²` -/
def P12857908976551931569.Spec : Prop :=
  ∀ n, P12857908976551931569.a n = A133070 n

/-- Found by the tactic `unfold_references`. -/
theorem P12857908976551931569.correct : P12857908976551931569.Spec := by
  intro n
  simp only [A133070, Nat.add_sub_cancel, A133070.P12857908976551931569.a, A133070.P9643557693333248287.a, A000578, A000578.P12162961755414704816.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A133070

/-! ## A133070.P13224473594720108446

`(n*A000290(n)-(n+1))*A000290(n)`
-/

namespace A133070.P13224473594720108446
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * A000290 n - (n + 1 : ℤ)) * A000290 n

end

end A133070.P13224473594720108446

namespace A133070

/-- `(n*A000290(n)-(n+1))*A000290(n)` -/
def P13224473594720108446.Spec : Prop :=
  ∀ n, P13224473594720108446.a n = A133070 n

/-- Found by the tactic `unfold_references`. -/
theorem P13224473594720108446.correct : P13224473594720108446.Spec := by
  intro n
  simp only [A133070, Nat.add_sub_cancel, A133070.P13224473594720108446.a, A133070.P9643557693333248287.a, A000290, A000290.P12206242496348924484.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A133070

/-!
# A133071: a(n) = n^5 - n^3 + n^2.

The programs for A133071, the canonical program `A133071.P1834428480365453793` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A133071 has offset 0).

The definition of A133071 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n^5-n^3+n²` (program `A133071.P1834428480365453793`, by `A133071.P1834428480365453793.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A133071.P1834428480365453793

`n^5-n^3+n²`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A133071

/-- `n^5-n^3+n²` -/
def P1834428480365453793.Spec : Prop :=
  ∀ n, P1834428480365453793.a n = A133071 n

theorem P1834428480365453793.correct : P1834428480365453793.Spec := by
  intro n
  simp only [A133071]

end A133071

/-! ## A133071.P2922822913233760175

`ogf((x+22x^2+72x^3+26x^4-x^5)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`
-/

namespace A133071.P2922822913233760175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 22, 72, 26, -1] [1, -6, 15, -20, 15, -6, 1] n

end

end A133071.P2922822913233760175

namespace A133071

/-- `ogf((x+22x^2+72x^3+26x^4-x^5)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P2922822913233760175.Spec : Prop :=
  ∀ n, P2922822913233760175.a n = A133071 n

/-- Found by the tactic `generating_function`. -/
theorem P2922822913233760175.correct : P2922822913233760175.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A133071, Nat.add_sub_cancel, A133071.P2922822913233760175.a, A133071.P1834428480365453793.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A133071

/-! ## A133071.P13412281546175871791

`(2*C(n², 2)+n)*n`
-/

namespace A133071.P13412281546175871791
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * Nat.choose (n ^ 2) 2 + n) * n

end

end A133071.P13412281546175871791

namespace A133071

/-- `(2*C(n², 2)+n)*n` -/
def P13412281546175871791.Spec : Prop :=
  ∀ n, (P13412281546175871791.a n : ℤ) = A133071 n

/-- Found by the tactic `unfold_references`. -/
theorem P13412281546175871791.correct : P13412281546175871791.Spec := by
  intro n
  simp only [A133071, Nat.add_sub_cancel, A133071.P13412281546175871791.a, A133071.P1834428480365453793.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A133071

/-! ## A133071.P2088751939271397576

`lcm(n-1-n^3, n²)`
-/

namespace A133071.P2088751939271397576
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm ((n : ℤ) - 1 - (n ^ 3 : ℤ)) (n ^ 2 : ℤ)

end

end A133071.P2088751939271397576

namespace A133071

/-- `lcm(n-1-n^3, n²)` -/
def P2088751939271397576.Spec : Prop :=
  ∀ n, (P2088751939271397576.a n : ℤ) = A133071 n

end A133071

/-! ## A133071.P1164725748463893283

`n²*A061600(n)`
-/

namespace A133071.P1164725748463893283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) * A061600 n

end

end A133071.P1164725748463893283

namespace A133071

/-- `n²*A061600(n)` -/
def P1164725748463893283.Spec : Prop :=
  ∀ n, P1164725748463893283.a n = A133071 n

/-- Found by the tactic `unfold_references`. -/
theorem P1164725748463893283.correct : P1164725748463893283.Spec := by
  intro n
  simp only [A133071, Nat.add_sub_cancel, A133071.P1164725748463893283.a, A133071.P1834428480365453793.a, A061600, A061600.P13083965175721826489.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A133071

/-! ## A133071.P9394461774017785987

`abs(A045991(n)-n^5)`
-/

namespace A133071.P9394461774017785987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A045991 n - (n ^ 5 : ℤ)|

end

end A133071.P9394461774017785987

namespace A133071

/-- `abs(A045991(n)-n^5)` -/
def P9394461774017785987.Spec : Prop :=
  ∀ n, P9394461774017785987.a n = A133071 n

end A133071

/-! ## A133071.P16797504756256478615

`(A152618(n)+n²)*n²`
-/

namespace A133071.P16797504756256478615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A152618 n + (n ^ 2 : ℤ)) * (n ^ 2 : ℤ)

end

end A133071.P16797504756256478615

namespace A133071

/-- `(A152618(n)+n²)*n²` -/
def P16797504756256478615.Spec : Prop :=
  ∀ n, P16797504756256478615.a n = A133071 n

/-- Found by the tactic `unfold_references`. -/
theorem P16797504756256478615.correct : P16797504756256478615.Spec := by
  intro n
  simp only [A133071, Nat.add_sub_cancel, A133071.P16797504756256478615.a, A133071.P1834428480365453793.a, A152618, A152618.P5109371313770539411.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A133071

/-! ## A133071.P7375063240645412573

`n²*Δ[A289121(n+1)]`
-/

namespace A133071.P7375063240645412573
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289121 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) * (f1 (n + 1) - f1 n)

end

end A133071.P7375063240645412573

namespace A133071

/-- `n²*Δ[A289121(n+1)]` -/
def P7375063240645412573.Spec : Prop :=
  ∀ n, P7375063240645412573.a n = A133071 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7375063240645412573.correct : P7375063240645412573.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A133071] [A133071.P7375063240645412573.f1, A133071.P7375063240645412573.a, A133071.P1834428480365453793.a] [A289121, A289121.P17210554981846683123.a]

end A133071

/-!
# A133072: a(n) = n^5 + n^3 - n^2.

The programs for A133072, the canonical program `A133072.P17384567826697917406` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A133072 has offset 0).

The definition of A133072 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n^5+n^3-n²` (program `A133072.P17384567826697917406`, by `A133072.P17384567826697917406.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A133072.P17384567826697917406

`n^5+n^3-n²`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A133072

/-- `n^5+n^3-n²` -/
def P17384567826697917406.Spec : Prop :=
  ∀ n, P17384567826697917406.a n = A133072 n

theorem P17384567826697917406.correct : P17384567826697917406.Spec := by
  intro n
  simp only [A133072]

end A133072

/-! ## A133072.P14454555428254049648

`ogf((x+30x^2+60x^3+26x^4+3x^5)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`
-/

namespace A133072.P14454555428254049648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 30, 60, 26, 3] [1, -6, 15, -20, 15, -6, 1] n

end

end A133072.P14454555428254049648

namespace A133072

/-- `ogf((x+30x^2+60x^3+26x^4+3x^5)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P14454555428254049648.Spec : Prop :=
  ∀ n, P14454555428254049648.a n = A133072 n

/-- Found by the tactic `generating_function`. -/
theorem P14454555428254049648.correct : P14454555428254049648.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A133072, Nat.add_sub_cancel, A133072.P14454555428254049648.a, A133072.P17384567826697917406.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A133072

/-! ## A133072.P4438294614769753398

`(Δ[C(n, 2)²]+n-1)*n²`
-/

namespace A133072.P4438294614769753398
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2 ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ) + ((n : ℤ) - 1)) * (n ^ 2 : ℤ)

end

end A133072.P4438294614769753398

namespace A133072

/-- `(Δ[C(n, 2)²]+n-1)*n²` -/
def P4438294614769753398.Spec : Prop :=
  ∀ n, P4438294614769753398.a n = A133072 n

/-- Found by the tactic `unfold_references`. -/
theorem P4438294614769753398.correct : P4438294614769753398.Spec := by
  intro n
  simp only [A133072, Nat.add_sub_cancel, A133072.P4438294614769753398.f1, A133072.P4438294614769753398.a, A133072.P17384567826697917406.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A133072

/-! ## A133072.P16202413640452886522

`lcm(abs(1-n)+n*n², n²)`
-/

namespace A133072.P16202413640452886522
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (|1 - (n : ℤ)| + (n * n ^ 2 : ℤ)) (n ^ 2 : ℤ)

end

end A133072.P16202413640452886522

namespace A133072

/-- `lcm(abs(1-n)+n*n², n²)` -/
def P16202413640452886522.Spec : Prop :=
  ∀ n, (P16202413640452886522.a n : ℤ) = A133072 n

end A133072

/-! ## A133072.P10607039949588740333

`n*(∑{#}[1, C(n, #)²]*n-1)*n`
-/

namespace A133072.P10607039949588740333
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * ((((∑ k ∈ Finset.range (f1 n + 1), Nat.choose n k ^ 2) * n : ℕ) : ℤ) - 1) * (n : ℤ)

end

end A133072.P10607039949588740333

namespace A133072

/-- `n*(∑{#}[1, C(n, #)²]*n-1)*n` -/
def P10607039949588740333.Spec : Prop :=
  ∀ n, P10607039949588740333.a n = A133072 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10607039949588740333.correct : P10607039949588740333.Spec := by
  sequence_tactic Tactics.keepers_merged [A133072] [A133072.P10607039949588740333.f1, A133072.P10607039949588740333.a, A133072.P17384567826697917406.a] []

end A133072

/-! ## A133072.P12649892427912174005

`n*(A071253(n)-n)`
-/

namespace A133072.P12649892427912174005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A071253 n - (n : ℤ))

end

end A133072.P12649892427912174005

namespace A133072

/-- `n*(A071253(n)-n)` -/
def P12649892427912174005.Spec : Prop :=
  ∀ n, P12649892427912174005.a n = A133072 n

/-- Found by the tactic `unfold_references`. -/
theorem P12649892427912174005.correct : P12649892427912174005.Spec := by
  intro n
  simp only [A133072, Nat.add_sub_cancel, A133072.P12649892427912174005.a, A133072.P17384567826697917406.a, A071253, A071253.P8759095852449772691.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A133072

/-! ## A133072.P9104514914311829622

`(A034262(n)-1)*n²`
-/

namespace A133072.P9104514914311829622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A034262 n - 1) * (n ^ 2 : ℤ)

end

end A133072.P9104514914311829622

namespace A133072

/-- `(A034262(n)-1)*n²` -/
def P9104514914311829622.Spec : Prop :=
  ∀ n, P9104514914311829622.a n = A133072 n

/-- Found by the tactic `unfold_references`. -/
theorem P9104514914311829622.correct : P9104514914311829622.Spec := by
  intro n
  simp only [A133072, Nat.add_sub_cancel, A133072.P9104514914311829622.a, A133072.P17384567826697917406.a, A034262, A034262.P1986901683698587680.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A133072

/-! ## A133072.P6938881577237561061

`(A071568(n)-2)*n²`
-/

namespace A133072.P6938881577237561061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A071568 n - 2) * (n ^ 2 : ℤ)

end

end A133072.P6938881577237561061

namespace A133072

/-- `(A071568(n)-2)*n²` -/
def P6938881577237561061.Spec : Prop :=
  ∀ n, P6938881577237561061.a n = A133072 n

/-- Found by the tactic `unfold_references`. -/
theorem P6938881577237561061.correct : P6938881577237561061.Spec := by
  intro n
  simp only [A133072, Nat.add_sub_cancel, A133072.P6938881577237561061.a, A133072.P17384567826697917406.a, A071568, A071568.P7566850844924228464.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A133072

/-! ## A133072.P15306473938783061716

`n*(A059826(n)-(n+1))`
-/

namespace A133072.P15306473938783061716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A059826 n - (n + 1 : ℤ))

end

end A133072.P15306473938783061716

namespace A133072

/-- `n*(A059826(n)-(n+1))` -/
def P15306473938783061716.Spec : Prop :=
  ∀ n, P15306473938783061716.a n = A133072 n

/-- Found by the tactic `unfold_references`. -/
theorem P15306473938783061716.correct : P15306473938783061716.Spec := by
  intro n
  simp only [A133072, Nat.add_sub_cancel, A133072.P15306473938783061716.a, A133072.P17384567826697917406.a, A059826, A059826.P10107357562865888263.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A133072

/-! ## A133072.P9842730219554087007

`(A000578(n)+n-1)*n²`
-/

namespace A133072.P9842730219554087007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000578 n + ((n : ℤ) - 1)) * (n ^ 2 : ℤ)

end

end A133072.P9842730219554087007

namespace A133072

/-- `(A000578(n)+n-1)*n²` -/
def P9842730219554087007.Spec : Prop :=
  ∀ n, P9842730219554087007.a n = A133072 n

/-- Found by the tactic `unfold_references`. -/
theorem P9842730219554087007.correct : P9842730219554087007.Spec := by
  intro n
  simp only [A133072, Nat.add_sub_cancel, A133072.P9842730219554087007.a, A133072.P17384567826697917406.a, A000578, A000578.P12162961755414704816.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A133072

/-!
# A133073: a(n) = n^5 + n^3 + n^2.

The programs for A133073, the canonical program `A133073.P6249455800542436986` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A133073 has offset 0).

The definition of A133073 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n^5+n^3+n²` (program `A133073.P6249455800542436986`, by `A133073.P6249455800542436986.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A133073.P13114236104912960777

`n²*(n^3+n+1)`
-/

namespace A133073.P13114236104912960777
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 * (n ^ 3 + n + 1)

end

end A133073.P13114236104912960777

namespace A133073

/-- `n²*(n^3+n+1)` -/
def P13114236104912960777.Spec : Prop :=
  ∀ n, (P13114236104912960777.a n : ℤ) = A133073 n

/-- Found by the tactic `unfold_ring`. -/
theorem P13114236104912960777.correct : P13114236104912960777.Spec := by
  intro n
  simp only [A133073, Nat.add_sub_cancel, A133073.P13114236104912960777.a, A133073.P6249455800542436986.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A133073

/-! ## A133073.P6249455800542436986

`n^5+n^3+n²`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A133073

/-- `n^5+n^3+n²` -/
def P6249455800542436986.Spec : Prop :=
  ∀ n, (P6249455800542436986.a n : ℤ) = A133073 n

theorem P6249455800542436986.correct : P6249455800542436986.Spec := by
  intro n
  simp only [A133073]

end A133073

/-! ## A133073.P6187873348700916106

`ogf((3x+26x^2+60x^3+30x^4+x^5)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`
-/

namespace A133073.P6187873348700916106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 3, 26, 60, 30, 1] [1, -6, 15, -20, 15, -6, 1] n

end

end A133073.P6187873348700916106

namespace A133073

/-- `ogf((3x+26x^2+60x^3+30x^4+x^5)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P6187873348700916106.Spec : Prop :=
  ∀ n, P6187873348700916106.a n = A133073 n

/-- Found by the tactic `generating_function`. -/
theorem P6187873348700916106.correct : P6187873348700916106.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A133073, Nat.add_sub_cancel, A133073.P6187873348700916106.a, A133073.P6249455800542436986.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A133073

/-! ## A133073.P15087329882609947160

`lcm(n², A071568(n))`
-/

namespace A133073.P15087329882609947160
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (n ^ 2 : ℤ) (A071568 n)

end

end A133073.P15087329882609947160

namespace A133073

/-- `lcm(n², A071568(n))` -/
def P15087329882609947160.Spec : Prop :=
  ∀ n, (P15087329882609947160.a n : ℤ) = A133073 n

end A133073

/-! ## A133073.P10497461314852500663

`(5+A008531(n))*n²/5`
-/

namespace A133073.P10497461314852500663
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((5 + A008531 n) * (n ^ 2 : ℤ) : ℚ) / 5

end

end A133073.P10497461314852500663

namespace A133073

/-- `(5+A008531(n))*n²/5` -/
def P10497461314852500663.Spec : Prop :=
  ∀ n, P10497461314852500663.a n = (A133073 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P10497461314852500663.correct : P10497461314852500663.Spec := by
  sequence_tactic Tactics.window7_closers_references [A133073] [A133073.P10497461314852500663.a, A133073.P6249455800542436986.a] [A008531, A008531.P6720789752039949472.a]

end A133073

/-! ## A133073.P18403570749950607314

`lcm(A002522(n)*n+1, A000290(n))`
-/

namespace A133073.P18403570749950607314
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A002522 n * (n : ℤ) + 1) (A000290 n)

end

end A133073.P18403570749950607314

namespace A133073

/-- `lcm(A002522(n)*n+1, A000290(n))` -/
def P18403570749950607314.Spec : Prop :=
  ∀ n, (P18403570749950607314.a n : ℤ) = A133073 n

end A133073

/-!
# A133075: Divisors of 2000.

The programs for A133075, there is no canonical definition to state claims against.
-/

/-! ## A133075.P15149476261847442023

`A133020(A246079(n+1))`
-/

namespace A133075.P15149476261847442023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133020 (A246079 (n + 1)).toNat

end

end A133075.P15149476261847442023

/-! ## A133075.P11037768087154846809

`filter[A133020(n+1), A228039(#)]`
-/

namespace A133075.P11037768087154846809
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133020 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A228039 (f1 j).toNat = 1) n)

end

end A133075.P11037768087154846809

/-! ## A133075.P10738527815561000582

`∩[A133020(n+1), A171987(n+1)]`
-/

namespace A133075.P10738527815561000582
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133020 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171987 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A133075.P10738527815561000582

/-! ## A133075.P2538816635155862521

`∩[A133020(n+1), A335040(n+1)]`
-/

namespace A133075.P2538816635155862521
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133020 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335040 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A133075.P2538816635155862521

/-!
# A133078: Expansion of s(q)^4 in powers of q where s() is a cubic AGM function.

The programs for A133078, there is no canonical definition to state claims against.
-/

/-! ## A133078.P13422521350087821445

`∑{#}[n, A242874(#)*A242874(n-#)]`
-/

namespace A133078.P13422521350087821445
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A242874 k * A242874 (n - k)

end

end A133078.P13422521350087821445

/-!
# A133079: Expansion of f(x)^3 - 3 * x * f(x^9)^3 in powers of x^3 where f() is a Ramanujan theta function.

The programs for A133079, the canonical program `A133079.P11579559650557007468` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A133079 has offset 0).

The definition of A133079 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A116916, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A133079.P11579559650557007468

`(-1)^n*A116916(n)`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A133079

/-- `(-1)^n*A116916(n)` -/
def P11579559650557007468.Spec : Prop :=
  ∀ n, P11579559650557007468.a n = A133079 n

theorem P11579559650557007468.correct : P11579559650557007468.Spec := by
  intro n
  simp only [A133079]

end A133079

/-! ## A133079.P15610796948235488861

`A133089(3*n)`
-/

namespace A133079.P15610796948235488861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133089 (3 * n)

end

end A133079.P15610796948235488861

namespace A133079

/-- `A133089(3*n)` -/
def P15610796948235488861.Spec : Prop :=
  ∀ n, P15610796948235488861.a n = A133079 n

end A133079

/-! ## A133079.P4981336393515108378

`A204850(3*n)`
-/

namespace A133079.P4981336393515108378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204850 (3 * n)

end

end A133079.P4981336393515108378

namespace A133079

/-- `A204850(3*n)` -/
def P4981336393515108378.Spec : Prop :=
  ∀ n, P4981336393515108378.a n = A133079 n

end A133079

/-! ## A133079.P2175785176981417901

`A010815(n)*A178902(n)`
-/

namespace A133079.P2175785176981417901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010815 n * A178902 n

end

end A133079.P2175785176981417901

namespace A133079

/-- `A010815(n)*A178902(n)` -/
def P2175785176981417901.Spec : Prop :=
  ∀ n, P2175785176981417901.a n = A133079 n

end A133079

/-! ## A133079.P4267618317108721967

`A080332(n)*A121373(n)`
-/

namespace A133079.P4267618317108721967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080332 n * A121373 n

end

end A133079.P4267618317108721967

namespace A133079

/-- `A080332(n)*A121373(n)` -/
def P4267618317108721967.Spec : Prop :=
  ∀ n, P4267618317108721967.a n = A133079 n

end A133079

/-! ## A133079.P11998040555581863409

`A116916(n)*A133985(n)`
-/

namespace A133079.P11998040555581863409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116916 n * A133985 n

end

end A133079.P11998040555581863409

namespace A133079

/-- `A116916(n)*A133985(n)` -/
def P11998040555581863409.Spec : Prop :=
  ∀ n, P11998040555581863409.a n = A133079 n

end A133079

/-! ## A133079.P10853222322947536722

`A116916(n)/A033999(n)`
-/

namespace A133079.P10853222322947536722
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A116916 n : ℚ) / (A033999 n : ℚ)

end

end A133079.P10853222322947536722

namespace A133079

/-- `A116916(n)/A033999(n)` -/
def P10853222322947536722.Spec : Prop :=
  ∀ n, P10853222322947536722.a n = (A133079 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10853222322947536722.correct : P10853222322947536722.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A133079] [A133079.P10853222322947536722.a, A133079.P11579559650557007468.a] [A033999, A033999.P17703899380244199787.a, A116916, A116916.P8000741087611387261.a, A010816, A010816.P9990213171636561186.a, A198954, A198954.P2690440958221023727.a, A374157, A374157.P5715907988378515051.a, A053187, A053187.P5980113714214141663.a]

end A133079

/-! ## A133079.P11870788962604752044

`A010816(3*n)/(1-4/2)^n`
-/

namespace A133079.P11870788962604752044
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A010816 (3 * n) : ℚ) / (1 - (4 : ℚ) / 2) ^ n

end

end A133079.P11870788962604752044

namespace A133079

/-- `A010816(3*n)/(1-4/2)^n` -/
def P11870788962604752044.Spec : Prop :=
  ∀ n, P11870788962604752044.a n = (A133079 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11870788962604752044.correct : P11870788962604752044.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A133079] [A133079.P11870788962604752044.a, A133079.P11579559650557007468.a] [A010816, A010816.P9990213171636561186.a, A116916, A116916.P8000741087611387261.a, A198954, A198954.P2690440958221023727.a, A374157, A374157.P5715907988378515051.a, A053187, A053187.P5980113714214141663.a]

end A133079

/-! ## A133079.P17040398845240799693

`A010816(3*n)*A106459(3*n)`
-/

namespace A133079.P17040398845240799693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010816 (3 * n) * A106459 (3 * n)

end

end A133079.P17040398845240799693

namespace A133079

/-- `A010816(3*n)*A106459(3*n)` -/
def P17040398845240799693.Spec : Prop :=
  ∀ n, P17040398845240799693.a n = A133079 n

end A133079

/-! ## A133079.P9762273763788284827

`A010816(3*n)*A133988(3*n)`
-/

namespace A133079.P9762273763788284827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010816 (3 * n) * A133988 (3 * n)

end

end A133079.P9762273763788284827

namespace A133079

/-- `A010816(3*n)*A133988(3*n)` -/
def P9762273763788284827.Spec : Prop :=
  ∀ n, P9762273763788284827.a n = A133079 n

end A133079

/-! ## A133079.P15362793000939122373

`A117440(3*n)*A198954(3*n)`
-/

namespace A133079.P15362793000939122373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117440 (3 * n) * A198954 (3 * n)

end

end A133079.P15362793000939122373

namespace A133079

/-- `A117440(3*n)*A198954(3*n)` -/
def P15362793000939122373.Spec : Prop :=
  ∀ n, P15362793000939122373.a n = A133079 n

end A133079

/-! ## A133079.P1970551333113849490

`A198954(3*n)*A206831(3*n)`
-/

namespace A133079.P1970551333113849490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198954 (3 * n) * A206831 (3 * n)

end

end A133079.P1970551333113849490

namespace A133079

/-- `A198954(3*n)*A206831(3*n)` -/
def P1970551333113849490.Spec : Prop :=
  ∀ n, P1970551333113849490.a n = A133079 n

end A133079

/-! ## A133079.P11217585676577676760

`A134756(n)*A199918(n)`
-/

namespace A133079.P11217585676577676760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134756 n * A199918 n

end

end A133079.P11217585676577676760

namespace A133079

/-- `A134756(n)*A199918(n)` -/
def P11217585676577676760.Spec : Prop :=
  ∀ n, P11217585676577676760.a n = A133079 n

end A133079

/-! ## A133079.P3571204065163204823

`A106459(3*n)*A202394(3*n)`
-/

namespace A133079.P3571204065163204823
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106459 (3 * n) * A202394 (3 * n)

end

end A133079.P3571204065163204823

namespace A133079

/-- `A106459(3*n)*A202394(3*n)` -/
def P3571204065163204823.Spec : Prop :=
  ∀ n, P3571204065163204823.a n = A133079 n

end A133079

/-! ## A133079.P16894111926703217207

`A198954(3*n)*A267482(3*n)`
-/

namespace A133079.P16894111926703217207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198954 (3 * n) * A267482 (3 * n)

end

end A133079.P16894111926703217207

namespace A133079

/-- `A198954(3*n)*A267482(3*n)` -/
def P16894111926703217207.Spec : Prop :=
  ∀ n, P16894111926703217207.a n = A133079 n

end A133079

/-!
# A133080: Interpolation operator: Triangle with an even number of zeros in each line followed by 1 or 2 ones.

The programs for A133080, the canonical program `A133080.P30079515871902927` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A133080 has offset 1).

The definition of A133080 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A133080.P30079515871902927

`xor(T(n-1,k)*T(n-2,k-1), T(n-1,k-1))` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A133080

/-- `xor(T(n-1,k)*T(n-2,k-1), T(n-1,k-1))` -/
def P30079515871902927.Spec : Prop :=
  ∀ n, (P30079515871902927.a n : ℤ) = A133080 (n + 1)

theorem P30079515871902927.correct : P30079515871902927.Spec := by
  intro n
  simp only [A133080, Nat.add_sub_cancel]

end A133080

/-! ## A133080.P3436519537075913526

`(T(n-1,k-1)+T(n-1,k))%(T(n-1,k+1)-2)` with `a(0)=1`
-/

namespace A133080.P3436519537075913526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.tmod (SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n) (SequenceMachineLib.triUpRight a n - 2)

end

end A133080.P3436519537075913526

namespace A133080

/-- `(T(n-1,k-1)+T(n-1,k))%(T(n-1,k+1)-2)` -/
def P3436519537075913526.Spec : Prop :=
  ∀ n, P3436519537075913526.a n = A133080 (n + 1)

end A133080

/-! ## A133080.P5887077102474350760

`and(T(n-1,k)+T(n-1,k-1), T(n-2,k)+1)` with `a(0)=1`
-/

namespace A133080.P5887077102474350760
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.land (SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n) (SequenceMachineLib.triUp2 a n + 1)

end

end A133080.P5887077102474350760

namespace A133080

/-- `and(T(n-1,k)+T(n-1,k-1), T(n-2,k)+1)` -/
def P5887077102474350760.Spec : Prop :=
  ∀ n, (P5887077102474350760.a n : ℤ) = A133080 (n + 1)

end A133080

/-! ## A133080.P16731292958673610056

`and(T(n-1,k-1)+T(n-1,k), 2^T(n-1,k+1))` with `a(0)=1`
-/

namespace A133080.P16731292958673610056
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.land (SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n) (2 ^ SequenceMachineLib.triUpRight a n)

end

end A133080.P16731292958673610056

namespace A133080

/-- `and(T(n-1,k-1)+T(n-1,k), 2^T(n-1,k+1))` -/
def P16731292958673610056.Spec : Prop :=
  ∀ n, (P16731292958673610056.a n : ℤ) = A133080 (n + 1)

end A133080

/-! ## A133080.P12069793316620351465

`C(col(n), xor(row(n), T(n-1,k)))` with `a(0)=1`
-/

namespace A133080.P12069793316620351465
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.choose (SequenceMachineLib.triCol n) (Nat.xor (SequenceMachineLib.triRow n) (SequenceMachineLib.triUp a n))

end

end A133080.P12069793316620351465

namespace A133080

/-- `C(col(n), xor(row(n), T(n-1,k)))` -/
def P12069793316620351465.Spec : Prop :=
  ∀ n, (P12069793316620351465.a n : ℤ) = A133080 (n + 1)

end A133080

/-! ## A133080.P8628638670951536652

`lcm(T(n-1,k-1)-T(n-1,k), Δ[T(n-1,k-1)²])` with `a(0)=1`
-/

namespace A133080.P8628638670951536652
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  SequenceMachineLib.triUpLeft f1 n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Int.lcm (((SequenceMachineLib.triUpLeft a n : ℕ) : ℤ) - ((SequenceMachineLib.triUp a n : ℕ) : ℤ)) ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A133080.P8628638670951536652

namespace A133080

/-- `lcm(T(n-1,k-1)-T(n-1,k), Δ[T(n-1,k-1)²])` -/
def P8628638670951536652.Spec : Prop :=
  ∀ n, (P8628638670951536652.a n : ℤ) = A133080 (n + 1)

end A133080

/-! ## A133080.P5106191088550777838

`1-T(T(n-1,k+1), T(n-1,k)-T(n-1,k-1))` with `a(0)=1`
-/

namespace A133080.P5106191088550777838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  1 - SequenceMachineLib.triAt a (SequenceMachineLib.triUpRight a n) (SequenceMachineLib.triUp a n - SequenceMachineLib.triUpLeft a n)

end

end A133080.P5106191088550777838

namespace A133080

/-- `1-T(T(n-1,k+1), T(n-1,k)-T(n-1,k-1))` -/
def P5106191088550777838.Spec : Prop :=
  ∀ n, P5106191088550777838.a n = A133080 (n + 1)

end A133080

/-! ## A133080.P1586971882654260764

`abs(T(n-1,k-1)+(T(n-1,k+1)-1)*T(n-1,k))` with `a(0)=1`
-/

namespace A133080.P1586971882654260764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  |SequenceMachineLib.triUpLeft a n + (SequenceMachineLib.triUpRight a n - 1) * SequenceMachineLib.triUp a n|

end

end A133080.P1586971882654260764

namespace A133080

/-- `abs(T(n-1,k-1)+(T(n-1,k+1)-1)*T(n-1,k))` -/
def P1586971882654260764.Spec : Prop :=
  ∀ n, P1586971882654260764.a n = A133080 (n + 1)

end A133080

/-! ## A133080.P1001698076814416690

`(T(n-1,k-1)+(T(n-1,k+1)-1)*T(n-1,k))²` with `a(0)=1`
-/

namespace A133080.P1001698076814416690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (SequenceMachineLib.triUpLeft a n + (SequenceMachineLib.triUpRight a n - 1) * SequenceMachineLib.triUp a n) ^ 2

end

end A133080.P1001698076814416690

namespace A133080

/-- `(T(n-1,k-1)+(T(n-1,k+1)-1)*T(n-1,k))²` -/
def P1001698076814416690.Spec : Prop :=
  ∀ n, P1001698076814416690.a n = A133080 (n + 1)

end A133080

/-! ## A133080.P16153670166477352425

`(T(n-1,k)-T(n-1,k-1))*(T(n-2,k-1)-T(n-1,k-1))` with `a(0)=1, a(1)=1`
-/

namespace A133080.P16153670166477352425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  (SequenceMachineLib.triUp a n - SequenceMachineLib.triUpLeft a n) * (SequenceMachineLib.triUp2Left a n - SequenceMachineLib.triUpLeft a n)

end

end A133080.P16153670166477352425

namespace A133080

/-- `(T(n-1,k)-T(n-1,k-1))*(T(n-2,k-1)-T(n-1,k-1))` -/
def P16153670166477352425.Spec : Prop :=
  ∀ n, P16153670166477352425.a n = A133080 (n + 1)

end A133080

/-! ## A133080.P8861595727282060214

`(T(n-1,k-1)+(T(n-1,k+1)-1)*T(n-1,k))^2` with `a(0)=1`
-/

namespace A133080.P8861595727282060214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (SequenceMachineLib.triUpLeft a n + (SequenceMachineLib.triUpRight a n - 1) * SequenceMachineLib.triUp a n) ^ 2

end

end A133080.P8861595727282060214

namespace A133080

/-- `(T(n-1,k-1)+(T(n-1,k+1)-1)*T(n-1,k))^2` -/
def P8861595727282060214.Spec : Prop :=
  ∀ n, P8861595727282060214.a n = A133080 (n + 1)

end A133080

/-! ## A133080.P13897119707732478799

`C(row(n)%2, row(n)-col(n))`
-/

namespace A133080.P13897119707732478799
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.triRow n % 2) ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)).toNat

end

end A133080.P13897119707732478799

namespace A133080

/-- `C(row(n)%2, row(n)-col(n))` -/
def P13897119707732478799.Spec : Prop :=
  ∀ n, (P13897119707732478799.a n : ℤ) = A133080 (n + 1)

end A133080

/-! ## A133080.P1989860152258665536

`T(col(n)-T(n-1,k-1), row(n)-1)` with `a(0)=1`
-/

namespace A133080.P1989860152258665536
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triCol n : ℤ) - ((SequenceMachineLib.triUpLeft a n : ℕ) : ℤ)) ((SequenceMachineLib.triRow n : ℤ) - 1)

end

end A133080.P1989860152258665536

namespace A133080

/-- `T(col(n)-T(n-1,k-1), row(n)-1)` -/
def P1989860152258665536.Spec : Prop :=
  ∀ n, (P1989860152258665536.a n : ℤ) = A133080 (n + 1)

end A133080

/-! ## A133080.P14110400286000886079

`(T(n-1,k)-(T(n-1,k-1)+T(n-1,k+1)))*(T(n-1,k)-T(n-1,k-1))` with `a(0)=1`
-/

namespace A133080.P14110400286000886079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (SequenceMachineLib.triUp a n - (SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUpRight a n)) * (SequenceMachineLib.triUp a n - SequenceMachineLib.triUpLeft a n)

end

end A133080.P14110400286000886079

namespace A133080

/-- `(T(n-1,k)-(T(n-1,k-1)+T(n-1,k+1)))*(T(n-1,k)-T(n-1,k-1))` -/
def P14110400286000886079.Spec : Prop :=
  ∀ n, P14110400286000886079.a n = A133080 (n + 1)

end A133080

/-! ## A133080.P7378022435556376319

`(T(n-1,k)-(T(n-2,k)+T(n-1,k-1)))*(T(n-1,k)-T(n-1,k-1))` with `a(0)=1`
-/

namespace A133080.P7378022435556376319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (SequenceMachineLib.triUp a n - (SequenceMachineLib.triUp2 a n + SequenceMachineLib.triUpLeft a n)) * (SequenceMachineLib.triUp a n - SequenceMachineLib.triUpLeft a n)

end

end A133080.P7378022435556376319

namespace A133080

/-- `(T(n-1,k)-(T(n-2,k)+T(n-1,k-1)))*(T(n-1,k)-T(n-1,k-1))` -/
def P7378022435556376319.Spec : Prop :=
  ∀ n, P7378022435556376319.a n = A133080 (n + 1)

end A133080

/-! ## A133080.P13484505069047267568

`(T(n-1,k-1)+T(n-1,k+1)-T(n-2,k-1))*(T(n-1,k-1)-T(n-2,k-1))` with `a(0)=1, a(1)=1`
-/

namespace A133080.P13484505069047267568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  (SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUpRight a n - SequenceMachineLib.triUp2Left a n) * (SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triUp2Left a n)

end

end A133080.P13484505069047267568

namespace A133080

/-- `(T(n-1,k-1)+T(n-1,k+1)-T(n-2,k-1))*(T(n-1,k-1)-T(n-2,k-1))` -/
def P13484505069047267568.Spec : Prop :=
  ∀ n, P13484505069047267568.a n = A133080 (n + 1)

end A133080

/-! ## A133080.P747817553997228971

`(T(n-2,k)+T(n-1,k-1)-T(n-2,k-1))*(T(n-1,k-1)-T(n-2,k-1))` with `a(0)=1, a(1)=1`
-/

namespace A133080.P747817553997228971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  (SequenceMachineLib.triUp2 a n + SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triUp2Left a n) * (SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triUp2Left a n)

end

end A133080.P747817553997228971

namespace A133080

/-- `(T(n-2,k)+T(n-1,k-1)-T(n-2,k-1))*(T(n-1,k-1)-T(n-2,k-1))` -/
def P747817553997228971.Spec : Prop :=
  ∀ n, P747817553997228971.a n = A133080 (n + 1)

end A133080

/-! ## A133080.P8823939151414120200

`T(T(n-1,k-1)+T(n-1,k), T(T(n-1,k+1), T(n-1,k-1))+T(n-1,k+1))` with `a(0)=1, a(1)=1`
-/

namespace A133080.P8823939151414120200
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  SequenceMachineLib.triAt a (SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n : ℤ) (SequenceMachineLib.triAt a ((SequenceMachineLib.triUpRight a n : ℕ) : ℤ) ((SequenceMachineLib.triUpLeft a n : ℕ) : ℤ) + SequenceMachineLib.triUpRight a n : ℤ)

end

end A133080.P8823939151414120200

namespace A133080

/-- `T(T(n-1,k-1)+T(n-1,k), T(T(n-1,k+1), T(n-1,k-1))+T(n-1,k+1))` -/
def P8823939151414120200.Spec : Prop :=
  ∀ n, (P8823939151414120200.a n : ℤ) = A133080 (n + 1)

end A133080

/-! ## A133080.P3136582140355684998

`T(row(n)-2, col(n)-2)` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A133080.P3136582140355684998
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 2) ((SequenceMachineLib.triCol n : ℤ) - 2)

end

end A133080.P3136582140355684998

namespace A133080

/-- `T(row(n)-2, col(n)-2)` -/
def P3136582140355684998.Spec : Prop :=
  ∀ n, (P3136582140355684998.a n : ℤ) = A133080 (n + 1)

end A133080

/-! ## A133080.P10198043729001620433

`(1-(2-T(n-1,k+1))*T(n-1,k))*(T(n-1,k-1)-T(n-1,k))` with `a(0)=1`
-/

namespace A133080.P10198043729001620433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (1 - (2 - SequenceMachineLib.triUpRight a n) * SequenceMachineLib.triUp a n) * (SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triUp a n)

end

end A133080.P10198043729001620433

namespace A133080

/-- `(1-(2-T(n-1,k+1))*T(n-1,k))*(T(n-1,k-1)-T(n-1,k))` -/
def P10198043729001620433.Spec : Prop :=
  ∀ n, P10198043729001620433.a n = A133080 (n + 1)

end A133080

/-!
# A133081: An interpolation operator, companion to A133080.

The programs for A133081, there is no canonical definition to state claims against.
-/

/-! ## A133081.P2998404183536080699

`xor(T(n-1,k-1), T(n,k-1))` with `a(0)=1, a(1)=1`
-/

namespace A133081.P2998404183536080699
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  Nat.xor (SequenceMachineLib.triUpLeft a n) (SequenceMachineLib.triLeft a n)

end

end A133081.P2998404183536080699

/-! ## A133081.P13100530948247259843

`abs(T(n-1,k-1)-T(n,k-1))` with `a(0)=1, a(1)=1`
-/

namespace A133081.P13100530948247259843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  |SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triLeft a n|

end

end A133081.P13100530948247259843

/-! ## A133081.P17022455740103748521

`(T(n-1,k-1)-T(n,k-1))²` with `a(0)=1, a(1)=1`
-/

namespace A133081.P17022455740103748521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  (SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triLeft a n) ^ 2

end

end A133081.P17022455740103748521

/-! ## A133081.P16218414473585955852

`(T(n-1,k-1)-T(n,k-1))^2` with `a(0)=1, a(1)=1`
-/

namespace A133081.P16218414473585955852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  (SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triLeft a n) ^ 2

end

end A133081.P16218414473585955852

/-! ## A133081.P12765486777257326208

`(T(n,k-1)+T(n-1,k-1))%2` with `a(0)=1, a(1)=1`
-/

namespace A133081.P12765486777257326208
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  (SequenceMachineLib.triLeft a n + SequenceMachineLib.triUpLeft a n) % 2

end

end A133081.P12765486777257326208

/-! ## A133081.P3553220367735868439

`and(1, T(n,k-1)+T(n-1,k-1))` with `a(0)=1, a(1)=1`
-/

namespace A133081.P3553220367735868439
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  Nat.land 1 (SequenceMachineLib.triLeft a n + SequenceMachineLib.triUpLeft a n)

end

end A133081.P3553220367735868439

/-! ## A133081.P17835940006829924731

`and(1, T(n-1,k-1)-T(n,k-1))` with `a(0)=1, a(1)=1`
-/

namespace A133081.P17835940006829924731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  Int.land 1 (SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triLeft a n)

end

end A133081.P17835940006829924731

/-! ## A133081.P2535840557278474859

`xor(Δ[row(n)], T(n-1,k-1))` with `a(0)=1, a(1)=1`
-/

namespace A133081.P2535840557278474859
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow n

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  Int.xor ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) (SequenceMachineLib.triUpLeft a n)

end

end A133081.P2535840557278474859

/-! ## A133081.P4095189162993241925

`col(T(n-1,k-1)+C(2, T(n,k-1)))` with `a(0)=1, a(1)=1`
-/

namespace A133081.P4095189162993241925
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  SequenceMachineLib.triCol (SequenceMachineLib.triUpLeft a n + Nat.choose 2 (SequenceMachineLib.triLeft a n))

end

end A133081.P4095189162993241925

/-! ## A133081.P5662339660578321155

`∑{e}[xor(1, T(n-1,k-1)), 2-#]` with `a(0)=5, a(1)=2`
-/

namespace A133081.P5662339660578321155
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [5, 2] fun n f1 =>
  Nat.xor 1 (SequenceMachineLib.triUpLeft f1 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), (2 - (Nat.factorization (f1 n) p : ℤ))

end

end A133081.P5662339660578321155

/-!
# A133082: Triangle read by rows: T(k,m) = dimension of shape space for k labeled points in R^m (1 <= k <= m-1, m >= 2).

The programs for A133082, there is no canonical definition to state claims against.
-/

/-! ## A133082.P16884412445128872188

`round(sqrt(2*n))+T(n-1,k-1)` with `a(0)=0`
-/

namespace A133082.P16884412445128872188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  SequenceMachineLib.roundAway (Real.sqrt (2 * n : ℝ)) + SequenceMachineLib.triUpLeft a n

end

end A133082.P16884412445128872188

/-! ## A133082.P17558651087412269040

`row(n-1)+T(n-1,k-1)+1` with `a(0)=0`
-/

namespace A133082.P17558651087412269040
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  SequenceMachineLib.triRow ((n : ℤ) - 1).toNat + (SequenceMachineLib.triUpLeft a n + 1)

end

end A133082.P17558651087412269040

/-! ## A133082.P13685966674755994116

`n-C(row(n)-col(n), 2)`
-/

namespace A133082.P13685966674755994116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (Nat.choose ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)).toNat 2 : ℤ)

end

end A133082.P13685966674755994116

/-! ## A133082.P6531810136759708356

`max(T(n-1,k-1), T(n-1,k))+min(col(n)+1, row(n)+1)` with `a(0)=0`
-/

namespace A133082.P6531810136759708356
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  max (SequenceMachineLib.triUpLeft a n) (SequenceMachineLib.triUp a n) + min (SequenceMachineLib.triCol n + 1) (SequenceMachineLib.triRow n + 1)

end

end A133082.P6531810136759708356

/-! ## A133082.P3354991955189030370

`n-C(C(comp[∑[n]]-n, 2)-(n+1), 2)`
-/

namespace A133082.P3354991955189030370
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (Nat.choose ((Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 : ℤ) - (n + 1 : ℤ)).toNat 2 : ℤ)

end

end A133082.P3354991955189030370

/-! ## A133082.P6826841933145931950

`n-C(C(comp[∑[n]]-n, 2)-n-1, 2)`
-/

namespace A133082.P6826841933145931950
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (Nat.choose ((Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 : ℤ) - (n : ℤ) - 1).toNat 2 : ℤ)

end

end A133082.P6826841933145931950

/-! ## A133082.P9951789764578985973

`(∑[eq[1, floor(2*sqrt(n))%2]]-1)%(n+1)`
-/

namespace A133082.P9951789764578985973
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ⌊2 * Real.sqrt (n : ℝ)⌋ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 1) (n + 1 : ℤ)

end

end A133082.P9951789764578985973

/-! ## A133082.P14580196263071178892

`(col(n)+1)*(row(n)-col(n)+1+col(n)/2)-1`
-/

namespace A133082.P14580196263071178892
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triCol n + 1 : ℚ) * (((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1 : ℚ) + (SequenceMachineLib.triCol n : ℚ) / 2) - 1

end

end A133082.P14580196263071178892

/-! ## A133082.P9739970507160371025

`A141419(n+1)-1`
-/

namespace A133082.P9739970507160371025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141419 (n + 1) - 1

end

end A133082.P9739970507160371025

/-! ## A133082.P15630567681545283728

`n-C(A025581(n), 2)`
-/

namespace A133082.P15630567681545283728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (Nat.choose (A025581 n).toNat 2 : ℤ)

end

end A133082.P15630567681545283728

/-!
# A133083: A000012 * A133080.

The programs for A133083, the canonical program `A133083.P16555943787408118608` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A133083 has offset 1).

The definition of A133083 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A133083.P16555943787408118608

`∏{d}[2-T(n-1,k-1), #]` with `a(0)=1`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A133083

/-- `∏{d}[2-T(n-1,k-1), #]` -/
def P16555943787408118608.Spec : Prop :=
  ∀ n, (P16555943787408118608.a n : ℤ) = A133083 (n + 1)

theorem P16555943787408118608.correct : P16555943787408118608.Spec := by
  intro n
  simp only [A133083, Nat.add_sub_cancel]

end A133083

/-! ## A133083.P4334074884920090805

`∏{p}[2-T(n-1,k-1), #]` with `a(0)=1`
-/

namespace A133083.P4334074884920090805
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  2 - SequenceMachineLib.triUpLeft f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A133083.P4334074884920090805

namespace A133083

/-- `∏{p}[2-T(n-1,k-1), #]` -/
def P4334074884920090805.Spec : Prop :=
  ∀ n, (P4334074884920090805.a n : ℤ) = A133083 (n + 1)

end A133083

/-! ## A133083.P307015165173300364

`∏{e}[4-T(n-1,k-1), #]` with `a(0)=2`
-/

namespace A133083.P307015165173300364
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f1 =>
  4 - SequenceMachineLib.triUpLeft f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A133083.P307015165173300364

namespace A133083

/-- `∏{e}[4-T(n-1,k-1), #]` -/
def P307015165173300364.Spec : Prop :=
  ∀ n, (P307015165173300364.a n : ℤ) = A133083 (n + 1)

end A133083

/-! ## A133083.P10086016898584629309

`∏{e}[xor(4, T(n-1,k-1)), #]` with `a(0)=3`
-/

namespace A133083.P10086016898584629309
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3] fun n f1 =>
  Nat.xor 4 (SequenceMachineLib.triUpLeft f1 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p

end

end A133083.P10086016898584629309

namespace A133083

/-- `∏{e}[xor(4, T(n-1,k-1)), #]` -/
def P10086016898584629309.Spec : Prop :=
  ∀ n, (P10086016898584629309.a n : ℤ) = A133083 (n + 1)

end A133083

/-! ## A133083.P10186836491536466844

`∑{e}[4-T(n-1,k-1), #]!` with `a(0)=2`
-/

namespace A133083.P10186836491536466844
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f1 =>
  4 - SequenceMachineLib.triUpLeft f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p)

end

end A133083.P10186836491536466844

namespace A133083

/-- `∑{e}[4-T(n-1,k-1), #]!` -/
def P10186836491536466844.Spec : Prop :=
  ∀ n, (P10186836491536466844.a n : ℤ) = A133083 (n + 1)

end A133083

/-! ## A133083.P1285368160564938386

`row(C(T(n-1,k), T(n-1,k-1)))+1` with `a(0)=1`
-/

namespace A133083.P1285368160564938386
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triRow (Nat.choose (SequenceMachineLib.triUp a n) (SequenceMachineLib.triUpLeft a n)) + 1

end

end A133083.P1285368160564938386

namespace A133083

/-- `row(C(T(n-1,k), T(n-1,k-1)))+1` -/
def P1285368160564938386.Spec : Prop :=
  ∀ n, (P1285368160564938386.a n : ℤ) = A133083 (n + 1)

end A133083

/-! ## A133083.P14776391601293506689

`1+col(n+1)%2`
-/

namespace A133083.P14776391601293506689
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + SequenceMachineLib.triCol (n + 1) % 2

end

end A133083.P14776391601293506689

namespace A133083

/-- `1+col(n+1)%2` -/
def P14776391601293506689.Spec : Prop :=
  ∀ n, (P14776391601293506689.a n : ℤ) = A133083 (n + 1)

end A133083

/-! ## A133083.P9336956842544318842

`gcd(2, 1+col(n+1))`
-/

namespace A133083.P9336956842544318842
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 2 (1 + SequenceMachineLib.triCol (n + 1))

end

end A133083.P9336956842544318842

namespace A133083

/-- `gcd(2, 1+col(n+1))` -/
def P9336956842544318842.Spec : Prop :=
  ∀ n, (P9336956842544318842.a n : ℤ) = A133083 (n + 1)

end A133083

/-! ## A133083.P15168082787558134529

`and(1, col(1+n))+1`
-/

namespace A133083.P15168082787558134529
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 (SequenceMachineLib.triCol (1 + n)) + 1

end

end A133083.P15168082787558134529

namespace A133083

/-- `and(1, col(1+n))+1` -/
def P15168082787558134529.Spec : Prop :=
  ∀ n, (P15168082787558134529.a n : ℤ) = A133083 (n + 1)

end A133083

/-! ## A133083.P12421452512406127725

`2-C(T(n-1,k-1), 2*T(n-1,k))` with `a(0)=1`
-/

namespace A133083.P12421452512406127725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 - (Nat.choose (SequenceMachineLib.triUpLeft a n).toNat (2 * SequenceMachineLib.triUp a n).toNat : ℤ)

end

end A133083.P12421452512406127725

namespace A133083

/-- `2-C(T(n-1,k-1), 2*T(n-1,k))` -/
def P12421452512406127725.Spec : Prop :=
  ∀ n, P12421452512406127725.a n = A133083 (n + 1)

end A133083

/-! ## A133083.P17785141145929602454

`ceil(sqrt(2-(T(n-1,k-1)-T(n-1,k))))` with `a(0)=1`
-/

namespace A133083.P17785141145929602454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌈Real.sqrt (2 - (SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triUp a n) : ℝ)⌉

end

end A133083.P17785141145929602454

namespace A133083

/-- `ceil(sqrt(2-(T(n-1,k-1)-T(n-1,k))))` -/
def P17785141145929602454.Spec : Prop :=
  ∀ n, P17785141145929602454.a n = A133083 (n + 1)

end A133083

/-! ## A133083.P10520533880446589012

`gcd(2-Δ[row(n)], col(n))`
-/

namespace A133083.P10520533880446589012
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (2 - ((f1 (n + 1) : ℤ) - (f1 n : ℤ))) (SequenceMachineLib.triCol n : ℤ)

end

end A133083.P10520533880446589012

namespace A133083

/-- `gcd(2-Δ[row(n)], col(n))` -/
def P10520533880446589012.Spec : Prop :=
  ∀ n, (P10520533880446589012.a n : ℤ) = A133083 (n + 1)

end A133083

/-! ## A133083.P16113454817832205923

`2-T(T(n-1,k-1)-1, T(n-1,k))` with `a(0)=1`
-/

namespace A133083.P16113454817832205923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 - SequenceMachineLib.triAt a (SequenceMachineLib.triUpLeft a n - 1) (SequenceMachineLib.triUp a n)

end

end A133083.P16113454817832205923

namespace A133083

/-- `2-T(T(n-1,k-1)-1, T(n-1,k))` -/
def P16113454817832205923.Spec : Prop :=
  ∀ n, P16113454817832205923.a n = A133083 (n + 1)

end A133083

/-! ## A133083.P5279035056565664833

`row(T(n-1,k)-col(T(n-1,k-1)))+1` with `a(0)=1`
-/

namespace A133083.P5279035056565664833
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triRow (((SequenceMachineLib.triUp a n : ℕ) : ℤ) - (SequenceMachineLib.triCol (SequenceMachineLib.triUpLeft a n) : ℤ)).toNat + 1

end

end A133083.P5279035056565664833

namespace A133083

/-- `row(T(n-1,k)-col(T(n-1,k-1)))+1` -/
def P5279035056565664833.Spec : Prop :=
  ∀ n, (P5279035056565664833.a n : ℤ) = A133083 (n + 1)

end A133083

/-! ## A133083.P10079748366080090822

`2-floor(T(n-1,k-1)/(T(n-1,k)+1))` with `a(0)=1`
-/

namespace A133083.P10079748366080090822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 - ⌊((SequenceMachineLib.triUpLeft a n : ℤ) : ℚ) / (SequenceMachineLib.triUp a n + 1 : ℚ)⌋

end

end A133083.P10079748366080090822

namespace A133083

/-- `2-floor(T(n-1,k-1)/(T(n-1,k)+1))` -/
def P10079748366080090822.Spec : Prop :=
  ∀ n, P10079748366080090822.a n = A133083 (n + 1)

end A133083

/-! ## A133083.P9792165194990671757

`C(T(n-1,k), T(n-1,k-1))²%3+1` with `a(0)=1`
-/

namespace A133083.P9792165194990671757
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.choose (SequenceMachineLib.triUp a n) (SequenceMachineLib.triUpLeft a n) ^ 2 % 3 + 1

end

end A133083.P9792165194990671757

namespace A133083

/-- `C(T(n-1,k), T(n-1,k-1))²%3+1` -/
def P9792165194990671757.Spec : Prop :=
  ∀ n, (P9792165194990671757.a n : ℤ) = A133083 (n + 1)

end A133083

/-! ## A133083.P18265764526829448916

`char[comp[n²]+n-1]+1`
-/

namespace A133083.P18265764526829448916
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n : ℤ) + ((n : ℤ) - 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f1 j = (n : ℤ) then 1 else 0) + 1

end

end A133083.P18265764526829448916

namespace A133083

/-- `char[comp[n²]+n-1]+1` -/
def P18265764526829448916.Spec : Prop :=
  ∀ n, (P18265764526829448916.a n : ℤ) = A133083 (n + 1)

end A133083

/-! ## A133083.P3176280833152067248

`2/floor(exp(T(n-1,k-1)/(T(n-1,k)+1)))` with `a(0)=1`
-/

namespace A133083.P3176280833152067248
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  2 / (⌊Real.exp (SequenceMachineLib.triUpLeft a n / (SequenceMachineLib.triUp a n + 1) : ℝ)⌋ : ℚ)

end

end A133083.P3176280833152067248

namespace A133083

/-- `2/floor(exp(T(n-1,k-1)/(T(n-1,k)+1)))` -/
def P3176280833152067248.Spec : Prop :=
  ∀ n, P3176280833152067248.a n = (A133083 (n + 1) : ℚ)

end A133083

/-! ## A133083.P11832435201406376648

`T(T(n-1,k), T(T(n-1,k-1), 2))` with `a(0)=1, a(1)=2, a(2)=1, a(3)=2, a(4)=1`
-/

namespace A133083.P11832435201406376648
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 1, 2, 1] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triUp a n : ℕ) : ℤ) ((SequenceMachineLib.triAt a ((SequenceMachineLib.triUpLeft a n : ℕ) : ℤ) 2 : ℕ) : ℤ)

end

end A133083.P11832435201406376648

namespace A133083

/-- `T(T(n-1,k), T(T(n-1,k-1), 2))` -/
def P11832435201406376648.Spec : Prop :=
  ∀ n, (P11832435201406376648.a n : ℤ) = A133083 (n + 1)

end A133083

/-! ## A133083.P1601118908297696915

`(∪[2*n, (n+2)²]%4)!`
-/

namespace A133083.P1601118908297696915
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 2) ^ 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f2 j = x) n % 4)

end

end A133083.P1601118908297696915

namespace A133083

/-- `(∪[2*n, (n+2)²]%4)!` -/
def P1601118908297696915.Spec : Prop :=
  ∀ n, (P1601118908297696915.a n : ℤ) = A133083 (n + 1)

end A133083

/-!
# A133084: A007318 * A133080.

The programs for A133084, the canonical program `A133084.P4031868736069884571` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A133084 has offset 1).

The definition of A133084 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A133084.P14711937797583840445

`T(row(n)-2, col(n)-2)+2*T(n-1,k)-T(n-2,k)` with `a(0)=1, a(1)=2, a(2)=1`
-/

namespace A133084.P14711937797583840445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 1] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 2) ((SequenceMachineLib.triCol n : ℤ) - 2) + 2 * SequenceMachineLib.triUp a n - SequenceMachineLib.triUp2 a n

end

end A133084.P14711937797583840445

namespace A133084

/-- `T(row(n)-2, col(n)-2)+2*T(n-1,k)-T(n-2,k)` -/
def P14711937797583840445.Spec : Prop :=
  ∀ n, P14711937797583840445.a n = A133084 (n + 1)

end A133084

/-! ## A133084.P10773557513002774964

`C(row(n), col(n))+(1+(-1)^col(n))/2*C(row(n), col(n)+1)`
-/

namespace A133084.P10773557513002774964
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) : ℚ) + (1 + (-1) ^ SequenceMachineLib.triCol n : ℚ) / 2 * (Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n + 1) : ℚ)

end

end A133084.P10773557513002774964

namespace A133084

/-- `C(row(n), col(n))+(1+(-1)^col(n))/2*C(row(n), col(n)+1)` -/
def P10773557513002774964.Spec : Prop :=
  ∀ n, P10773557513002774964.a n = (A133084 (n + 1) : ℚ)

end A133084

/-! ## A133084.P3079583646374661952

`A110555(n)+T(n-1,k)+T(n-1,k-1)` with `a(0)=1`
-/

namespace A133084.P3079583646374661952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A110555 n + (SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n)

end

end A133084.P3079583646374661952

namespace A133084

/-- `A110555(n)+T(n-1,k)+T(n-1,k-1)` -/
def P3079583646374661952.Spec : Prop :=
  ∀ n, P3079583646374661952.a n = A133084 (n + 1)

end A133084

/-! ## A133084.P15765657395805085889

`A029635(n)+T(n-1,k)-T(n-1,k-1)` with `a(0)=1`
-/

namespace A133084.P15765657395805085889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A029635 n + (SequenceMachineLib.triUp a n - SequenceMachineLib.triUpLeft a n)

end

end A133084.P15765657395805085889

namespace A133084

/-- `A029635(n)+T(n-1,k)-T(n-1,k-1)` -/
def P15765657395805085889.Spec : Prop :=
  ∀ n, P15765657395805085889.a n = A133084 (n + 1)

end A133084

/-! ## A133084.P5197643183664779064

`A103371(n)/A133567(n+1)`
-/

namespace A133084.P5197643183664779064
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A103371 n : ℚ) / (A133567 (n + 1) : ℚ)

end

end A133084.P5197643183664779064

namespace A133084

/-- `A103371(n)/A133567(n+1)` -/
def P5197643183664779064.Spec : Prop :=
  ∀ n, P5197643183664779064.a n = (A133084 (n + 1) : ℚ)

end A133084

/-! ## A133084.P12948975795975640515

`A208914(n+1)/A059268(n)`
-/

namespace A133084.P12948975795975640515
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A208914 (n + 1) : ℚ) / (A059268 n : ℚ)

end

end A133084.P12948975795975640515

namespace A133084

/-- `A208914(n+1)/A059268(n)` -/
def P12948975795975640515.Spec : Prop :=
  ∀ n, P12948975795975640515.a n = (A133084 (n + 1) : ℚ)

end A133084

/-! ## A133084.P9652027088440634669

`A208906(n+1)/A016116(A002262(n))`
-/

namespace A133084.P9652027088440634669
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A208906 (n + 1) : ℚ) / (A016116 (A002262 n).toNat : ℚ)

end

end A133084.P9652027088440634669

namespace A133084

/-- `A208906(n+1)/A016116(A002262(n))` -/
def P9652027088440634669.Spec : Prop :=
  ∀ n, P9652027088440634669.a n = (A133084 (n + 1) : ℚ)

end A133084

/-! ## A133084.P15685327477534769316

`A133571(n)+A007318(n)-A133087(n)`
-/

namespace A133084.P15685327477534769316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133571 n + A007318 n - A133087 n

end

end A133084.P15685327477534769316

namespace A133084

/-- `A133571(n)+A007318(n)-A133087(n)` -/
def P15685327477534769316.Spec : Prop :=
  ∀ n, P15685327477534769316.a n = A133084 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15685327477534769316.correct : P15685327477534769316.Spec := by
  intro n
  simp only [A133084, Nat.add_sub_cancel, A133084.P15685327477534769316.a, A133084.P4031868736069884571.a, A007318, A007318.P11755526479805562006.a, A060510, A060510.P4619639518901930436.a, A133087, A133087.P4060246827651655319.a, A133571, A133571.P8571117573662873297.a, A002262, A002262.P17823619022233514403.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A133084

/-! ## A133084.P5272055568808551686

`A208521(n+1)/A016116(A002262(n)+1)`
-/

namespace A133084.P5272055568808551686
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A208521 (n + 1) : ℚ) / (A016116 (A002262 n + 1).toNat : ℚ)

end

end A133084.P5272055568808551686

namespace A133084

/-- `A208521(n+1)/A016116(A002262(n)+1)` -/
def P5272055568808551686.Spec : Prop :=
  ∀ n, P5272055568808551686.a n = (A133084 (n + 1) : ℚ)

end A133084

/-! ## A133084.P4105768425905600979

`A029638(n+2)-A133567(n+1)`
-/

namespace A133084.P4105768425905600979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029638 (n + 2) - A133567 (n + 1)

end

end A133084.P4105768425905600979

namespace A133084

/-- `A029638(n+2)-A133567(n+1)` -/
def P4105768425905600979.Spec : Prop :=
  ∀ n, P4105768425905600979.a n = A133084 (n + 1)

end A133084

/-! ## A133084.P2553405033459940912

`A177953(n+1)+A177953(n)-A055248(n+1)`
-/

namespace A133084.P2553405033459940912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177953 (n + 1) + (A177953 n - A055248 (n + 1))

end

end A133084.P2553405033459940912

namespace A133084

/-- `A177953(n+1)+A177953(n)-A055248(n+1)` -/
def P2553405033459940912.Spec : Prop :=
  ∀ n, P2553405033459940912.a n = A133084 (n + 1)

end A133084

/-! ## A133084.P4031868736069884571

`A007318(n)+A007318(n+1)*A060510(n+1)`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A133084

/-- `A007318(n)+A007318(n+1)*A060510(n+1)` -/
def P4031868736069884571.Spec : Prop :=
  ∀ n, P4031868736069884571.a n = A133084 (n + 1)

theorem P4031868736069884571.correct : P4031868736069884571.Spec := by
  intro n
  simp only [A133084, Nat.add_sub_cancel]

end A133084

/-! ## A133084.P16545167983659134798

`A208906(n+1)/A000188(A059268(n))`
-/

namespace A133084.P16545167983659134798
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A208906 (n + 1) : ℚ) / (A000188 (A059268 n).toNat : ℚ)

end

end A133084.P16545167983659134798

namespace A133084

/-- `A208906(n+1)/A000188(A059268(n))` -/
def P16545167983659134798.Spec : Prop :=
  ∀ n, P16545167983659134798.a n = (A133084 (n + 1) : ℚ)

end A133084

/-! ## A133084.P13108995157124968874

`A208521(n+1)/A059268(n)*A000188(A059268(n))`
-/

namespace A133084.P13108995157124968874
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A208521 (n + 1) : ℚ) / (A059268 n : ℚ) * (A000188 (A059268 n).toNat : ℚ)

end

end A133084.P13108995157124968874

namespace A133084

/-- `A208521(n+1)/A059268(n)*A000188(A059268(n))` -/
def P13108995157124968874.Spec : Prop :=
  ∀ n, P13108995157124968874.a n = (A133084 (n + 1) : ℚ)

end A133084

/-! ## A133084.P965905112635052959

`A208521(n+1)/A000188(2*A059268(n))`
-/

namespace A133084.P965905112635052959
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A208521 (n + 1) : ℚ) / (A000188 (2 * A059268 n).toNat : ℚ)

end

end A133084.P965905112635052959

namespace A133084

/-- `A208521(n+1)/A000188(2*A059268(n))` -/
def P965905112635052959.Spec : Prop :=
  ∀ n, P965905112635052959.a n = (A133084 (n + 1) : ℚ)

end A133084

/-!
# A133086: Row sums of triangle A133085.

The programs for A133086, the canonical program `A133086.P13664748565593643039` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A133086 has offset 0).

The definition of A133086 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A133086.P9153661761110330060

`ogf((1-2x^2+2x^3)/(1-4x+4x^2))`
-/

namespace A133086.P9153661761110330060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -2, 2] [1, -4, 4] n

end

end A133086.P9153661761110330060

namespace A133086

/-- `ogf((1-2x^2+2x^3)/(1-4x+4x^2))` -/
def P9153661761110330060.Spec : Prop :=
  ∀ n, P9153661761110330060.a n = A133086 n

/-- Found by the tactic `generating_function`. -/
theorem P9153661761110330060.correct : P9153661761110330060.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A133086, Nat.add_sub_cancel, A133086.P9153661761110330060.a, A133086.P13664748565593643039.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A133086

/-! ## A133086.P13664748565593643039

`4*(a(n-1)-a(n-2))` with `a(0)=1, a(1)=4, a(2)=10, a(3)=26`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A133086

/-- `4*(a(n-1)-a(n-2))` -/
def P13664748565593643039.Spec : Prop :=
  ∀ n, P13664748565593643039.a n = A133086 n

theorem P13664748565593643039.correct : P13664748565593643039.Spec := by
  intro n
  simp only [A133086]

end A133086

/-! ## A133086.P11535118525201076438

`round(2^(n-3)*and(2*n+1, 2*n))+(n+2)*2^(n-1)`
-/

namespace A133086.P11535118525201076438
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.roundAway ((2 : ℚ) ^ ((n : ℤ) - 3 : ℤ) * (Nat.land (2 * n + 1) (2 * n) : ℚ)) : ℚ) + (n + 2 : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)

end

end A133086.P11535118525201076438

namespace A133086

/-- `round(2^(n-3)*and(2*n+1, 2*n))+(n+2)*2^(n-1)` -/
def P11535118525201076438.Spec : Prop :=
  ∀ n, P11535118525201076438.a n = (A133086 n : ℚ)

end A133086

/-! ## A133086.P8705401479049059711

`2*(A106472(n)-2^(n-1))`
-/

namespace A133086.P8705401479049059711
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 * ((A106472 n : ℚ) - (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ))

end

end A133086.P8705401479049059711

namespace A133086

/-- `2*(A106472(n)-2^(n-1))` -/
def P8705401479049059711.Spec : Prop :=
  ∀ n, P8705401479049059711.a n = (A133086 n : ℚ)

end A133086

/-! ## A133086.P472820849931603004

`A129954(n)+n*2^(n-1)`
-/

namespace A133086.P472820849931603004
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A129954 n : ℚ) + (n : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)

end

end A133086.P472820849931603004

namespace A133086

/-- `A129954(n)+n*2^(n-1)` -/
def P472820849931603004.Spec : Prop :=
  ∀ n, P472820849931603004.a n = (A133086 n : ℚ)

end A133086

/-! ## A133086.P16744718217987478248

`A057711(n)+A001792(n)`
-/

namespace A133086.P16744718217987478248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057711 n + A001792 n

end

end A133086.P16744718217987478248

namespace A133086

/-- `A057711(n)+A001792(n)` -/
def P16744718217987478248.Spec : Prop :=
  ∀ n, P16744718217987478248.a n = A133086 n

end A133086

/-! ## A133086.P2438749159841747172

`A166444(n)+A084858(n)`
-/

namespace A133086.P2438749159841747172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166444 n + A084858 n

end

end A133086.P2438749159841747172

namespace A133086

/-- `A166444(n)+A084858(n)` -/
def P2438749159841747172.Spec : Prop :=
  ∀ n, P2438749159841747172.a n = A133086 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2438749159841747172.correct : P2438749159841747172.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A133086] [A133086.P2438749159841747172.a, A133086.P13664748565593643039.a] [A084858, A084858.P6395500371567663106.a, A166444, A166444.P241271537979937135.a]

end A133086

/-! ## A133086.P12792110015826090018

`A040000(n)*A098156(n)`
-/

namespace A133086.P12792110015826090018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n * A098156 n

end

end A133086.P12792110015826090018

namespace A133086

/-- `A040000(n)*A098156(n)` -/
def P12792110015826090018.Spec : Prop :=
  ∀ n, P12792110015826090018.a n = A133086 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12792110015826090018.correct : P12792110015826090018.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A133086] [A133086.P12792110015826090018.a, A133086.P13664748565593643039.a] [A040000, A040000.P13981935369101830614.a, A098156, A098156.P10348490731476923558.a]

end A133086

/-! ## A133086.P4516848875682376917

`A057711(n)+∑[A045623(n)]`
-/

namespace A133086.P4516848875682376917
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045623 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057711 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A133086.P4516848875682376917

namespace A133086

/-- `A057711(n)+∑[A045623(n)]` -/
def P4516848875682376917.Spec : Prop :=
  ∀ n, P4516848875682376917.a n = A133086 n

end A133086

/-! ## A133086.P3487681690718963694

`A139756(n+1)+A129954(n)`
-/

namespace A133086.P3487681690718963694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139756 (n + 1) + A129954 n

end

end A133086.P3487681690718963694

namespace A133086

/-- `A139756(n+1)+A129954(n)` -/
def P3487681690718963694.Spec : Prop :=
  ∀ n, P3487681690718963694.a n = A133086 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3487681690718963694.correct : P3487681690718963694.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A133086] [A133086.P3487681690718963694.a, A133086.P13664748565593643039.a] [A129954, A129954.P4457643740853083957.a, A139756, A139756.P3003362342514748727.a]

end A133086

/-! ## A133086.P11144739199106948180

`A057711(n)+A049610(n+2)`
-/

namespace A133086.P11144739199106948180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057711 n + A049610 (n + 2)

end

end A133086.P11144739199106948180

namespace A133086

/-- `A057711(n)+A049610(n+2)` -/
def P11144739199106948180.Spec : Prop :=
  ∀ n, P11144739199106948180.a n = A133086 n

end A133086

/-! ## A133086.P5202956391446719295

`A335903(n+1)-A111297(n)`
-/

namespace A133086.P5202956391446719295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335903 (n + 1) - A111297 n

end

end A133086.P5202956391446719295

namespace A133086

/-- `A335903(n+1)-A111297(n)` -/
def P5202956391446719295.Spec : Prop :=
  ∀ n, P5202956391446719295.a n = A133086 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5202956391446719295.correct : P5202956391446719295.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A133086] [A133086.P5202956391446719295.a, A133086.P13664748565593643039.a] [A111297, A111297.P3373144259820617431.a, A335903, A335903.P10383636552807751219.a]

end A133086

/-! ## A133086.P5450772983242187101

`A036453(n+1)*A098156(n)`
-/

namespace A133086.P5450772983242187101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036453 (n + 1) * A098156 n

end

end A133086.P5450772983242187101

namespace A133086

/-- `A036453(n+1)*A098156(n)` -/
def P5450772983242187101.Spec : Prop :=
  ∀ n, P5450772983242187101.a n = A133086 n

end A133086

/-! ## A133086.P12675960357348630262

`A131352(n)+2*A057711(n)`
-/

namespace A133086.P12675960357348630262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131352 n + 2 * A057711 n

end

end A133086.P12675960357348630262

namespace A133086

/-- `A131352(n)+2*A057711(n)` -/
def P12675960357348630262.Spec : Prop :=
  ∀ n, P12675960357348630262.a n = A133086 n

end A133086

/-! ## A133086.P13991091501469160474

`2*A106472(n)-A000079(n)`
-/

namespace A133086.P13991091501469160474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A106472 n - A000079 n

end

end A133086.P13991091501469160474

namespace A133086

/-- `2*A106472(n)-A000079(n)` -/
def P13991091501469160474.Spec : Prop :=
  ∀ n, P13991091501469160474.a n = A133086 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13991091501469160474.correct : P13991091501469160474.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A133086] [A133086.P13991091501469160474.a, A133086.P13664748565593643039.a] [A000079, A000079.P10855139691139572931.a, A106472, A106472.P13877967675338357069.a]

end A133086

/-! ## A133086.P3160802312340394656

`A057711(n)+∑[∑[A045891(n)]]`
-/

namespace A133086.P3160802312340394656
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045891 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057711 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A133086.P3160802312340394656

namespace A133086

/-- `A057711(n)+∑[∑[A045891(n)]]` -/
def P3160802312340394656.Spec : Prop :=
  ∀ n, P3160802312340394656.a n = A133086 n

end A133086

/-! ## A133086.P1227152928742457830

`A000079(n)+n*∑[A122391(n)]`
-/

namespace A133086.P1227152928742457830
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122391 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n + (n : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A133086.P1227152928742457830

namespace A133086

/-- `A000079(n)+n*∑[A122391(n)]` -/
def P1227152928742457830.Spec : Prop :=
  ∀ n, P1227152928742457830.a n = A133086 n

end A133086

/-! ## A133086.P14397275201581102975

`(char[A060000(n+1)]+1)*A098156(n)`
-/

namespace A133086.P14397275201581102975
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060000 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((if ∃ j, f1 j = (n : ℤ) then 1 else 0) + 1 : ℕ) : ℤ) * A098156 n

end

end A133086.P14397275201581102975

namespace A133086

/-- `(char[A060000(n+1)]+1)*A098156(n)` -/
def P14397275201581102975.Spec : Prop :=
  ∀ n, P14397275201581102975.a n = A133086 n

end A133086

/-! ## A133086.P4415936166988775044

`A011782(n+1)+n*A098011(n+2)`
-/

namespace A133086.P4415936166988775044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 (n + 1) + (n : ℤ) * A098011 (n + 2)

end

end A133086.P4415936166988775044

namespace A133086

/-- `A011782(n+1)+n*A098011(n+2)` -/
def P4415936166988775044.Spec : Prop :=
  ∀ n, P4415936166988775044.a n = A133086 n

end A133086

/-! ## A133086.P16028678120573896418

`A168090(3*n)+n*A098011(n+2)`
-/

namespace A133086.P16028678120573896418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168090 (3 * n) + (n : ℤ) * A098011 (n + 2)

end

end A133086.P16028678120573896418

namespace A133086

/-- `A168090(3*n)+n*A098011(n+2)` -/
def P16028678120573896418.Spec : Prop :=
  ∀ n, P16028678120573896418.a n = A133086 n

end A133086

/-!
# A133087: A133080 * A007318.

The programs for A133087, the canonical program `A133087.P4060246827651655319` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A133087 has offset 0).

The definition of A133087 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A133087.P4060246827651655319

`T(row(n)-2, col(n)-2)+T(n-2,k)+2*T(n-2,k-1)` with `a(0)=1, a(1)=2, a(2)=1`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A133087

/-- `T(row(n)-2, col(n)-2)+T(n-2,k)+2*T(n-2,k-1)` -/
def P4060246827651655319.Spec : Prop :=
  ∀ n, (P4060246827651655319.a n : ℤ) = A133087 n

theorem P4060246827651655319.correct : P4060246827651655319.Spec := by
  intro n
  simp only [A133087]

end A133087

/-! ## A133087.P13172677392374317538

`A133599(n+1)-T(n-1,k)` with `a(0)=1`
-/

namespace A133087.P13172677392374317538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A133599 (n + 1) - SequenceMachineLib.triUp a n

end

end A133087.P13172677392374317538

namespace A133087

/-- `A133599(n+1)-T(n-1,k)` -/
def P13172677392374317538.Spec : Prop :=
  ∀ n, P13172677392374317538.a n = A133087 n

end A133087

/-! ## A133087.P9256624197596470684

`A029618(n)-(T(n-1,k)+T(n-1,k-1))` with `a(0)=1`
-/

namespace A133087.P9256624197596470684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A029618 n - (SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n)

end

end A133087.P9256624197596470684

namespace A133087

/-- `A029618(n)-(T(n-1,k)+T(n-1,k-1))` -/
def P9256624197596470684.Spec : Prop :=
  ∀ n, P9256624197596470684.a n = A133087 n

end A133087

/-! ## A133087.P8039373197978811292

`A029600(A061579(n))-(T(n-1,k-1)+T(n-1,k))` with `a(0)=1`
-/

namespace A133087.P8039373197978811292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A029600 (A061579 n).toNat - (SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n)

end

end A133087.P8039373197978811292

namespace A133087

/-- `A029600(A061579(n))-(T(n-1,k-1)+T(n-1,k))` -/
def P8039373197978811292.Spec : Prop :=
  ∀ n, P8039373197978811292.a n = A133087 n

end A133087

/-! ## A133087.P3929386258171844085

`A029653(n)+A007318(n)-(T(n-1,k-1)+T(n-1,k))` with `a(0)=1`
-/

namespace A133087.P3929386258171844085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A029653 n + A007318 n - (SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n)

end

end A133087.P3929386258171844085

namespace A133087

/-- `A029653(n)+A007318(n)-(T(n-1,k-1)+T(n-1,k))` -/
def P3929386258171844085.Spec : Prop :=
  ∀ n, P3929386258171844085.a n = A133087 n

end A133087

/-! ## A133087.P17028685112110563170

`A037012(n)+A029600(n)-(T(n-1,k-1)+T(n-1,k))` with `a(0)=1`
-/

namespace A133087.P17028685112110563170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A037012 n + A029600 n - (SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n)

end

end A133087.P17028685112110563170

namespace A133087

/-- `A037012(n)+A029600(n)-(T(n-1,k-1)+T(n-1,k))` -/
def P17028685112110563170.Spec : Prop :=
  ∀ n, P17028685112110563170.a n = A133087 n

end A133087

/-! ## A133087.P18423924475000382552

`A133571(n)+A007318(n)-A133084(n+1)`
-/

namespace A133087.P18423924475000382552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133571 n + A007318 n - A133084 (n + 1)

end

end A133087.P18423924475000382552

namespace A133087

/-- `A133571(n)+A007318(n)-A133084(n+1)` -/
def P18423924475000382552.Spec : Prop :=
  ∀ n, P18423924475000382552.a n = A133087 n

/-- Found by the tactic `unfold_references`. -/
theorem P18423924475000382552.correct : P18423924475000382552.Spec := by
  intro n
  simp only [A133087, Nat.add_sub_cancel, A133087.P18423924475000382552.a, A133087.P4060246827651655319.a, A007318, A007318.P11755526479805562006.a, A133084, A133084.P4031868736069884571.a, A133571, A133571.P8571117573662873297.a, A060510, A060510.P4619639518901930436.a, A002262, A002262.P17823619022233514403.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A133087

/-! ## A133087.P4579267926844427570

`A124459(n+1)-A133569(n+1)`
-/

namespace A133087.P4579267926844427570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124459 (n + 1) - A133569 (n + 1)

end

end A133087.P4579267926844427570

namespace A133087

/-- `A124459(n+1)-A133569(n+1)` -/
def P4579267926844427570.Spec : Prop :=
  ∀ n, P4579267926844427570.a n = A133087 n

end A133087

/-!
# A133089: Expansion of f(x)^3 in powers of x where f() is a Ramanujan theta function.

The programs for A133089, the canonical program `A133089.P8798939129705993137` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A133089 has offset 0).

The definition of A133089 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A010816, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A133089.P8798939129705993137

`(-1)^n*A010816(n)`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A133089

/-- `(-1)^n*A010816(n)` -/
def P8798939129705993137.Spec : Prop :=
  ∀ n, P8798939129705993137.a n = A133089 n

theorem P8798939129705993137.correct : P8798939129705993137.Spec := by
  intro n
  simp only [A133089]

end A133089

/-! ## A133089.P7890681112651006759

`A010816(n)/(-1)^n`
-/

namespace A133089.P7890681112651006759
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A010816 n : ℚ) / ((-1) ^ n : ℚ)

end

end A133089.P7890681112651006759

namespace A133089

/-- `A010816(n)/(-1)^n` -/
def P7890681112651006759.Spec : Prop :=
  ∀ n, P7890681112651006759.a n = (A133089 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7890681112651006759.correct : P7890681112651006759.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A133089] [A133089.P7890681112651006759.a, A133089.P8798939129705993137.a] [A010816, A010816.P9990213171636561186.a, A198954, A198954.P2690440958221023727.a, A374157, A374157.P5715907988378515051.a, A053187, A053187.P5980113714214141663.a]

end A133089

/-! ## A133089.P7354669058349269653

`(-1)^n*Δ[A274094(n)]`
-/

namespace A133089.P7354669058349269653
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274094 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * (f1 (n + 1) - f1 n)

end

end A133089.P7354669058349269653

namespace A133089

/-- `(-1)^n*Δ[A274094(n)]` -/
def P7354669058349269653.Spec : Prop :=
  ∀ n, P7354669058349269653.a n = A133089 n

end A133089

/-! ## A133089.P15761964224675007647

`A010816(n)*A033999(n)`
-/

namespace A133089.P15761964224675007647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010816 n * A033999 n

end

end A133089.P15761964224675007647

namespace A133089

/-- `A010816(n)*A033999(n)` -/
def P15761964224675007647.Spec : Prop :=
  ∀ n, P15761964224675007647.a n = A133089 n

/-- Found by the tactic `unfold_references`. -/
theorem P15761964224675007647.correct : P15761964224675007647.Spec := by
  intro n
  simp only [A133089, Nat.add_sub_cancel, A133089.P15761964224675007647.a, A133089.P8798939129705993137.a, A010816, A010816.P9990213171636561186.a, A033999, A033999.P17703899380244199787.a, A198954, A198954.P2690440958221023727.a, A374157, A374157.P5715907988378515051.a, A053187, A053187.P5980113714214141663.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A133089

/-! ## A133089.P17540641455809790219

`A010816(n)*A106459(n)`
-/

namespace A133089.P17540641455809790219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010816 n * A106459 n

end

end A133089.P17540641455809790219

namespace A133089

/-- `A010816(n)*A106459(n)` -/
def P17540641455809790219.Spec : Prop :=
  ∀ n, P17540641455809790219.a n = A133089 n

end A133089

/-! ## A133089.P8644706329612243426

`A010816(n)*A108086(n)`
-/

namespace A133089.P8644706329612243426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010816 n * A108086 n

end

end A133089.P8644706329612243426

namespace A133089

/-- `A010816(n)*A108086(n)` -/
def P8644706329612243426.Spec : Prop :=
  ∀ n, P8644706329612243426.a n = A133089 n

end A133089

/-! ## A133089.P6347067194928976296

`A010816(n)*A130777(n)`
-/

namespace A133089.P6347067194928976296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010816 n * A130777 n

end

end A133089.P6347067194928976296

namespace A133089

/-- `A010816(n)*A130777(n)` -/
def P6347067194928976296.Spec : Prop :=
  ∀ n, P6347067194928976296.a n = A133089 n

end A133089

/-! ## A133089.P4831835625962520628

`A110242(n)*A198954(n)`
-/

namespace A133089.P4831835625962520628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110242 n * A198954 n

end

end A133089.P4831835625962520628

namespace A133089

/-- `A110242(n)*A198954(n)` -/
def P4831835625962520628.Spec : Prop :=
  ∀ n, P4831835625962520628.a n = A133089 n

end A133089

/-! ## A133089.P3452986667800618991

`A117440(n)*A198954(n)`
-/

namespace A133089.P3452986667800618991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117440 n * A198954 n

end

end A133089.P3452986667800618991

namespace A133089

/-- `A117440(n)*A198954(n)` -/
def P3452986667800618991.Spec : Prop :=
  ∀ n, P3452986667800618991.a n = A133089 n

end A133089

/-! ## A133089.P3911465913204432670

`A136523(n)*A198954(n)`
-/

namespace A133089.P3911465913204432670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136523 n * A198954 n

end

end A133089.P3911465913204432670

namespace A133089

/-- `A136523(n)*A198954(n)` -/
def P3911465913204432670.Spec : Prop :=
  ∀ n, P3911465913204432670.a n = A133089 n

end A133089

/-! ## A133089.P15321553735966264279

`A158020(n)*A198954(n)`
-/

namespace A133089.P15321553735966264279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158020 n * A198954 n

end

end A133089.P15321553735966264279

namespace A133089

/-- `A158020(n)*A198954(n)` -/
def P15321553735966264279.Spec : Prop :=
  ∀ n, P15321553735966264279.a n = A133089 n

end A133089

/-! ## A133089.P8337093978449485909

`A198954(n)*A202389(n)`
-/

namespace A133089.P8337093978449485909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198954 n * A202389 n

end

end A133089.P8337093978449485909

namespace A133089

/-- `A198954(n)*A202389(n)` -/
def P8337093978449485909.Spec : Prop :=
  ∀ n, P8337093978449485909.a n = A133089 n

end A133089

/-! ## A133089.P2060557961050655312

`A198954(n)*A206831(n)`
-/

namespace A133089.P2060557961050655312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198954 n * A206831 n

end

end A133089.P2060557961050655312

namespace A133089

/-- `A198954(n)*A206831(n)` -/
def P2060557961050655312.Spec : Prop :=
  ∀ n, P2060557961050655312.a n = A133089 n

end A133089

/-! ## A133089.P18190540100032305902

`A039961(n+1)*A198954(n)`
-/

namespace A133089.P18190540100032305902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039961 (n + 1) * A198954 n

end

end A133089.P18190540100032305902

namespace A133089

/-- `A039961(n+1)*A198954(n)` -/
def P18190540100032305902.Spec : Prop :=
  ∀ n, P18190540100032305902.a n = A133089 n

end A133089

/-! ## A133089.P13098160739570651955

`A010816(n)*A108299(Δ[A047460(n+1)])`
-/

namespace A133089.P13098160739570651955
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047460 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010816 n * A108299 (f1 (n + 1) - f1 n).toNat

end

end A133089.P13098160739570651955

namespace A133089

/-- `A010816(n)*A108299(Δ[A047460(n+1)])` -/
def P13098160739570651955.Spec : Prop :=
  ∀ n, P13098160739570651955.a n = A133089 n

end A133089

/-! ## A133089.P4290535321774750214

`A010816(n)*A057079(n+2)`
-/

namespace A133089.P4290535321774750214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010816 n * A057079 (n + 2)

end

end A133089.P4290535321774750214

namespace A133089

/-- `A010816(n)*A057079(n+2)` -/
def P4290535321774750214.Spec : Prop :=
  ∀ n, P4290535321774750214.a n = A133089 n

end A133089

/-! ## A133089.P7771650734438116473

`A084930(n)*A106459(n)`
-/

namespace A133089.P7771650734438116473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084930 n * A106459 n

end

end A133089.P7771650734438116473

namespace A133089

/-- `A084930(n)*A106459(n)` -/
def P7771650734438116473.Spec : Prop :=
  ∀ n, P7771650734438116473.a n = A133089 n

end A133089

/-! ## A133089.P12395062968501389793

`A010816(n)*A057077(2*n)`
-/

namespace A133089.P12395062968501389793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010816 n * A057077 (2 * n)

end

end A133089.P12395062968501389793

namespace A133089

/-- `A010816(n)*A057077(2*n)` -/
def P12395062968501389793.Spec : Prop :=
  ∀ n, P12395062968501389793.a n = A133089 n

end A133089

/-! ## A133089.P17194537999320737440

`A198954(n)*A267482(n)`
-/

namespace A133089.P17194537999320737440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198954 n * A267482 n

end

end A133089.P17194537999320737440

namespace A133089

/-- `A198954(n)*A267482(n)` -/
def P17194537999320737440.Spec : Prop :=
  ∀ n, P17194537999320737440.a n = A133089 n

end A133089

/-! ## A133089.P11139088452081591587

`A118404(n)*A198954(n)`
-/

namespace A133089.P11139088452081591587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118404 n * A198954 n

end

end A133089.P11139088452081591587

namespace A133089

/-- `A118404(n)*A198954(n)` -/
def P11139088452081591587.Spec : Prop :=
  ∀ n, P11139088452081591587.a n = A133089 n

end A133089

/-!
# A133090: A133081 * [1,2,3,...].

The programs for A133090, the canonical program `A133090.P2256212901454570226` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A133090 has offset 1).

The definition of A133090 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A133090.P2256212901454570226

`ogf((1+x+3x^2+x^3)/(1-2x^2+x^4))`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A133090

/-- `ogf((1+x+3x^2+x^3)/(1-2x^2+x^4))` -/
def P2256212901454570226.Spec : Prop :=
  ∀ n, P2256212901454570226.a n = A133090 (n + 1)

theorem P2256212901454570226.correct : P2256212901454570226.Spec := by
  intro n
  simp only [A133090, Nat.add_sub_cancel]

end A133090

/-! ## A133090.P4726945751417675011

`3/2*(n+1)-(n+1)/2*(-1)^(n+1)-1`
-/

namespace A133090.P4726945751417675011
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) / 2 * (n + 1 : ℚ) - (n + 1 : ℚ) / 2 * ((-1) ^ (n + 1) : ℚ) - 1

end

end A133090.P4726945751417675011

namespace A133090

/-- `3/2*(n+1)-(n+1)/2*(-1)^(n+1)-1` -/
def P4726945751417675011.Spec : Prop :=
  ∀ n, P4726945751417675011.a n = (A133090 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P4726945751417675011.correct : P4726945751417675011.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A133090, Nat.add_sub_cancel, A133090.P4726945751417675011.a, A133090.P2256212901454570226.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A133090

/-! ## A133090.P4419923647094722089

`lcm(1+n, 2)-1`
-/

namespace A133090.P4419923647094722089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lcm (1 + n) 2 : ℤ) - 1

end

end A133090.P4419923647094722089

namespace A133090

/-- `lcm(1+n, 2)-1` -/
def P4419923647094722089.Spec : Prop :=
  ∀ n, P4419923647094722089.a n = A133090 (n + 1)

end A133090

/-! ## A133090.P17691633656174981611

`or(1, gcd(2, n)*n)`
-/

namespace A133090.P17691633656174981611
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (Nat.gcd 2 n * n)

end

end A133090.P17691633656174981611

namespace A133090

/-- `or(1, gcd(2, n)*n)` -/
def P17691633656174981611.Spec : Prop :=
  ∀ n, (P17691633656174981611.a n : ℤ) = A133090 (n + 1)

end A133090

/-! ## A133090.P2524687144347183679

`C(xor(1, n), n)+n`
-/

namespace A133090.P2524687144347183679
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Nat.xor 1 n) n + n

end

end A133090.P2524687144347183679

namespace A133090

/-- `C(xor(1, n), n)+n` -/
def P2524687144347183679.Spec : Prop :=
  ∀ n, (P2524687144347183679.a n : ℤ) = A133090 (n + 1)

end A133090

/-! ## A133090.P14645786063730352827

`or(1, n*(char[2*n]+1))`
-/

namespace A133090.P14645786063730352827
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (n * ((if ∃ j, f1 j = n then 1 else 0) + 1))

end

end A133090.P14645786063730352827

namespace A133090

/-- `or(1, n*(char[2*n]+1))` -/
def P14645786063730352827.Spec : Prop :=
  ∀ n, (P14645786063730352827.a n : ℤ) = A133090 (n + 1)

end A133090

/-! ## A133090.P17717475577751739394

`∑{d}[or(n, -2), n-1+#]`
-/

namespace A133090.P17717475577751739394
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (n : ℤ) (-2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, ((n : ℤ) - 1 + (d : ℤ))

end

end A133090.P17717475577751739394

namespace A133090

/-- `∑{d}[or(n, -2), n-1+#]` -/
def P17717475577751739394.Spec : Prop :=
  ∀ n, P17717475577751739394.a n = A133090 (n + 1)

end A133090

/-! ## A133090.P4164775121018049659

`(n+1)*(2-n%2)-1`
-/

namespace A133090.P4164775121018049659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (2 - ((n % 2 : ℕ) : ℤ)) - 1

end

end A133090.P4164775121018049659

namespace A133090

/-- `(n+1)*(2-n%2)-1` -/
def P4164775121018049659.Spec : Prop :=
  ∀ n, P4164775121018049659.a n = A133090 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P4164775121018049659.correct : P4164775121018049659.Spec := by
  sequence_tactic Tactics.keepers_merged [A133090] [A133090.P4164775121018049659.a, A133090.P2256212901454570226.a] []

end A133090

/-! ## A133090.P8320917448271192151

`(n+1)*(n+1)%2+n`
-/

namespace A133090.P8320917448271192151
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * ((n + 1) % 2) + n

end

end A133090.P8320917448271192151

namespace A133090

/-- `(n+1)*(n+1)%2+n` -/
def P8320917448271192151.Spec : Prop :=
  ∀ n, (P8320917448271192151.a n : ℤ) = A133090 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P8320917448271192151.correct : P8320917448271192151.Spec := by
  sequence_tactic Tactics.keepers_merged [A133090] [A133090.P8320917448271192151.a, A133090.P2256212901454570226.a] []

end A133090

/-! ## A133090.P17354492399189004520

`a(n-2)+gcd(4, 2*n)` with `a(0)=1, a(1)=1`
-/

namespace A133090.P17354492399189004520
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (n - 2) + Nat.gcd 4 (2 * n)

end

end A133090.P17354492399189004520

namespace A133090

/-- `a(n-2)+gcd(4, 2*n)` -/
def P17354492399189004520.Spec : Prop :=
  ∀ n, (P17354492399189004520.a n : ℤ) = A133090 (n + 1)

end A133090

/-! ## A133090.P6837360035138244907

`floor((2*n+1)/(and(1, n)+1))`
-/

namespace A133090.P6837360035138244907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 * n + 1 : ℚ) / (Nat.land 1 n + 1 : ℚ)⌋

end

end A133090.P6837360035138244907

namespace A133090

/-- `floor((2*n+1)/(and(1, n)+1))` -/
def P6837360035138244907.Spec : Prop :=
  ∀ n, P6837360035138244907.a n = A133090 (n + 1)

end A133090

/-! ## A133090.P17635629240905666406

`Δ[∑[1-a(n-1)]²]+n` with `a(0)=0`
-/

namespace A133090.P17635629240905666406
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f2 =>
  1 - f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + (n : ℤ)

end

end A133090.P17635629240905666406

namespace A133090

/-- `Δ[∑[1-a(n-1)]²]+n` -/
def P17635629240905666406.Spec : Prop :=
  ∀ n, P17635629240905666406.a n = A133090 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P17635629240905666406.correct : P17635629240905666406.Spec := by
  sequence_tactic Tactics.offset_window_closers [A133090] [A133090.P17635629240905666406.f2, A133090.P17635629240905666406.f1, A133090.P17635629240905666406.a, A133090.P2256212901454570226.a] []

end A133090

/-! ## A133090.P5565529298590807892

`((n+1)²+n)%(n+2+n)`
-/

namespace A133090.P5565529298590807892
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 + n) % (n + 2 + n)

end

end A133090.P5565529298590807892

namespace A133090

/-- `((n+1)²+n)%(n+2+n)` -/
def P5565529298590807892.Spec : Prop :=
  ∀ n, (P5565529298590807892.a n : ℤ) = A133090 (n + 1)

end A133090

/-! ## A133090.P16511257003120407846

`floor(Δ[n²]/gcd(n+1, n-1))`
-/

namespace A133090.P16511257003120407846
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((f1 (n + 1) : ℤ) - (f1 n : ℤ) : ℚ) / (Int.gcd (n + 1 : ℤ) ((n : ℤ) - 1) : ℚ)⌋

end

end A133090.P16511257003120407846

namespace A133090

/-- `floor(Δ[n²]/gcd(n+1, n-1))` -/
def P16511257003120407846.Spec : Prop :=
  ∀ n, P16511257003120407846.a n = A133090 (n + 1)

end A133090

/-! ## A133090.P1054493189262328542

`a(n-2)-or(2*n, -4)` with `a(0)=1, a(1)=1`
-/

namespace A133090.P1054493189262328542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (n - 2) - Int.lor (2 * n : ℤ) (-4)

end

end A133090.P1054493189262328542

namespace A133090

/-- `a(n-2)-or(2*n, -4)` -/
def P1054493189262328542.Spec : Prop :=
  ∀ n, P1054493189262328542.a n = A133090 (n + 1)

end A133090

/-! ## A133090.P10543868017555785745

`2*n+1-(n+1)*and(1, n)`
-/

namespace A133090.P10543868017555785745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n + 1 : ℤ) - ((n + 1) * Nat.land 1 n : ℤ)

end

end A133090.P10543868017555785745

namespace A133090

/-- `2*n+1-(n+1)*and(1, n)` -/
def P10543868017555785745.Spec : Prop :=
  ∀ n, P10543868017555785745.a n = A133090 (n + 1)

end A133090

/-! ## A133090.P14235291816381041728

`(n+2)^and(1, n+1)+n-1`
-/

namespace A133090.P14235291816381041728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 2) ^ Nat.land 1 (n + 1) : ℤ) + ((n : ℤ) - 1)

end

end A133090.P14235291816381041728

namespace A133090

/-- `(n+2)^and(1, n+1)+n-1` -/
def P14235291816381041728.Spec : Prop :=
  ∀ n, P14235291816381041728.a n = A133090 (n + 1)

end A133090

/-! ## A133090.P1477949184250484538

`2*n-or(1, a(n-1)-n)` with `a(0)=1`
-/

namespace A133090.P1477949184250484538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (2 * n : ℤ) - Int.lor 1 (a (n - 1) - (n : ℤ))

end

end A133090.P1477949184250484538

namespace A133090

/-- `2*n-or(1, a(n-1)-n)` -/
def P1477949184250484538.Spec : Prop :=
  ∀ n, P1477949184250484538.a n = A133090 (n + 1)

end A133090

/-! ## A133090.P5853643683835111513

`∑{d}[1-a(n-1), n-1+#]` with `a(0)=2`
-/

namespace A133090.P5853643683835111513
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f1 =>
  1 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, ((n : ℤ) - 1 + (d : ℤ))

end

end A133090.P5853643683835111513

namespace A133090

/-- `∑{d}[1-a(n-1), n-1+#]` -/
def P5853643683835111513.Spec : Prop :=
  ∀ n, P5853643683835111513.a n = A133090 (n + 1)

end A133090

/-! ## A133090.P3626287078248087748

`(n+1)*∑[-a(n-1)]+n` with `a(0)=1`
-/

namespace A133090.P3626287078248087748
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  -f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j) + (n : ℤ)

end

end A133090.P3626287078248087748

namespace A133090

/-- `(n+1)*∑[-a(n-1)]+n` -/
def P3626287078248087748.Spec : Prop :=
  ∀ n, P3626287078248087748.a n = A133090 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P3626287078248087748.correct : P3626287078248087748.Spec := by
  sequence_tactic Tactics.offset_window_closers [A133090] [A133090.P3626287078248087748.f1, A133090.P3626287078248087748.a, A133090.P2256212901454570226.a] []

end A133090

/-!
# A133091: A133080 * A002260.

The programs for A133091, the canonical program `A133091.P6564816861379254758` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A133091 has offset 1).

The definition of A133091 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A133091.P6564816861379254758

`gcd(2*A002260(n+1), A128228(n+1))`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A133091

/-- `gcd(2*A002260(n+1), A128228(n+1))` -/
def P6564816861379254758.Spec : Prop :=
  ∀ n, (P6564816861379254758.a n : ℤ) = A133091 (n + 1)

theorem P6564816861379254758.correct : P6564816861379254758.Spec := by
  intro n
  simp only [A133091, Nat.add_sub_cancel]

end A133091

/-! ## A133091.P6271527198203867260

`gcd(A002024(n+1), A114284(n))*A002260(n+1)`
-/

namespace A133091.P6271527198203867260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd (A002024 (n + 1)) (A114284 n) : ℤ) * A002260 (n + 1)

end

end A133091.P6271527198203867260

namespace A133091

/-- `gcd(A002024(n+1), A114284(n))*A002260(n+1)` -/
def P6271527198203867260.Spec : Prop :=
  ∀ n, P6271527198203867260.a n = A133091 (n + 1)

end A133091

/-! ## A133091.P2252998647512838050

`gcd(Δ[A185877(n+1)], A075362(n+1))`
-/

namespace A133091.P2252998647512838050
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185877 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (f1 (n + 1) - f1 n) (A075362 (n + 1))

end

end A133091.P2252998647512838050

namespace A133091

/-- `gcd(Δ[A185877(n+1)], A075362(n+1))` -/
def P2252998647512838050.Spec : Prop :=
  ∀ n, (P2252998647512838050.a n : ℤ) = A133091 (n + 1)

end A133091

/-! ## A133091.P13210197484360001699

`gcd(2, A115718(n))*A002260(n+1)`
-/

namespace A133091.P13210197484360001699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd 2 (A115718 n) : ℤ) * A002260 (n + 1)

end

end A133091.P13210197484360001699

namespace A133091

/-- `gcd(2, A115718(n))*A002260(n+1)` -/
def P13210197484360001699.Spec : Prop :=
  ∀ n, P13210197484360001699.a n = A133091 (n + 1)

end A133091

/-! ## A133091.P13897215854041956304

`A002260(n+1)*A040001(A183110(n+1))`
-/

namespace A133091.P13897215854041956304
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (n + 1) * A040001 (A183110 (n + 1)).toNat

end

end A133091.P13897215854041956304

namespace A133091

/-- `A002260(n+1)*A040001(A183110(n+1))` -/
def P13897215854041956304.Spec : Prop :=
  ∀ n, P13897215854041956304.a n = A133091 (n + 1)

end A133091

/-! ## A133091.P4587262890550677266

`A040001(A183110(n+1))*A194832(A194833(n+1))`
-/

namespace A133091.P4587262890550677266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040001 (A183110 (n + 1)).toNat * A194832 (A194833 (n + 1)).toNat

end

end A133091.P4587262890550677266

namespace A133091

/-- `A040001(A183110(n+1))*A194832(A194833(n+1))` -/
def P4587262890550677266.Spec : Prop :=
  ∀ n, P4587262890550677266.a n = A133091 (n + 1)

end A133091

/-! ## A133091.P16029207662145089599

`A040001(A183110(n+1))*A194905(A194906(n+1))`
-/

namespace A133091.P16029207662145089599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040001 (A183110 (n + 1)).toNat * A194905 (A194906 (n + 1)).toNat

end

end A133091.P16029207662145089599

namespace A133091

/-- `A040001(A183110(n+1))*A194905(A194906(n+1))` -/
def P16029207662145089599.Spec : Prop :=
  ∀ n, P16029207662145089599.a n = A133091 (n + 1)

end A133091

/-! ## A133091.P14446071158199784846

`A040001(A183110(n+1))*A055396(A083221(n+2))`
-/

namespace A133091.P14446071158199784846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040001 (A183110 (n + 1)).toNat * A055396 (A083221 (n + 2)).toNat

end

end A133091.P14446071158199784846

namespace A133091

/-- `A040001(A183110(n+1))*A055396(A083221(n+2))` -/
def P14446071158199784846.Spec : Prop :=
  ∀ n, P14446071158199784846.a n = A133091 (n + 1)

end A133091

/-!
# A133092: Row sums of triangle A133091.

The programs for A133092, the canonical program `A133092.P13968623981935565512` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A133092 has offset 1).

The definition of A133092 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A133092.P73198451692170333

`ogf((1+4x+3x^2+4x^3)/(1-3x^2+3x^4-x^6))`
-/

namespace A133092.P73198451692170333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 4, 3, 4] [1, 0, -3, 0, 3, 0, -1] n

end

end A133092.P73198451692170333

namespace A133092

/-- `ogf((1+4x+3x^2+4x^3)/(1-3x^2+3x^4-x^6))` -/
def P73198451692170333.Spec : Prop :=
  ∀ n, P73198451692170333.a n = A133092 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P73198451692170333.correct : P73198451692170333.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A133092, Nat.add_sub_cancel, A133092.P73198451692170333.a, A133092.P13968623981935565512.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A133092

/-! ## A133092.P15803925130571389574

`(n+1)/4*(3*(n+1)+n*(-1)^(n+1)+1)`
-/

namespace A133092.P15803925130571389574
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / 4 * ((3 * (n + 1) : ℤ) + (n : ℤ) * (-1) ^ (n + 1) + 1 : ℚ)

end

end A133092.P15803925130571389574

namespace A133092

/-- `(n+1)/4*(3*(n+1)+n*(-1)^(n+1)+1)` -/
def P15803925130571389574.Spec : Prop :=
  ∀ n, P15803925130571389574.a n = (A133092 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P15803925130571389574.correct : P15803925130571389574.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp [A133092, Nat.add_sub_cancel, A133092.P15803925130571389574.a, A133092.P13968623981935565512.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 6 =>
      have h2 := ih (m + 4) (by omega)
      have h4 := ih (m + 2) (by omega)
      have h6 := ih m (by omega)
      simp only [A133092, Nat.add_sub_cancel, A133092.P15803925130571389574.a, A133092.P13968623981935565512.a, SequenceMachineLib.memo_apply] at h2 h4 h6 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 6 - 2 = m + 4 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 6 = m by omega, show m + 4 < m + 6 by omega, show m + 2 < m + 6 by omega, show m < m + 6 by omega, ↓reduceIte]
      push_cast at h2 h4 h6 ⊢
      rw [← h2, ← h4, ← h6]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A133092

/-! ## A133092.P13968623981935565512

`3*a(n-2)-3*a(n-4)+a(n-6)` with `a(0)=1, a(1)=4, a(2)=6, a(3)=16, a(4)=15, a(5)=36`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A133092

/-- `3*a(n-2)-3*a(n-4)+a(n-6)` -/
def P13968623981935565512.Spec : Prop :=
  ∀ n, P13968623981935565512.a n = A133092 (n + 1)

theorem P13968623981935565512.correct : P13968623981935565512.Spec := by
  intro n
  simp only [A133092, Nat.add_sub_cancel]

end A133092

/-! ## A133092.P11667498616144772574

`∑[Δ[lcm(C(n, 2), n)]+1]`
-/

namespace A133092.P11667498616144772574
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm (Nat.choose n 2) n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A133092.P11667498616144772574

namespace A133092

/-- `∑[Δ[lcm(C(n, 2), n)]+1]` -/
def P11667498616144772574.Spec : Prop :=
  ∀ n, P11667498616144772574.a n = A133092 (n + 1)

end A133092

/-! ## A133092.P1762689105981169922

`lcm(1+n, ∑[n])+1+n`
-/

namespace A133092.P1762689105981169922
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm (1 + n) (∑ j ∈ Finset.range (n + 1), f1 j) + 1 + n

end

end A133092.P1762689105981169922

namespace A133092

/-- `lcm(1+n, ∑[n])+1+n` -/
def P1762689105981169922.Spec : Prop :=
  ∀ n, (P1762689105981169922.a n : ℤ) = A133092 (n + 1)

end A133092

/-! ## A133092.P10089116826966756053

`(1+gcd(n, ∑[n]))*(n+1)`
-/

namespace A133092.P10089116826966756053
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (1 + Nat.gcd n (∑ j ∈ Finset.range (n + 1), f1 j)) * (n + 1)

end

end A133092.P10089116826966756053

namespace A133092

/-- `(1+gcd(n, ∑[n]))*(n+1)` -/
def P10089116826966756053.Spec : Prop :=
  ∀ n, (P10089116826966756053.a n : ℤ) = A133092 (n + 1)

end A133092

/-! ## A133092.P12331101139785468152

`∑[n]+C(or(1, n+1), n)`
-/

namespace A133092.P12331101139785468152
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + Nat.choose (Nat.lor 1 (n + 1)) n

end

end A133092.P12331101139785468152

namespace A133092

/-- `∑[n]+C(or(1, n+1), n)` -/
def P12331101139785468152.Spec : Prop :=
  ∀ n, (P12331101139785468152.a n : ℤ) = A133092 (n + 1)

end A133092

/-! ## A133092.P16965350429028971576

`∑[n+1]+and(1, n)*∑[n]`
-/

namespace A133092.P16965350429028971576
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + Nat.land 1 n * (∑ j ∈ Finset.range (n + 1), f2 j)

end

end A133092.P16965350429028971576

namespace A133092

/-- `∑[n+1]+and(1, n)*∑[n]` -/
def P16965350429028971576.Spec : Prop :=
  ∀ n, (P16965350429028971576.a n : ℤ) = A133092 (n + 1)

end A133092

/-! ## A133092.P1886962670994032808

`(n+1)*(n/gcd(2, n+2)+1)`
-/

namespace A133092.P1886962670994032808
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) * ((n : ℚ) / (Nat.gcd 2 (n + 2) : ℚ) + 1)

end

end A133092.P1886962670994032808

namespace A133092

/-- `(n+1)*(n/gcd(2, n+2)+1)` -/
def P1886962670994032808.Spec : Prop :=
  ∀ n, P1886962670994032808.a n = (A133092 (n + 1) : ℚ)

end A133092

/-! ## A133092.P13130589361068771199

`(n+1)²-∑[n]%a(n-1)` with `a(0)=1`
-/

namespace A133092.P13130589361068771199
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ((n + 1) ^ 2 : ℤ) - Int.tmod ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) (a (n - 1))

end

end A133092.P13130589361068771199

namespace A133092

/-- `(n+1)²-∑[n]%a(n-1)` -/
def P13130589361068771199.Spec : Prop :=
  ∀ n, P13130589361068771199.a n = A133092 (n + 1)

end A133092

/-! ## A133092.P11501654390986594302

`floor((n+1)²/a(n-1)*∑[n])` with `a(0)=1`
-/

namespace A133092.P11501654390986594302
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌊((n + 1) ^ 2 : ℚ) / (a (n - 1) : ℚ) * ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ)⌋

end

end A133092.P11501654390986594302

namespace A133092

/-- `floor((n+1)²/a(n-1)*∑[n])` -/
def P11501654390986594302.Spec : Prop :=
  ∀ n, P11501654390986594302.a n = A133092 (n + 1)

end A133092

/-! ## A133092.P12443881545380157130

`lcm(C(n+1, 2), C(n+1, n))+n+1`
-/

namespace A133092.P12443881545380157130
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm (Nat.choose (n + 1) 2) (Nat.choose (n + 1) n) + (n + 1)

end

end A133092.P12443881545380157130

namespace A133092

/-- `lcm(C(n+1, 2), C(n+1, n))+n+1` -/
def P12443881545380157130.Spec : Prop :=
  ∀ n, (P12443881545380157130.a n : ℤ) = A133092 (n + 1)

end A133092

/-! ## A133092.P5608537622497235523

`gcd(n+1, n-1)*C(n+1, 2)+n+1`
-/

namespace A133092.P5608537622497235523
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) ((n : ℤ) - 1) * Nat.choose (n + 1) 2 + (n + 1)

end

end A133092.P5608537622497235523

namespace A133092

/-- `gcd(n+1, n-1)*C(n+1, 2)+n+1` -/
def P5608537622497235523.Spec : Prop :=
  ∀ n, (P5608537622497235523.a n : ℤ) = A133092 (n + 1)

end A133092

/-! ## A133092.P170096018204522290

`floor((n+1)*(n+1)/a(n-1)*∑[n])` with `a(0)=1`
-/

namespace A133092.P170096018204522290
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌊(n + 1 : ℚ) * ((n + 1 : ℚ) / (a (n - 1) : ℚ) * ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ))⌋

end

end A133092.P170096018204522290

namespace A133092

/-- `floor((n+1)*(n+1)/a(n-1)*∑[n])` -/
def P170096018204522290.Spec : Prop :=
  ∀ n, P170096018204522290.a n = A133092 (n + 1)

end A133092

/-! ## A133092.P15620239634565672803

`floor(∑[n+1]+a(n-1)^(-1)^(n+1))` with `a(0)=1`
-/

namespace A133092.P15620239634565672803
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌊((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) + (a (n - 1) : ℚ) ^ ((-1) ^ (n + 1) : ℤ)⌋

end

end A133092.P15620239634565672803

namespace A133092

/-- `floor(∑[n+1]+a(n-1)^(-1)^(n+1))` -/
def P15620239634565672803.Spec : Prop :=
  ∀ n, P15620239634565672803.a n = A133092 (n + 1)

end A133092

/-! ## A133092.P13129773203046152228

`A014255(n)-A083392(n)`
-/

namespace A133092.P13129773203046152228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014255 n - A083392 n

end

end A133092.P13129773203046152228

namespace A133092

/-- `A014255(n)-A083392(n)` -/
def P13129773203046152228.Spec : Prop :=
  ∀ n, P13129773203046152228.a n = A133092 (n + 1)

end A133092

/-! ## A133092.P12535208240464405594

`A158416(n)+A066830(n+1)`
-/

namespace A133092.P12535208240464405594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158416 n + A066830 (n + 1)

end

end A133092.P12535208240464405594

namespace A133092

/-- `A158416(n)+A066830(n+1)` -/
def P12535208240464405594.Spec : Prop :=
  ∀ n, P12535208240464405594.a n = A133092 (n + 1)

end A133092

/-! ## A133092.P9574390231822065470

`A266287(n)+A176889(n+1)`
-/

namespace A133092.P9574390231822065470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266287 n + A176889 (n + 1)

end

end A133092.P9574390231822065470

namespace A133092

/-- `A266287(n)+A176889(n+1)` -/
def P9574390231822065470.Spec : Prop :=
  ∀ n, P9574390231822065470.a n = A133092 (n + 1)

end A133092

/-! ## A133092.P9787983791905026116

`A317614(n+1)-A303692(n+1)`
-/

namespace A133092.P9787983791905026116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317614 (n + 1) - A303692 (n + 1)

end

end A133092.P9787983791905026116

namespace A133092

/-- `A317614(n+1)-A303692(n+1)` -/
def P9787983791905026116.Spec : Prop :=
  ∀ n, P9787983791905026116.a n = A133092 (n + 1)

end A133092

/-! ## A133092.P5971659975024664371

`gcd(A130656(n+1), A211158(n+1))`
-/

namespace A133092.P5971659975024664371
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A130656 (n + 1)) (A211158 (n + 1))

end

end A133092.P5971659975024664371

namespace A133092

/-- `gcd(A130656(n+1), A211158(n+1))` -/
def P5971659975024664371.Spec : Prop :=
  ∀ n, (P5971659975024664371.a n : ℤ) = A133092 (n + 1)

end A133092

/-!
# A133094: A007318 * A133080 * A097806, as infinite lower triangular matrices.

The programs for A133094, there is no canonical definition to state claims against.
-/

/-! ## A133094.P16608336236414979626

`A133804(n)+A133084(n+1)-A007318(n)`
-/

namespace A133094.P16608336236414979626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133804 n + A133084 (n + 1) - A007318 n

end

end A133094.P16608336236414979626

/-! ## A133094.P9315184123133757598

`A133804(n)+A131110(n+1)-A133805(n)`
-/

namespace A133094.P9315184123133757598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133804 n + A131110 (n + 1) - A133805 n

end

end A133094.P9315184123133757598

/-! ## A133094.P11181787889812009117

`A133804(n)+A131110(n+1)-(A198321(n+1)+A133567(n+2))`
-/

namespace A133094.P11181787889812009117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133804 n + A131110 (n + 1) - (A198321 (n + 1) + A133567 (n + 2))

end

end A133094.P11181787889812009117

/-! ## A133094.P9401980015032784578

`A108611(A022167(n))+A099375(n)`
-/

namespace A133094.P9401980015032784578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108611 (A022167 n).toNat + A099375 n

end

end A133094.P9401980015032784578

/-! ## A133094.P12088302425809972334

`A108611(A147565(n))+A099375(n)`
-/

namespace A133094.P12088302425809972334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108611 (A147565 n).toNat + A099375 n

end

end A133094.P12088302425809972334

/-!
# A133095: Row sums of triangle A133094.

The programs for A133095, the canonical program `A133095.P8965919824065541320` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A133095 has offset 1).

The definition of A133095 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A133095.P5721960518858331342

`ogf((1-2x^2+2x^3)/(1-4x+5x^2-2x^3))`
-/

namespace A133095.P5721960518858331342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -2, 2] [1, -4, 5, -2] n

end

end A133095.P5721960518858331342

namespace A133095

/-- `ogf((1-2x^2+2x^3)/(1-4x+5x^2-2x^3))` -/
def P5721960518858331342.Spec : Prop :=
  ∀ n, P5721960518858331342.a n = A133095 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P5721960518858331342.correct : P5721960518858331342.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A133095, Nat.add_sub_cancel, A133095.P5721960518858331342.a, A133095.P8965919824065541320.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A133095

/-! ## A133095.P8965919824065541320

`4*a(n-1)-5*a(n-2)+2*a(n-3)` with `a(0)=1, a(1)=4, a(2)=9, a(3)=20`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A133095

/-- `4*a(n-1)-5*a(n-2)+2*a(n-3)` -/
def P8965919824065541320.Spec : Prop :=
  ∀ n, P8965919824065541320.a n = A133095 (n + 1)

theorem P8965919824065541320.correct : P8965919824065541320.Spec := by
  intro n
  simp only [A133095, Nat.add_sub_cancel]

end A133095

/-! ## A133095.P14018854536081965153

`∑[ogf((1-2x^2+2x^3)/(1-3x+2x^2))]`
-/

namespace A133095.P14018854536081965153
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -2, 2] [1, -3, 2] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A133095.P14018854536081965153

namespace A133095

/-- `∑[ogf((1-2x^2+2x^3)/(1-3x+2x^2))]` -/
def P14018854536081965153.Spec : Prop :=
  ∀ n, P14018854536081965153.a n = A133095 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P14018854536081965153.correct : P14018854536081965153.Spec := by
  sequence_tactic Tactics.keepers_merged [A133095] [A133095.P14018854536081965153.f1, A133095.P14018854536081965153.a, A133095.P8965919824065541320.a] []

end A133095

/-! ## A133095.P2602954401535405121

`or(1, 3*2^n-2)-n`
-/

namespace A133095.P2602954401535405121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 ((3 * 2 ^ n : ℤ) - 2) - (n : ℤ)

end

end A133095.P2602954401535405121

namespace A133095

/-- `or(1, 3*2^n-2)-n` -/
def P2602954401535405121.Spec : Prop :=
  ∀ n, P2602954401535405121.a n = A133095 (n + 1)

end A133095

/-! ## A133095.P15846943138343361878

`∑[1+2*a(n-1)]` with `a(0)=1, a(1)=3, a(2)=5`
-/

namespace A133095.P15846943138343361878
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 3, 5] fun n f1 =>
  1 + 2 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A133095.P15846943138343361878

namespace A133095

/-- `∑[1+2*a(n-1)]` -/
def P15846943138343361878.Spec : Prop :=
  ∀ n, (P15846943138343361878.a n : ℤ) = A133095 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P15846943138343361878.correct : P15846943138343361878.Spec := by
  sequence_tactic Tactics.keepers_merged [A133095] [A133095.P15846943138343361878.f1, A133095.P15846943138343361878.a, A133095.P8965919824065541320.a] []

end A133095

/-! ## A133095.P8061719145466505061

`∑[∑[2*a(n-1)]]` with `a(0)=1, a(1)=2, a(2)=2, a(3)=6`
-/

namespace A133095.P8061719145466505061
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 2, 6] fun n f2 =>
  2 * f2 (n - 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A133095.P8061719145466505061

namespace A133095

/-- `∑[∑[2*a(n-1)]]` -/
def P8061719145466505061.Spec : Prop :=
  ∀ n, (P8061719145466505061.a n : ℤ) = A133095 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P8061719145466505061.correct : P8061719145466505061.Spec := by
  sequence_tactic Tactics.keepers_merged [A133095] [A133095.P8061719145466505061.f2, A133095.P8061719145466505061.f1, A133095.P8061719145466505061.a, A133095.P8965919824065541320.a] []

end A133095

/-! ## A133095.P5193789262831730899

`2*a(n-1)-1+n` with `a(0)=1, a(1)=4`
-/

namespace A133095.P5193789262831730899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n a =>
  2 * a (n - 1) - 1 + (n : ℤ)

end

end A133095.P5193789262831730899

namespace A133095

/-- `2*a(n-1)-1+n` -/
def P5193789262831730899.Spec : Prop :=
  ∀ n, P5193789262831730899.a n = A133095 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P5193789262831730899.correct : P5193789262831730899.Spec := by
  sequence_tactic Tactics.keepers_merged [A133095] [A133095.P5193789262831730899.a, A133095.P8965919824065541320.a] []

end A133095

/-! ## A133095.P11706986077344655569

`2*a(n-1)-(1-n)` with `a(0)=1, a(1)=4`
-/

namespace A133095.P11706986077344655569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n a =>
  2 * a (n - 1) - (1 - (n : ℤ))

end

end A133095.P11706986077344655569

namespace A133095

/-- `2*a(n-1)-(1-n)` -/
def P11706986077344655569.Spec : Prop :=
  ∀ n, P11706986077344655569.a n = A133095 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P11706986077344655569.correct : P11706986077344655569.Spec := by
  sequence_tactic Tactics.keepers_merged [A133095] [A133095.P11706986077344655569.a, A133095.P8965919824065541320.a] []

end A133095

/-! ## A133095.P761406198427818591

`∑[a(n-1)+a(n-1)+1]` with `a(0)=1, a(1)=3, a(2)=5`
-/

namespace A133095.P761406198427818591
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 3, 5] fun n f1 =>
  f1 (n - 1) + (f1 (n - 1) + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A133095.P761406198427818591

namespace A133095

/-- `∑[a(n-1)+a(n-1)+1]` -/
def P761406198427818591.Spec : Prop :=
  ∀ n, (P761406198427818591.a n : ℤ) = A133095 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P761406198427818591.correct : P761406198427818591.Spec := by
  sequence_tactic Tactics.keepers_merged [A133095] [A133095.P761406198427818591.f1, A133095.P761406198427818591.a, A133095.P8965919824065541320.a] []

end A133095

/-! ## A133095.P1195280278293757988

`a(n-1)-1+a(n-1)+n` with `a(0)=1, a(1)=4`
-/

namespace A133095.P1195280278293757988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n a =>
  a (n - 1) - 1 + (a (n - 1) + (n : ℤ))

end

end A133095.P1195280278293757988

namespace A133095

/-- `a(n-1)-1+a(n-1)+n` -/
def P1195280278293757988.Spec : Prop :=
  ∀ n, P1195280278293757988.a n = A133095 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P1195280278293757988.correct : P1195280278293757988.Spec := by
  sequence_tactic Tactics.keepers_merged [A133095] [A133095.P1195280278293757988.a, A133095.P8965919824065541320.a] []

end A133095

/-! ## A133095.P10490196840470078984

`n-(1-a(n-1)-a(n-1))` with `a(0)=1, a(1)=4`
-/

namespace A133095.P10490196840470078984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n a =>
  (n : ℤ) - (1 - a (n - 1) - a (n - 1))

end

end A133095.P10490196840470078984

namespace A133095

/-- `n-(1-a(n-1)-a(n-1))` -/
def P10490196840470078984.Spec : Prop :=
  ∀ n, P10490196840470078984.a n = A133095 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P10490196840470078984.correct : P10490196840470078984.Spec := by
  sequence_tactic Tactics.keepers_merged [A133095] [A133095.P10490196840470078984.a, A133095.P8965919824065541320.a] []

end A133095

/-! ## A133095.P4400653961528373259

`∑[A290114(n)]`
-/

namespace A133095.P4400653961528373259
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290114 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A133095.P4400653961528373259

namespace A133095

/-- `∑[A290114(n)]` -/
def P4400653961528373259.Spec : Prop :=
  ∀ n, P4400653961528373259.a n = A133095 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4400653961528373259.correct : P4400653961528373259.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A133095] [A133095.P4400653961528373259.f1, A133095.P4400653961528373259.a, A133095.P8965919824065541320.a] [A290114, A290114.P18261043994628863072.a]

end A133095

/-! ## A133095.P30571032504392505

`A052940(n)-n`
-/

namespace A133095.P30571032504392505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052940 n - (n : ℤ)

end

end A133095.P30571032504392505

namespace A133095

/-- `A052940(n)-n` -/
def P30571032504392505.Spec : Prop :=
  ∀ n, P30571032504392505.a n = A133095 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P30571032504392505.correct : P30571032504392505.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A133095] [A133095.P30571032504392505.a, A133095.P8965919824065541320.a] [A052940, A052940.P7058618808239715527.a]

end A133095

/-! ## A133095.P18043758362896606296

`∑[A058764(n)-1]`
-/

namespace A133095.P18043758362896606296
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058764 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A133095.P18043758362896606296

namespace A133095

/-- `∑[A058764(n)-1]` -/
def P18043758362896606296.Spec : Prop :=
  ∀ n, P18043758362896606296.a n = A133095 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18043758362896606296.correct : P18043758362896606296.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A133095] [A133095.P18043758362896606296.f1, A133095.P18043758362896606296.a, A133095.P8965919824065541320.a] [A058764, A058764.P7242570610008364563.a]

end A133095

/-! ## A133095.P11007110715491431711

`∑[or(1, A055010(n))]`
-/

namespace A133095.P11007110715491431711
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A055010 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A133095.P11007110715491431711

namespace A133095

/-- `∑[or(1, A055010(n))]` -/
def P11007110715491431711.Spec : Prop :=
  ∀ n, P11007110715491431711.a n = A133095 (n + 1)

end A133095

/-! ## A133095.P9270256815670811687

`∑[or(1, A083329(n))]`
-/

namespace A133095.P9270256815670811687
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A083329 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A133095.P9270256815670811687

namespace A133095

/-- `∑[or(1, A083329(n))]` -/
def P9270256815670811687.Spec : Prop :=
  ∀ n, P9270256815670811687.a n = A133095 (n + 1)

end A133095

/-! ## A133095.P12952827239714624540

`∑[A369491(n)]+n`
-/

namespace A133095.P12952827239714624540
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369491 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A133095.P12952827239714624540

namespace A133095

/-- `∑[A369491(n)]+n` -/
def P12952827239714624540.Spec : Prop :=
  ∀ n, P12952827239714624540.a n = A133095 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12952827239714624540.correct : P12952827239714624540.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A133095] [A133095.P12952827239714624540.f1, A133095.P12952827239714624540.a, A133095.P8965919824065541320.a] [A369491, A369491.P5983696684221611342.a]

end A133095

/-! ## A133095.P12201567423893568046

`∑[∑[A111286(n)]]+n`
-/

namespace A133095.P12201567423893568046
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111286 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A133095.P12201567423893568046

namespace A133095

/-- `∑[∑[A111286(n)]]+n` -/
def P12201567423893568046.Spec : Prop :=
  ∀ n, P12201567423893568046.a n = A133095 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12201567423893568046.correct : P12201567423893568046.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A133095] [A133095.P12201567423893568046.f2, A133095.P12201567423893568046.f1, A133095.P12201567423893568046.a, A133095.P8965919824065541320.a] [A111286, A111286.P3549598627187142190.a]

end A133095

/-! ## A133095.P7570144576543619180

`∑[A087009(n+2)-1]`
-/

namespace A133095.P7570144576543619180
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087009 (n + 2) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A133095.P7570144576543619180

namespace A133095

/-- `∑[A087009(n+2)-1]` -/
def P7570144576543619180.Spec : Prop :=
  ∀ n, P7570144576543619180.a n = A133095 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7570144576543619180.correct : P7570144576543619180.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A133095] [A133095.P7570144576543619180.f1, A133095.P7570144576543619180.a, A133095.P8965919824065541320.a] [A087009, A087009.P13096117452438324756.a]

end A133095

/-! ## A133095.P6032118819376952604

`∑[or(1, A266550(n+2))]`
-/

namespace A133095.P6032118819376952604
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A266550 (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A133095.P6032118819376952604

namespace A133095

/-- `∑[or(1, A266550(n+2))]` -/
def P6032118819376952604.Spec : Prop :=
  ∀ n, P6032118819376952604.a n = A133095 (n + 1)

end A133095

/-!
# A133096: a(n) = A079848(n) - A062294(n).

The programs for A133096, there is no canonical definition to state claims against.
-/

/-! ## A133096.P12063114683377469528

`A079848(n+1)-A062294(n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A133096.P12063114683377469528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079848 (n + 1) - A062294 (n + 1)

end

end A133096.P12063114683377469528

/-! ## A133096.P13230003454594645622

`∑[A079849(abs(1-n)+1)]-A062294(n+1)`
-/

namespace A133096.P13230003454594645622
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079849 (|1 - (n : ℤ)| + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A062294 (n + 1)

end

end A133096.P13230003454594645622

/-! ## A133096.P6582274788511779317

`∑[A079849(C(2, n+2)+n)]+1-A062294(n+1)`
-/

namespace A133096.P6582274788511779317
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079849 (Nat.choose 2 (n + 2) + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1 - A062294 (n + 1)

end

end A133096.P6582274788511779317

/-! ## A133096.P13633862592160003614

`∑[A079849(n+1-round(n/(n+1)))]+1-A062294(n+1)`
-/

namespace A133096.P13633862592160003614
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079849 ((n + 1 : ℤ) - SequenceMachineLib.roundAway ((n : ℚ) / (n + 1 : ℚ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1 - A062294 (n + 1)

end

end A133096.P13633862592160003614

/-! ## A133096.P14574095759270245398

`∑[A079849(A028310(n))]-A062294(n+1)+1`
-/

namespace A133096.P14574095759270245398
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079849 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A062294 (n + 1) + 1

end

end A133096.P14574095759270245398

/-!
# A133097: a(n) = A005282(n) - A011185(n-1).

The programs for A133097, there is no canonical definition to state claims against.
-/

/-! ## A133097.P3289829792694167111

`A005282(n+1)-A011185(n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A133097.P3289829792694167111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005282 (n + 1) - A011185 (n + 1)

end

end A133097.P3289829792694167111

/-! ## A133097.P11174539152638421375

`A025582(1+n)-A010672(n)`
-/

namespace A133097.P11174539152638421375
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025582 (1 + n) - A010672 n

end

end A133097.P11174539152638421375

/-! ## A133097.P16477250649887128814

`A005282(n+1)-(A010672(n)+1)`
-/

namespace A133097.P16477250649887128814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005282 (n + 1) - (A010672 n + 1)

end

end A133097.P16477250649887128814

/-! ## A133097.P15559127901279254140

`A025582(n+1)+1-A011185(n+1)`
-/

namespace A133097.P15559127901279254140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025582 (n + 1) + (1 - A011185 (n + 1))

end

end A133097.P15559127901279254140

/-! ## A133097.P11261359978431196904

`A284917(1+n)+n-(A010672(n)+1)`
-/

namespace A133097.P11261359978431196904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284917 (1 + n) + (n : ℤ) - (A010672 n + 1)

end

end A133097.P11261359978431196904

/-! ## A133097.P6025628140267995724

`A284917(1+n)+n-A011185(n+1)`
-/

namespace A133097.P6025628140267995724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284917 (1 + n) + (n : ℤ) - A011185 (n + 1)

end

end A133097.P6025628140267995724

/-! ## A133097.P5576253747190442696

`A284917(n+1)+A023443(n)-A010672(n)`
-/

namespace A133097.P5576253747190442696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284917 (n + 1) + (A023443 n - A010672 n)

end

end A133097.P5576253747190442696

/-! ## A133097.P2356471045849189317

`A284917(n+1)-(A024000(n)+A010672(n))`
-/

namespace A133097.P2356471045849189317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284917 (n + 1) - (A024000 n + A010672 n)

end

end A133097.P2356471045849189317

