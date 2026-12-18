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
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C039
import Seq.B000.C041
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C050
import Seq.B000.C053
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C005
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C012
import Seq.B002.C000
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B002.C007
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B004.C000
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

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A290101: a(n) = dropping time for the modified Collatz problem, where x -> 3x+1 if x is odd, and x -> either x/2 or 3x+1 if x is even (minimal number of any such steps to reach a lower number than the starting value n); a(1) = 0 by convention.

The programs for A290101, there is no canonical definition to state claims against.
-/

/-! ## A290101.P14776183031780004321

`A102419(n+1)%A053806(A122271(n+1))`
-/

namespace A290101.P14776183031780004321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A102419 (n + 1)) (A053806 (A122271 (n + 1)).toNat)

end

end A290101.P14776183031780004321

/-! ## A290101.P11472517652530360688

`A102419(n+1)%A031166(A050068(n+1))`
-/

namespace A290101.P11472517652530360688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A102419 (n + 1)) (A031166 (A050068 (n + 1)).toNat)

end

end A290101.P11472517652530360688

/-! ## A290101.P13545256545262669834

`(A074473(n+1)-1)%A031166(A050068(n+1))`
-/

namespace A290101.P13545256545262669834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A074473 (n + 1) - 1) (A031166 (A050068 (n + 1)).toNat)

end

end A290101.P13545256545262669834

/-! ## A290101.P2333008313103284603

`A023443(A074473(n+1))%A031166(A050068(n+1))`
-/

namespace A290101.P2333008313103284603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A023443 (A074473 (n + 1)).toNat) (A031166 (A050068 (n + 1)).toNat)

end

end A290101.P2333008313103284603

/-! ## A290101.P4612580249904059600

`A024164(6*A074473(n+1))%A162825(A010078(n+1))`
-/

namespace A290101.P4612580249904059600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A024164 (6 * A074473 (n + 1)).toNat) (A162825 (A010078 (n + 1)).toNat)

end

end A290101.P4612580249904059600

/-!
# A290103: a(n) = LCM of the prime indices in prime factorization of n, a(1) = 1.

The programs for A290103, the canonical program `A290103.P853139199396572341` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290103 has offset 1).

The definition of A290103 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A290103.P853139199396572341

`lcm(A055396(n+1), a(A028234(n+1)-1))` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A290103

/-- `lcm(A055396(n+1), a(A028234(n+1)-1))` -/
def P853139199396572341.Spec : Prop :=
  ∀ n, (P853139199396572341.a n : ℤ) = A290103 (n + 1)

theorem P853139199396572341.correct : P853139199396572341.Spec := by
  intro n
  simp only [A290103, Nat.add_sub_cancel]

end A290103

/-! ## A290103.P3406086333407020993

`A316431(2*(1+n))`
-/

namespace A290103.P3406086333407020993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316431 (2 * (1 + n))

end

end A290103.P3406086333407020993

namespace A290103

/-- `A316431(2*(1+n))` -/
def P3406086333407020993.Spec : Prop :=
  ∀ n, P3406086333407020993.a n = A290103 (n + 1)

end A290103

/-! ## A290103.P5680525012543231416

`A328219(A064989(1+n))`
-/

namespace A290103.P5680525012543231416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328219 (A064989 (1 + n)).toNat

end

end A290103.P5680525012543231416

namespace A290103

/-- `A328219(A064989(1+n))` -/
def P5680525012543231416.Spec : Prop :=
  ∀ n, P5680525012543231416.a n = A290103 (n + 1)

end A290103

/-! ## A290103.P11441140381554392065

`A003963(n+1)/A290104(n+1)`
-/

namespace A290103.P11441140381554392065
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003963 (n + 1) : ℚ) / (A290104 (n + 1) : ℚ)

end

end A290103.P11441140381554392065

namespace A290103

/-- `A003963(n+1)/A290104(n+1)` -/
def P11441140381554392065.Spec : Prop :=
  ∀ n, P11441140381554392065.a n = (A290103 (n + 1) : ℚ)

end A290103

/-! ## A290103.P8494765886141264009

`A156061(n+1)/A290105(n+1)`
-/

namespace A290103.P8494765886141264009
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A156061 (n + 1) : ℚ) / (A290105 (n + 1) : ℚ)

end

end A290103.P8494765886141264009

namespace A290103

/-- `A156061(n+1)/A290105(n+1)` -/
def P8494765886141264009.Spec : Prop :=
  ∀ n, P8494765886141264009.a n = (A290103 (n + 1) : ℚ)

end A290103

/-! ## A290103.P1218176359527164440

`A003963(A007947(n+1))/A290105(n+1)`
-/

namespace A290103.P1218176359527164440
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003963 (A007947 (n + 1)).toNat : ℚ) / (A290105 (n + 1) : ℚ)

end

end A290103.P1218176359527164440

namespace A290103

/-- `A003963(A007947(n+1))/A290105(n+1)` -/
def P1218176359527164440.Spec : Prop :=
  ∀ n, P1218176359527164440.a n = (A290103 (n + 1) : ℚ)

end A290103

/-! ## A290103.P14811999400235498434

`A156061(n+1)/A290104(A007947(n+1))`
-/

namespace A290103.P14811999400235498434
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A156061 (n + 1) : ℚ) / (A290104 (A007947 (n + 1)).toNat : ℚ)

end

end A290103.P14811999400235498434

namespace A290103

/-- `A156061(n+1)/A290104(A007947(n+1))` -/
def P14811999400235498434.Spec : Prop :=
  ∀ n, P14811999400235498434.a n = (A290103 (n + 1) : ℚ)

end A290103

/-! ## A290103.P17882534999367298181

`A003963(n+1)/(A290105(n+1)*A290106(n+1))`
-/

namespace A290103.P17882534999367298181
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003963 (n + 1) : ℚ) / (A290105 (n + 1) * A290106 (n + 1) : ℚ)

end

end A290103.P17882534999367298181

namespace A290103

/-- `A003963(n+1)/(A290105(n+1)*A290106(n+1))` -/
def P17882534999367298181.Spec : Prop :=
  ∀ n, P17882534999367298181.a n = (A290103 (n + 1) : ℚ)

end A290103

/-! ## A290103.P13806569326610878263

`A156061(n+1)/A290104(n+1)*A290106(n+1)`
-/

namespace A290103.P13806569326610878263
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A156061 (n + 1) : ℚ) / (A290104 (n + 1) : ℚ) * (A290106 (n + 1) : ℚ)

end

end A290103.P13806569326610878263

namespace A290103

/-- `A156061(n+1)/A290104(n+1)*A290106(n+1)` -/
def P13806569326610878263.Spec : Prop :=
  ∀ n, P13806569326610878263.a n = (A290103 (n + 1) : ℚ)

end A290103

/-! ## A290103.P6067307129493063871

`A290104((n+1)²)/A290104(n+1)²`
-/

namespace A290103.P6067307129493063871
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A290104 ((n + 1) ^ 2) : ℚ) / (A290104 (n + 1) ^ 2 : ℚ)

end

end A290103.P6067307129493063871

namespace A290103

/-- `A290104((n+1)²)/A290104(n+1)²` -/
def P6067307129493063871.Spec : Prop :=
  ∀ n, P6067307129493063871.a n = (A290103 (n + 1) : ℚ)

end A290103

/-!
# A290104: a(n) = A003963(n) / A290103(n).

The programs for A290104, the canonical program `A290104.P8109031732429300831` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290104 has offset 1).

The definition of A290104 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A290104.P8109031732429300831

`A003963(n+1)/A290103(n+1)`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A290104

/-- `A003963(n+1)/A290103(n+1)` -/
def P8109031732429300831.Spec : Prop :=
  ∀ n, P8109031732429300831.a n = (A290104 (n + 1) : ℚ)

end A290104

/-! ## A290104.P17127957534548078821

`A290105(n+1)*A290106(n+1)`
-/

namespace A290104.P17127957534548078821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290105 (n + 1) * A290106 (n + 1)

end

end A290104.P17127957534548078821

namespace A290104

/-- `A290105(n+1)*A290106(n+1)` -/
def P17127957534548078821.Spec : Prop :=
  ∀ n, P17127957534548078821.a n = A290104 (n + 1)

end A290104

/-! ## A290104.P2627166984834252640

`A003963(n+1)/A316431(2*(n+1))`
-/

namespace A290104.P2627166984834252640
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003963 (n + 1) : ℚ) / (A316431 (2 * (n + 1)) : ℚ)

end

end A290104.P2627166984834252640

namespace A290104

/-- `A003963(n+1)/A316431(2*(n+1))` -/
def P2627166984834252640.Spec : Prop :=
  ∀ n, P2627166984834252640.a n = (A290104 (n + 1) : ℚ)

end A290104

/-! ## A290104.P14016254354156256786

`A003963(n+1)/A328219(A064989(n+1))`
-/

namespace A290104.P14016254354156256786
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003963 (n + 1) : ℚ) / (A328219 (A064989 (n + 1)).toNat : ℚ)

end

end A290104.P14016254354156256786

namespace A290104

/-- `A003963(n+1)/A328219(A064989(n+1))` -/
def P14016254354156256786.Spec : Prop :=
  ∀ n, P14016254354156256786.a n = (A290104 (n + 1) : ℚ)

end A290104

/-! ## A290104.P10730129217247271281

`A003963(n+1)/A156061(n+1)*A290105(n+1)`
-/

namespace A290104.P10730129217247271281
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003963 (n + 1) : ℚ) / (A156061 (n + 1) : ℚ) * (A290105 (n + 1) : ℚ)

end

end A290104.P10730129217247271281

namespace A290104

/-- `A003963(n+1)/A156061(n+1)*A290105(n+1)` -/
def P10730129217247271281.Spec : Prop :=
  ∀ n, P10730129217247271281.a n = (A290104 (n + 1) : ℚ)

end A290104

/-! ## A290104.P15712502693906068948

`A156061(n+1)/A290103(n+1)*A290106(n+1)`
-/

namespace A290104.P15712502693906068948
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A156061 (n + 1) : ℚ) / (A290103 (n + 1) : ℚ) * (A290106 (n + 1) : ℚ)

end

end A290104.P15712502693906068948

namespace A290104

/-- `A156061(n+1)/A290103(n+1)*A290106(n+1)` -/
def P15712502693906068948.Spec : Prop :=
  ∀ n, P15712502693906068948.a n = (A290104 (n + 1) : ℚ)

end A290104

/-! ## A290104.P10582023537627899546

`A003963(n+1)/A003963(A327389(n+1))`
-/

namespace A290104.P10582023537627899546
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003963 (n + 1) : ℚ) / (A003963 (A327389 (n + 1)).toNat : ℚ)

end

end A290104.P10582023537627899546

namespace A290104

/-- `A003963(n+1)/A003963(A327389(n+1))` -/
def P10582023537627899546.Spec : Prop :=
  ∀ n, P10582023537627899546.a n = (A290104 (n + 1) : ℚ)

end A290104

/-!
# A290105: a(n) = A156061(n) / A290103(n).

The programs for A290105, the canonical program `A290105.P1795038591831729009` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290105 has offset 1).

The definition of A290105 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A290105.P1795038591831729009

`A156061(n+1)/A290103(n+1)`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A290105

/-- `A156061(n+1)/A290103(n+1)` -/
def P1795038591831729009.Spec : Prop :=
  ∀ n, P1795038591831729009.a n = (A290105 (n + 1) : ℚ)

end A290105

/-! ## A290105.P4794394113771903656

`A290104(∏{p}[1+n, #])`
-/

namespace A290105.P4794394113771903656
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290104 (∏ p ∈ Nat.primeFactors (f1 n), p)

end

end A290105.P4794394113771903656

namespace A290105

/-- `A290104(∏{p}[1+n, #])` -/
def P4794394113771903656.Spec : Prop :=
  ∀ n, P4794394113771903656.a n = A290105 (n + 1)

end A290105

/-! ## A290105.P15979178148616716669

`A290104(n+1)/A290106(n+1)`
-/

namespace A290105.P15979178148616716669
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A290104 (n + 1) : ℚ) / (A290106 (n + 1) : ℚ)

end

end A290105.P15979178148616716669

namespace A290105

/-- `A290104(n+1)/A290106(n+1)` -/
def P15979178148616716669.Spec : Prop :=
  ∀ n, P15979178148616716669.a n = (A290105 (n + 1) : ℚ)

end A290105

/-! ## A290105.P12739463789656174095

`A156061(n+1)/A003963(n+1)*A290104(n+1)`
-/

namespace A290105.P12739463789656174095
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A156061 (n + 1) : ℚ) / (A003963 (n + 1) : ℚ) * (A290104 (n + 1) : ℚ)

end

end A290105.P12739463789656174095

namespace A290105

/-- `A156061(n+1)/A003963(n+1)*A290104(n+1)` -/
def P12739463789656174095.Spec : Prop :=
  ∀ n, P12739463789656174095.a n = (A290105 (n + 1) : ℚ)

end A290105

/-! ## A290105.P14684144042894207564

`A156061(n+1)/∏{p}[A327389(n+1), A061395(#)]`
-/

namespace A290105.P14684144042894207564
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327389 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A156061 (n + 1) : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n).natAbs, A061395 p : ℤ) : ℚ)

end

end A290105.P14684144042894207564

namespace A290105

/-- `A156061(n+1)/∏{p}[A327389(n+1), A061395(#)]` -/
def P14684144042894207564.Spec : Prop :=
  ∀ n, P14684144042894207564.a n = (A290105 (n + 1) : ℚ)

end A290105

/-! ## A290105.P15274738468604635233

`A156061(n+1)/∏{p}[A327389(n+1), A338568(#)]`
-/

namespace A290105.P15274738468604635233
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327389 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A156061 (n + 1) : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n).natAbs, A338568 p : ℤ) : ℚ)

end

end A290105.P15274738468604635233

namespace A290105

/-- `A156061(n+1)/∏{p}[A327389(n+1), A338568(#)]` -/
def P15274738468604635233.Spec : Prop :=
  ∀ n, P15274738468604635233.a n = (A290105 (n + 1) : ℚ)

end A290105

/-! ## A290105.P5235597837226066170

`A156061(n+1)/∏{p}[A327389(n+1), A338569(#)]`
-/

namespace A290105.P5235597837226066170
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327389 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A156061 (n + 1) : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n).natAbs, A338569 p : ℤ) : ℚ)

end

end A290105.P5235597837226066170

namespace A290105

/-- `A156061(n+1)/∏{p}[A327389(n+1), A338569(#)]` -/
def P5235597837226066170.Spec : Prop :=
  ∀ n, P5235597837226066170.a n = (A290105 (n + 1) : ℚ)

end A290105

/-! ## A290105.P2614474555050471331

`A373217(A008268(n))`
-/

namespace A290105.P2614474555050471331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373217 (A008268 n).toNat

end

end A290105.P2614474555050471331

namespace A290105

/-- `A373217(A008268(n))` -/
def P2614474555050471331.Spec : Prop :=
  ∀ n, P2614474555050471331.a n = A290105 (n + 1)

end A290105

/-! ## A290105.P2508279986051781073

`A078379(A400351(n))`
-/

namespace A290105.P2508279986051781073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078379 (A400351 n).toNat

end

end A290105.P2508279986051781073

namespace A290105

/-- `A078379(A400351(n))` -/
def P2508279986051781073.Spec : Prop :=
  ∀ n, P2508279986051781073.a n = A290105 (n + 1)

end A290105

/-!
# A290106: a(1) = 1; for n > 1, if n = Product prime(k)^e(k), then a(n) = Product (k)^(e(k)-1).

The programs for A290106, the canonical program `A290106.P12749971107555885401` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290106 has offset 1).

The definition of A290106 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A290106.P9266108604319048439

`A003963(A003557(n+1))`
-/

namespace A290106.P9266108604319048439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (A003557 (n + 1)).toNat

end

end A290106.P9266108604319048439

namespace A290106

/-- `A003963(A003557(n+1))` -/
def P9266108604319048439.Spec : Prop :=
  ∀ n, P9266108604319048439.a n = A290106 (n + 1)

end A290106

/-! ## A290106.P7437856700166294955

`A003963((n+1)/A007947(n+1))`
-/

namespace A290106.P7437856700166294955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (A007947 (n + 1) : ℚ))).toNat

end

end A290106.P7437856700166294955

namespace A290106

/-- `A003963((n+1)/A007947(n+1))` -/
def P7437856700166294955.Spec : Prop :=
  ∀ n, P7437856700166294955.a n = A290106 (n + 1)

end A290106

/-! ## A290106.P12749971107555885401

`A003963(n+1)/A156061(n+1)`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A290106

/-- `A003963(n+1)/A156061(n+1)` -/
def P12749971107555885401.Spec : Prop :=
  ∀ n, P12749971107555885401.a n = (A290106 (n + 1) : ℚ)

end A290106

/-! ## A290106.P2422861717813107581

`A003963((1+n)/∏{p}[n+1, #])`
-/

namespace A290106.P2422861717813107581
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (SequenceMachineLib.roundAway ((1 + n : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ))).toNat

end

end A290106.P2422861717813107581

namespace A290106

/-- `A003963((1+n)/∏{p}[n+1, #])` -/
def P2422861717813107581.Spec : Prop :=
  ∀ n, P2422861717813107581.a n = A290106 (n + 1)

end A290106

/-! ## A290106.P10591884034105691220

`A290104(n+1)/A290105(n+1)`
-/

namespace A290106.P10591884034105691220
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A290104 (n + 1) : ℚ) / (A290105 (n + 1) : ℚ)

end

end A290106.P10591884034105691220

namespace A290106

/-- `A290104(n+1)/A290105(n+1)` -/
def P10591884034105691220.Spec : Prop :=
  ∀ n, P10591884034105691220.a n = (A290106 (n + 1) : ℚ)

end A290106

/-! ## A290106.P12367948851047552982

`A290104(n+1)/A290104(A007947(n+1))`
-/

namespace A290106.P12367948851047552982
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A290104 (n + 1) : ℚ) / (A290104 (A007947 (n + 1)).toNat : ℚ)

end

end A290106.P12367948851047552982

namespace A290106

/-- `A290104(n+1)/A290104(A007947(n+1))` -/
def P12367948851047552982.Spec : Prop :=
  ∀ n, P12367948851047552982.a n = (A290106 (n + 1) : ℚ)

end A290106

/-! ## A290106.P16468014840731751448

`A003963(n+1)/(A003963(n+1)-A380986(n+1))`
-/

namespace A290106.P16468014840731751448
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003963 (n + 1) : ℚ) / (A003963 (n + 1) - A380986 (n + 1) : ℚ)

end

end A290106.P16468014840731751448

namespace A290106

/-- `A003963(n+1)/(A003963(n+1)-A380986(n+1))` -/
def P16468014840731751448.Spec : Prop :=
  ∀ n, P16468014840731751448.a n = (A290106 (n + 1) : ℚ)

end A290106

/-! ## A290106.P5203514228974879786

`A003963(n+1)/(A290103(n+1)*A290105(n+1))`
-/

namespace A290106.P5203514228974879786
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003963 (n + 1) : ℚ) / (A290103 (n + 1) * A290105 (n + 1) : ℚ)

end

end A290106.P5203514228974879786

namespace A290106

/-- `A003963(n+1)/(A290103(n+1)*A290105(n+1))` -/
def P5203514228974879786.Spec : Prop :=
  ∀ n, P5203514228974879786.a n = (A290106 (n + 1) : ℚ)

end A290106

/-! ## A290106.P9496202165692936816

`A290103(n+1)/A156061(n+1)*A290104(n+1)`
-/

namespace A290106.P9496202165692936816
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A290103 (n + 1) : ℚ) / (A156061 (n + 1) : ℚ) * (A290104 (n + 1) : ℚ)

end

end A290106.P9496202165692936816

namespace A290106

/-- `A290103(n+1)/A156061(n+1)*A290104(n+1)` -/
def P9496202165692936816.Spec : Prop :=
  ∀ n, P9496202165692936816.a n = (A290106 (n + 1) : ℚ)

end A290106

/-! ## A290106.P1195760154298584269

`∏{e}[A181821((n+1)/∏{p}[n+1, #]), #]`
-/

namespace A290106.P1195760154298584269
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181821 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f2 n), p : ℕ) : ℚ))).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A290106.P1195760154298584269

namespace A290106

/-- `∏{e}[A181821((n+1)/∏{p}[n+1, #]), #]` -/
def P1195760154298584269.Spec : Prop :=
  ∀ n, (P1195760154298584269.a n : ℤ) = A290106 (n + 1)

end A290106

/-!
# A290107: a(1) = 1; for n > 1, a(n) = product of distinct exponents in the prime factorization of n.

The programs for A290107, the canonical program `A290107.P16586556878278965706` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290107 has offset 1).

The definition of A290107 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A290107.P16586556878278965706

`A156061(A181819(n+1))`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A290107

/-- `A156061(A181819(n+1))` -/
def P16586556878278965706.Spec : Prop :=
  ∀ n, P16586556878278965706.a n = A290107 (n + 1)

theorem P16586556878278965706.correct : P16586556878278965706.Spec := by
  intro n
  simp only [A290107, Nat.add_sub_cancel]

end A290107

/-! ## A290107.P13174289711486750331

`∏{e}[A328400(n+1), #]`
-/

namespace A290107.P13174289711486750331
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328400 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A290107.P13174289711486750331

namespace A290107

/-- `∏{e}[A328400(n+1), #]` -/
def P13174289711486750331.Spec : Prop :=
  ∀ n, (P13174289711486750331.a n : ℤ) = A290107 (n + 1)

end A290107

/-! ## A290107.P17101249344317675814

`A003963(A329601(1+n))`
-/

namespace A290107.P17101249344317675814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (A329601 (1 + n)).toNat

end

end A290107.P17101249344317675814

namespace A290107

/-- `A003963(A329601(1+n))` -/
def P17101249344317675814.Spec : Prop :=
  ∀ n, P17101249344317675814.a n = A290107 (n + 1)

end A290107

/-! ## A290107.P11586247435745121578

`A005361(A328400(1+n))`
-/

namespace A290107.P11586247435745121578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005361 (A328400 (1 + n)).toNat

end

end A290107.P11586247435745121578

namespace A290107

/-- `A005361(A328400(1+n))` -/
def P11586247435745121578.Spec : Prop :=
  ∀ n, P11586247435745121578.a n = A290107 (n + 1)

end A290107

/-! ## A290107.P2285745005481888248

`A329617(A238745(n+1))`
-/

namespace A290107.P2285745005481888248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329617 (A238745 (n + 1)).toNat

end

end A290107.P2285745005481888248

namespace A290107

/-- `A329617(A238745(n+1))` -/
def P2285745005481888248.Spec : Prop :=
  ∀ n, P2285745005481888248.a n = A290107 (n + 1)

end A290107

/-! ## A290107.P6143401027087329654

`∏{p}[A181819(n+1), A056239(#)]`
-/

namespace A290107.P6143401027087329654
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181819 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A056239 p

end

end A290107.P6143401027087329654

namespace A290107

/-- `∏{p}[A181819(n+1), A056239(#)]` -/
def P6143401027087329654.Spec : Prop :=
  ∀ n, P6143401027087329654.a n = A290107 (n + 1)

end A290107

/-! ## A290107.P15905209625790969042

`∏{p}[A181819(n+1), A066328(#)]`
-/

namespace A290107.P15905209625790969042
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181819 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A066328 p

end

end A290107.P15905209625790969042

namespace A290107

/-- `∏{p}[A181819(n+1), A066328(#)]` -/
def P15905209625790969042.Spec : Prop :=
  ∀ n, P15905209625790969042.a n = A290107 (n + 1)

end A290107

/-! ## A290107.P15148020343512283106

`∏{p}[∏{e}[n+1, A000040(#)], A000720(#)]`
-/

namespace A290107.P15148020343512283106
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), A000040 (Nat.factorization (f2 n) p)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A000720 p

end

end A290107.P15148020343512283106

namespace A290107

/-- `∏{p}[∏{e}[n+1, A000040(#)], A000720(#)]` -/
def P15148020343512283106.Spec : Prop :=
  ∀ n, P15148020343512283106.a n = A290107 (n + 1)

end A290107

/-! ## A290107.P5149107534505985114

`∏{p}[∏{e}[n+1, A219697(#)], A049084(#)]`
-/

namespace A290107.P5149107534505985114
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), A219697 (Nat.factorization (f2 n) p)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A049084 p

end

end A290107.P5149107534505985114

namespace A290107

/-- `∏{p}[∏{e}[n+1, A219697(#)], A049084(#)]` -/
def P5149107534505985114.Spec : Prop :=
  ∀ n, P5149107534505985114.a n = A290107 (n + 1)

end A290107

/-! ## A290107.P18005678061857103144

`∏{p}[∏{e}[n+1, A219697(#)], A061395(#)]`
-/

namespace A290107.P18005678061857103144
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), A219697 (Nat.factorization (f2 n) p)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A061395 p

end

end A290107.P18005678061857103144

namespace A290107

/-- `∏{p}[∏{e}[n+1, A219697(#)], A061395(#)]` -/
def P18005678061857103144.Spec : Prop :=
  ∀ n, P18005678061857103144.a n = A290107 (n + 1)

end A290107

/-! ## A290107.P8775005544303518483

`∏{p}[∏{e}[n+1, A219697(#)], A302039(#)]`
-/

namespace A290107.P8775005544303518483
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), A219697 (Nat.factorization (f2 n) p)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A302039 p

end

end A290107.P8775005544303518483

namespace A290107

/-- `∏{p}[∏{e}[n+1, A219697(#)], A302039(#)]` -/
def P8775005544303518483.Spec : Prop :=
  ∀ n, P8775005544303518483.a n = A290107 (n + 1)

end A290107

/-!
# A290108: a(n) = A268819(n) mod 8.

The programs for A290108, there is no canonical definition to state claims against.
-/

/-! ## A290108.P6025596517632140766

`A268819(n+1)%8`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A290108.P6025596517632140766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A268819 (n + 1)) 8

end

end A290108.P6025596517632140766

/-! ## A290108.P424247338690930629

`and(7, A268819(A000027(n+1)))`
-/

namespace A290108.P424247338690930629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 7 (A268819 (A000027 (n + 1)).toNat)

end

end A290108.P424247338690930629

/-! ## A290108.P11201479140962827965

`and(7, A268819(A065883(n+1)))`
-/

namespace A290108.P11201479140962827965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 7 (A268819 (A065883 (n + 1)).toNat)

end

end A290108.P11201479140962827965

/-! ## A290108.P5351594373611355539

`and(A186684(n+1), A268819(n+1))`
-/

namespace A290108.P5351594373611355539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A186684 (n + 1)) (A268819 (n + 1))

end

end A290108.P5351594373611355539

/-! ## A290108.P6526163997964893856

`and(A168415(n), A268819(n+1))`
-/

namespace A290108.P6526163997964893856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A168415 n) (A268819 (n + 1))

end

end A290108.P6526163997964893856

/-!
# A290109: a(1) = 1; for n > 1, a(n) = x1^(x2^(x3^(x4^...))) where x1, x2, ... are the exponents of the primes present (listed from the smallest prime to the largest) in the prime factorization of n.

The programs for A290109, the canonical program `A290109.P12815653144851863488` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290109 has offset 1).

The definition of A290109 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A067029, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A290109.P12815653144851863488

`A067029(n+1)^a(A028234(n+1)-1)` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A290109

/-- `A067029(n+1)^a(A028234(n+1)-1)` -/
def P12815653144851863488.Spec : Prop :=
  ∀ n, P12815653144851863488.a n = (A290109 (n + 1) : ℝ)

end A290109

/-! ## A290109.P4176433413485313435

`A002260(A087179(1+n)+A008795(n))`
-/

namespace A290109.P4176433413485313435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (A087179 (1 + n) + A008795 n).toNat

end

end A290109.P4176433413485313435

namespace A290109

/-- `A002260(A087179(1+n)+A008795(n))` -/
def P4176433413485313435.Spec : Prop :=
  ∀ n, P4176433413485313435.a n = A290109 (n + 1)

end A290109

/-! ## A290109.P17627629516902884447

`or(A019590(A182039(n+1)), A087179(n+1))`
-/

namespace A290109.P17627629516902884447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A019590 (A182039 (n + 1)).toNat) (A087179 (n + 1))

end

end A290109.P17627629516902884447

namespace A290109

/-- `or(A019590(A182039(n+1)), A087179(n+1))` -/
def P17627629516902884447.Spec : Prop :=
  ∀ n, P17627629516902884447.a n = A290109 (n + 1)

end A290109

/-! ## A290109.P8441412815855920604

`A087179(n+1)^A165471(n²)`
-/

namespace A290109.P8441412815855920604
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A087179 (n + 1) : ℚ) ^ (A165471 (n ^ 2) : ℤ)

end

end A290109.P8441412815855920604

namespace A290109

/-- `A087179(n+1)^A165471(n²)` -/
def P8441412815855920604.Spec : Prop :=
  ∀ n, P8441412815855920604.a n = (A290109 (n + 1) : ℚ)

end A290109

/-! ## A290109.P8378571818929212785

`A269175(A000982(n))+A087179(n+1)`
-/

namespace A290109.P8378571818929212785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269175 (A000982 n).toNat + A087179 (n + 1)

end

end A290109.P8378571818929212785

namespace A290109

/-- `A269175(A000982(n))+A087179(n+1)` -/
def P8378571818929212785.Spec : Prop :=
  ∀ n, P8378571818929212785.a n = A290109 (n + 1)

end A290109

/-! ## A290109.P18380296851363377232

`A209229(n²+2)+A087179(n+1)`
-/

namespace A290109.P18380296851363377232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209229 (n ^ 2 + 2) + A087179 (n + 1)

end

end A290109.P18380296851363377232

namespace A290109

/-- `A209229(n²+2)+A087179(n+1)` -/
def P18380296851363377232.Spec : Prop :=
  ∀ n, P18380296851363377232.a n = A290109 (n + 1)

end A290109

/-! ## A290109.P13945025659093158349

`A087179(n+1)+A033684(A087475(n))`
-/

namespace A290109.P13945025659093158349
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087179 (n + 1) + A033684 (A087475 n).toNat

end

end A290109.P13945025659093158349

namespace A290109

/-- `A087179(n+1)+A033684(A087475(n))` -/
def P13945025659093158349.Spec : Prop :=
  ∀ n, P13945025659093158349.a n = A290109 (n + 1)

end A290109

/-! ## A290109.P13327817789859829948

`gcd(∏[A332842(n)], A087179(n+1))`
-/

namespace A290109.P13327817789859829948
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332842 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (∏ j ∈ Finset.range (n + 1), f1 j) (A087179 (n + 1))

end

end A290109.P13327817789859829948

namespace A290109

/-- `gcd(∏[A332842(n)], A087179(n+1))` -/
def P13327817789859829948.Spec : Prop :=
  ∀ n, (P13327817789859829948.a n : ℤ) = A290109 (n + 1)

end A290109

/-! ## A290109.P11668436440424216481

`A087179(gcd(n, A003418(n))+1)`
-/

namespace A290109.P11668436440424216481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087179 (Int.gcd (n : ℤ) (A003418 n) + 1)

end

end A290109.P11668436440424216481

namespace A290109

/-- `A087179(gcd(n, A003418(n))+1)` -/
def P11668436440424216481.Spec : Prop :=
  ∀ n, P11668436440424216481.a n = A290109 (n + 1)

end A290109

/-! ## A290109.P12872981047121522981

`A137278(A087179(n+1)²+1)`
-/

namespace A290109.P12872981047121522981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137278 (A087179 (n + 1) ^ 2 + 1).toNat

end

end A290109.P12872981047121522981

namespace A290109

/-- `A137278(A087179(n+1)²+1)` -/
def P12872981047121522981.Spec : Prop :=
  ∀ n, P12872981047121522981.a n = A290109 (n + 1)

end A290109

/-! ## A290109.P14400214727975769567

`A001222(A042950(A087179(n+1)))`
-/

namespace A290109.P14400214727975769567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A042950 (A087179 (n + 1)).toNat).toNat

end

end A290109.P14400214727975769567

namespace A290109

/-- `A001222(A042950(A087179(n+1)))` -/
def P14400214727975769567.Spec : Prop :=
  ∀ n, P14400214727975769567.a n = A290109 (n + 1)

end A290109

/-! ## A290109.P3592540982959360810

`gcd(A087179(n+1), A102456(n))`
-/

namespace A290109.P3592540982959360810
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A087179 (n + 1)) (A102456 n)

end

end A290109.P3592540982959360810

namespace A290109

/-- `gcd(A087179(n+1), A102456(n))` -/
def P3592540982959360810.Spec : Prop :=
  ∀ n, (P3592540982959360810.a n : ℤ) = A290109 (n + 1)

end A290109

/-! ## A290109.P751350002725817386

`A087179(A055456(n+2))`
-/

namespace A290109.P751350002725817386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087179 (A055456 (n + 2)).toNat

end

end A290109.P751350002725817386

namespace A290109

/-- `A087179(A055456(n+2))` -/
def P751350002725817386.Spec : Prop :=
  ∀ n, P751350002725817386.a n = A290109 (n + 1)

end A290109

/-! ## A290109.P800089865269993475

`A269175(n²)+A087179(n+1)`
-/

namespace A290109.P800089865269993475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269175 (n ^ 2) + A087179 (n + 1)

end

end A290109.P800089865269993475

namespace A290109

/-- `A269175(n²)+A087179(n+1)` -/
def P800089865269993475.Spec : Prop :=
  ∀ n, P800089865269993475.a n = A290109 (n + 1)

end A290109

/-! ## A290109.P9899411217049270254

`A007306(round(2^(A087179(n+1)-1)))`
-/

namespace A290109.P9899411217049270254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007306 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A087179 (n + 1) - 1 : ℤ))).toNat

end

end A290109.P9899411217049270254

namespace A290109

/-- `A007306(round(2^(A087179(n+1)-1)))` -/
def P9899411217049270254.Spec : Prop :=
  ∀ n, P9899411217049270254.a n = A290109 (n + 1)

end A290109

/-! ## A290109.P14765740637413477742

`A087179(n+1)-A008683(2*A064987(n+1))`
-/

namespace A290109.P14765740637413477742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087179 (n + 1) - A008683 (2 * A064987 (n + 1)).toNat

end

end A290109.P14765740637413477742

namespace A290109

/-- `A087179(n+1)-A008683(2*A064987(n+1))` -/
def P14765740637413477742.Spec : Prop :=
  ∀ n, P14765740637413477742.a n = A290109 (n + 1)

end A290109

/-! ## A290109.P5994499820491540075

`or(A087179(n+1), A103451(A000124(n)))`
-/

namespace A290109.P5994499820491540075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A087179 (n + 1)) (A103451 (A000124 n).toNat)

end

end A290109.P5994499820491540075

namespace A290109

/-- `or(A087179(n+1), A103451(A000124(n)))` -/
def P5994499820491540075.Spec : Prop :=
  ∀ n, P5994499820491540075.a n = A290109 (n + 1)

end A290109

/-!
# A290110: a(n) = the discovery rank of the factorization pattern of the sequence of divisors of n.

The programs for A290110, there is no canonical definition to state claims against.
-/

/-! ## A290110.P15085157033962322405

`A077462(A325709(n+1))`
-/

namespace A290110.P15085157033962322405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077462 (A325709 (n + 1)).toNat

end

end A290110.P15085157033962322405

/-!
# A290111: Binary representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 643", based on the 5-celled von Neumann neighborhood.

The programs for A290111, the canonical program `A290111.P6308211452929282687` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290111 has offset 0).

The definition of A290111 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A290111.P6308211452929282687

`ogf((1-10x^2+100x^3)/(1-11x+10x^2))`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A290111

/-- `ogf((1-10x^2+100x^3)/(1-11x+10x^2))` -/
def P6308211452929282687.Spec : Prop :=
  ∀ n, P6308211452929282687.a n = A290111 n

theorem P6308211452929282687.correct : P6308211452929282687.Spec := by
  intro n
  simp only [A290111]

end A290111

/-! ## A290111.P2110808048869985043

`∑[10^n]-10%(10^n)`
-/

namespace A290111.P2110808048869985043
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - ((10 % 10 ^ n : ℕ) : ℤ)

end

end A290111.P2110808048869985043

namespace A290111

/-- `∑[10^n]-10%(10^n)` -/
def P2110808048869985043.Spec : Prop :=
  ∀ n, P2110808048869985043.a n = A290111 n

end A290111

/-! ## A290111.P7872925552026163964

`or(1, A290070(n))`
-/

namespace A290111.P7872925552026163964
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A290070 n)

end

end A290111.P7872925552026163964

namespace A290111

/-- `or(1, A290070(n))` -/
def P7872925552026163964.Spec : Prop :=
  ∀ n, P7872925552026163964.a n = A290111 n

end A290111

/-! ## A290111.P15692342552659227291

`or(1, A290192(n))`
-/

namespace A290111.P15692342552659227291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A290192 n)

end

end A290111.P15692342552659227291

namespace A290111

/-- `or(1, A290192(n))` -/
def P15692342552659227291.Spec : Prop :=
  ∀ n, P15692342552659227291.a n = A290111 n

end A290111

/-! ## A290111.P3541658330544205481

`A290070(n)+A000035(n)`
-/

namespace A290111.P3541658330544205481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290070 n + A000035 n

end

end A290111.P3541658330544205481

namespace A290111

/-- `A290070(n)+A000035(n)` -/
def P3541658330544205481.Spec : Prop :=
  ∀ n, P3541658330544205481.a n = A290111 n

/-- Found by the tactic `unfold_references`. -/
theorem P3541658330544205481.correct : P3541658330544205481.Spec := by
  intro n
  simp only [A290111, Nat.add_sub_cancel, A290111.P3541658330544205481.a, A290111.P6308211452929282687.a, A000035, A000035.P2023072528413494694.a, A290070, A290070.P6745444455141305829.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A290111

/-! ## A290111.P3894772234153494287

`∑[A286519(n)-A002275(n)]`
-/

namespace A290111.P3894772234153494287
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286519 n - A002275 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A290111.P3894772234153494287

namespace A290111

/-- `∑[A286519(n)-A002275(n)]` -/
def P3894772234153494287.Spec : Prop :=
  ∀ n, P3894772234153494287.a n = A290111 n

end A290111

/-! ## A290111.P8896199594245271221

`A290070(n)+Δ[A004526(n)]`
-/

namespace A290111.P8896199594245271221
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290070 n + (f1 (n + 1) - f1 n)

end

end A290111.P8896199594245271221

namespace A290111

/-- `A290070(n)+Δ[A004526(n)]` -/
def P8896199594245271221.Spec : Prop :=
  ∀ n, P8896199594245271221.a n = A290111 n

end A290111

/-! ## A290111.P11675373738656371445

`A290070(n)+and(1, A088698(n))`
-/

namespace A290111.P11675373738656371445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290070 n + Int.land 1 (A088698 n)

end

end A290111.P11675373738656371445

namespace A290111

/-- `A290070(n)+and(1, A088698(n))` -/
def P11675373738656371445.Spec : Prop :=
  ∀ n, P11675373738656371445.a n = A290111 n

end A290111

/-! ## A290111.P5844893898980090942

`A290192(n)+A000035(A007918(n)+n)`
-/

namespace A290111.P5844893898980090942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290192 n + A000035 (A007918 n + (n : ℤ)).toNat

end

end A290111.P5844893898980090942

namespace A290111

/-- `A290192(n)+A000035(A007918(n)+n)` -/
def P5844893898980090942.Spec : Prop :=
  ∀ n, P5844893898980090942.a n = A290111 n

end A290111

/-! ## A290111.P15079621920007088305

`A147757(n+2)+A000533(n)-A000533(n+1)`
-/

namespace A290111.P15079621920007088305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147757 (n + 2) + (A000533 n - A000533 (n + 1))

end

end A290111.P15079621920007088305

namespace A290111

/-- `A147757(n+2)+A000533(n)-A000533(n+1)` -/
def P15079621920007088305.Spec : Prop :=
  ∀ n, P15079621920007088305.a n = A290111 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15079621920007088305.correct : P15079621920007088305.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290111] [A290111.P15079621920007088305.a, A290111.P6308211452929282687.a] [A000533, A000533.P11203370058495839217.a, A147757, A147757.P10641945558001776568.a, A178500, A178500.P10883386734819459730.a]

end A290111

/-!
# A290112: Binary representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 643", based on the 5-celled von Neumann neighborhood.

The programs for A290112, the canonical program `A290112.P2119104842207020937` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290112 has offset 0).

The definition of A290112 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A290112.P2119104842207020937

`ogf((1-10x^2+10x^3)/(1-11x+10x^2))`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A290112

/-- `ogf((1-10x^2+10x^3)/(1-11x+10x^2))` -/
def P2119104842207020937.Spec : Prop :=
  ∀ n, P2119104842207020937.a n = A290112 n

theorem P2119104842207020937.correct : P2119104842207020937.Spec := by
  intro n
  simp only [A290112]

end A290112

/-! ## A290112.P14487495785314098462

`record[1+10*T(n-1,k)]` with `a(0)=1, a(1)=11, a(2)=10, a(3)=0`
-/

namespace A290112.P14487495785314098462
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 11, 10, 0] fun n f1 =>
  1 + 10 * SequenceMachineLib.triUp f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A290112.P14487495785314098462

namespace A290112

/-- `record[1+10*T(n-1,k)]` -/
def P14487495785314098462.Spec : Prop :=
  ∀ n, (P14487495785314098462.a n : ℤ) = A290112 n

end A290112

/-! ## A290112.P3154023151923104452

`10*a(n-1)+1` with `a(0)=1, a(1)=11, a(2)=101`
-/

namespace A290112.P3154023151923104452
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 11, 101] fun n a =>
  10 * a (n - 1) + 1

end

end A290112.P3154023151923104452

namespace A290112

/-- `10*a(n-1)+1` -/
def P3154023151923104452.Spec : Prop :=
  ∀ n, (P3154023151923104452.a n : ℤ) = A290112 n

/-- Found by the tactic `generating_function`. -/
theorem P3154023151923104452.correct : P3154023151923104452.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A290112, Nat.add_sub_cancel, A290112.P3154023151923104452.a, A290112.P2119104842207020937.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A290112

/-! ## A290112.P7332499460374383390

`or(1, A267623(n))`
-/

namespace A290112.P7332499460374383390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A267623 n)

end

end A290112.P7332499460374383390

namespace A290112

/-- `or(1, A267623(n))` -/
def P7332499460374383390.Spec : Prop :=
  ∀ n, P7332499460374383390.a n = A290112 n

end A290112

/-! ## A290112.P14718368412876597296

`or(1, ∑[10^n]-A178501(n))`
-/

namespace A290112.P14718368412876597296
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A178501 n)

end

end A290112.P14718368412876597296

namespace A290112

/-- `or(1, ∑[10^n]-A178501(n))` -/
def P14718368412876597296.Spec : Prop :=
  ∀ n, P14718368412876597296.a n = A290112 n

end A290112

/-! ## A290112.P2391642819955401682

`A267623(n)+A063524(n)`
-/

namespace A290112.P2391642819955401682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267623 n + A063524 n

end

end A290112.P2391642819955401682

namespace A290112

/-- `A267623(n)+A063524(n)` -/
def P2391642819955401682.Spec : Prop :=
  ∀ n, P2391642819955401682.a n = A290112 n

end A290112

/-! ## A290112.P78068052903229972

`A267623(n)-A159075(n)`
-/

namespace A290112.P78068052903229972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267623 n - A159075 n

end

end A290112.P78068052903229972

namespace A290112

/-- `A267623(n)-A159075(n)` -/
def P78068052903229972.Spec : Prop :=
  ∀ n, P78068052903229972.a n = A290112 n

end A290112

/-! ## A290112.P1842226525674630977

`A267623(n)+char[A221154(n)]`
-/

namespace A290112.P1842226525674630977
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221154 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267623 n + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A290112.P1842226525674630977

namespace A290112

/-- `A267623(n)+char[A221154(n)]` -/
def P1842226525674630977.Spec : Prop :=
  ∀ n, P1842226525674630977.a n = A290112 n

end A290112

/-! ## A290112.P1989001029205784968

`A267623(n)+char[A221155(n)]`
-/

namespace A290112.P1989001029205784968
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221155 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267623 n + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A290112.P1989001029205784968

namespace A290112

/-- `A267623(n)+char[A221155(n)]` -/
def P1989001029205784968.Spec : Prop :=
  ∀ n, P1989001029205784968.a n = A290112 n

end A290112

/-! ## A290112.P6661539751355292653

`A267623(n)+char[A221156(n)]`
-/

namespace A290112.P6661539751355292653
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221156 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267623 n + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A290112.P6661539751355292653

namespace A290112

/-- `A267623(n)+char[A221156(n)]` -/
def P6661539751355292653.Spec : Prop :=
  ∀ n, P6661539751355292653.a n = A290112 n

end A290112

/-! ## A290112.P441466142208563283

`A267623(n)+char[A267608(n)]`
-/

namespace A290112.P441466142208563283
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267608 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267623 n + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A290112.P441466142208563283

namespace A290112

/-- `A267623(n)+char[A267608(n)]` -/
def P441466142208563283.Spec : Prop :=
  ∀ n, P441466142208563283.a n = A290112 n

end A290112

/-! ## A290112.P11063093362319578048

`A267623(n)+char[A267613(n)]`
-/

namespace A290112.P11063093362319578048
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267613 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267623 n + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A290112.P11063093362319578048

namespace A290112

/-- `A267623(n)+char[A267613(n)]` -/
def P11063093362319578048.Spec : Prop :=
  ∀ n, P11063093362319578048.a n = A290112 n

end A290112

/-! ## A290112.P16427778410378986328

`A267623(n)+char[A267622(n)]`
-/

namespace A290112.P16427778410378986328
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267622 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267623 n + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A290112.P16427778410378986328

namespace A290112

/-- `A267623(n)+char[A267622(n)]` -/
def P16427778410378986328.Spec : Prop :=
  ∀ n, P16427778410378986328.a n = A290112 n

end A290112

/-! ## A290112.P107745957551188821

`A267623(n)+char[A267674(n)]`
-/

namespace A290112.P107745957551188821
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267674 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267623 n + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A290112.P107745957551188821

namespace A290112

/-- `A267623(n)+char[A267674(n)]` -/
def P107745957551188821.Spec : Prop :=
  ∀ n, P107745957551188821.a n = A290112 n

end A290112

/-! ## A290112.P1869979191283068192

`A267623(n)+char[A267775(n)]`
-/

namespace A290112.P1869979191283068192
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267775 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267623 n + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A290112.P1869979191283068192

namespace A290112

/-- `A267623(n)+char[A267775(n)]` -/
def P1869979191283068192.Spec : Prop :=
  ∀ n, P1869979191283068192.a n = A290112 n

end A290112

/-! ## A290112.P8202166672374029305

`A267623(n)+char[A287384(n)]`
-/

namespace A290112.P8202166672374029305
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287384 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267623 n + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A290112.P8202166672374029305

namespace A290112

/-- `A267623(n)+char[A287384(n)]` -/
def P8202166672374029305.Spec : Prop :=
  ∀ n, P8202166672374029305.a n = A290112 n

end A290112

/-! ## A290112.P8542740497862702366

`A267623(n)+A000007(A008611(n))`
-/

namespace A290112.P8542740497862702366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267623 n + A000007 (A008611 n).toNat

end

end A290112.P8542740497862702366

namespace A290112

/-- `A267623(n)+A000007(A008611(n))` -/
def P8542740497862702366.Spec : Prop :=
  ∀ n, P8542740497862702366.a n = A290112 n

end A290112

/-! ## A290112.P14378575237975490097

`A267623(n)+A007814(A008578(n+1))`
-/

namespace A290112.P14378575237975490097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267623 n + A007814 (A008578 (n + 1)).toNat

end

end A290112.P14378575237975490097

namespace A290112

/-- `A267623(n)+A007814(A008578(n+1))` -/
def P14378575237975490097.Spec : Prop :=
  ∀ n, P14378575237975490097.a n = A290112 n

end A290112

/-! ## A290112.P1505148422901249731

`A267623(n)+A290114(n)-A083329(n)`
-/

namespace A290112.P1505148422901249731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267623 n + (A290114 n - A083329 n)

end

end A290112.P1505148422901249731

namespace A290112

/-- `A267623(n)+A290114(n)-A083329(n)` -/
def P1505148422901249731.Spec : Prop :=
  ∀ n, P1505148422901249731.a n = A290112 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1505148422901249731.correct : P1505148422901249731.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290112] [A290112.P1505148422901249731.a, A290112.P2119104842207020937.a] [A083329, A083329.P4694049377414067129.a, A267623, A267623.P14376251249606670418.a, A290114, A290114.P18261043994628863072.a]

end A290112

/-! ## A290112.P11579834608659280880

`A267623(n)+A290114(n)-A266550(n+2)`
-/

namespace A290112.P11579834608659280880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267623 n + (A290114 n - A266550 (n + 2))

end

end A290112.P11579834608659280880

namespace A290112

/-- `A267623(n)+A290114(n)-A266550(n+2)` -/
def P11579834608659280880.Spec : Prop :=
  ∀ n, P11579834608659280880.a n = A290112 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11579834608659280880.correct : P11579834608659280880.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290112] [A290112.P11579834608659280880.a, A290112.P2119104842207020937.a] [A266550, A266550.P14581450661997540046.a, A267623, A267623.P14376251249606670418.a, A290114, A290114.P18261043994628863072.a]

end A290112

/-!
# A290113: Decimal representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 643", based on the 5-celled von Neumann neighborhood.

The programs for A290113, the canonical program `A290113.P12940986176026262881` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290113 has offset 0).

The definition of A290113 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A290113.P1059838531056977271

`ogf((1-2x^2+4x^3)/(1-3x+2x^2))`
-/

namespace A290113.P1059838531056977271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -2, 4] [1, -3, 2] n

end

end A290113.P1059838531056977271

namespace A290113

/-- `ogf((1-2x^2+4x^3)/(1-3x+2x^2))` -/
def P1059838531056977271.Spec : Prop :=
  ∀ n, P1059838531056977271.a n = A290113 n

/-- Found by the tactic `generating_function`. -/
theorem P1059838531056977271.correct : P1059838531056977271.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A290113, Nat.add_sub_cancel, A290113.P1059838531056977271.a, A290113.P12940986176026262881.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A290113

/-! ## A290113.P12940986176026262881

`3*a(n-1)-2*a(n-2)` with `a(0)=1, a(1)=3, a(2)=5, a(3)=13`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A290113

/-- `3*a(n-1)-2*a(n-2)` -/
def P12940986176026262881.Spec : Prop :=
  ∀ n, P12940986176026262881.a n = A290113 n

theorem P12940986176026262881.correct : P12940986176026262881.Spec := by
  intro n
  simp only [A290113]

end A290113

/-! ## A290113.P15253700070543244411

`∑[2^(n-char[2])]`
-/

namespace A290113.P15253700070543244411
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

open Classical in
def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ) : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A290113.P15253700070543244411

namespace A290113

/-- `∑[2^(n-char[2])]` -/
def P15253700070543244411.Spec : Prop :=
  ∀ n, P15253700070543244411.a n = (A290113 n : ℚ)

end A290113

/-! ## A290113.P2240116063093391494

`abs(xor(2^n-3, 2^n))`
-/

namespace A290113.P2240116063093391494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.xor ((2 ^ n : ℤ) - 3) (2 ^ n : ℤ)|

end

end A290113.P2240116063093391494

namespace A290113

/-- `abs(xor(2^n-3, 2^n))` -/
def P2240116063093391494.Spec : Prop :=
  ∀ n, P2240116063093391494.a n = A290113 n

end A290113

/-! ## A290113.P13571596297903207733

`∑[2^n]-2%(1+n)`
-/

namespace A290113.P13571596297903207733
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - ((2 % (1 + n) : ℕ) : ℤ)

end

end A290113.P13571596297903207733

namespace A290113

/-- `∑[2^n]-2%(1+n)` -/
def P13571596297903207733.Spec : Prop :=
  ∀ n, P13571596297903207733.a n = A290113 n

end A290113

/-! ## A290113.P1573609644604054439

`2*a(n-1)+3` with `a(0)=1, a(1)=3, a(2)=5`
-/

namespace A290113.P1573609644604054439
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3, 5] fun n a =>
  2 * a (n - 1) + 3

end

end A290113.P1573609644604054439

namespace A290113

/-- `2*a(n-1)+3` -/
def P1573609644604054439.Spec : Prop :=
  ∀ n, (P1573609644604054439.a n : ℤ) = A290113 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1573609644604054439.correct : P1573609644604054439.Spec := by
  sequence_tactic Tactics.keepers_merged [A290113] [A290113.P1573609644604054439.a, A290113.P12940986176026262881.a] []

end A290113

/-! ## A290113.P16086193161323383785

`lcm(2, a(n-1))+3` with `a(0)=1, a(1)=3, a(2)=5`
-/

namespace A290113.P16086193161323383785
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3, 5] fun n a =>
  Nat.lcm 2 (a (n - 1)) + 3

end

end A290113.P16086193161323383785

namespace A290113

/-- `lcm(2, a(n-1))+3` -/
def P16086193161323383785.Spec : Prop :=
  ∀ n, (P16086193161323383785.a n : ℤ) = A290113 n

end A290113

/-! ## A290113.P17059722561619468547

`∑[2*a(n-1)]` with `a(0)=1, a(1)=2, a(2)=2, a(3)=8`
-/

namespace A290113.P17059722561619468547
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 2, 8] fun n f1 =>
  2 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A290113.P17059722561619468547

namespace A290113

/-- `∑[2*a(n-1)]` -/
def P17059722561619468547.Spec : Prop :=
  ∀ n, (P17059722561619468547.a n : ℤ) = A290113 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17059722561619468547.correct : P17059722561619468547.Spec := by
  sequence_tactic Tactics.keepers_merged [A290113] [A290113.P17059722561619468547.f1, A290113.P17059722561619468547.a, A290113.P12940986176026262881.a] []

end A290113

/-! ## A290113.P15383530085355283007

`a(n-1)+2^n` with `a(0)=1, a(1)=3, a(2)=5`
-/

namespace A290113.P15383530085355283007
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3, 5] fun n a =>
  a (n - 1) + 2 ^ n

end

end A290113.P15383530085355283007

namespace A290113

/-- `a(n-1)+2^n` -/
def P15383530085355283007.Spec : Prop :=
  ∀ n, (P15383530085355283007.a n : ℤ) = A290113 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15383530085355283007.correct : P15383530085355283007.Spec := by
  sequence_tactic Tactics.keepers_merged [A290113] [A290113.P15383530085355283007.a, A290113.P12940986176026262881.a] []

end A290113

/-! ## A290113.P16072927935451644524

`or(2^n, a(n-1))` with `a(0)=1, a(1)=3, a(2)=5`
-/

namespace A290113.P16072927935451644524
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3, 5] fun n a =>
  Nat.lor (2 ^ n) (a (n - 1))

end

end A290113.P16072927935451644524

namespace A290113

/-- `or(2^n, a(n-1))` -/
def P16072927935451644524.Spec : Prop :=
  ∀ n, (P16072927935451644524.a n : ℤ) = A290113 n

end A290113

/-! ## A290113.P18274701690071565095

`xor(2^n, a(n-1))` with `a(0)=1, a(1)=3, a(2)=5`
-/

namespace A290113.P18274701690071565095
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3, 5] fun n a =>
  Nat.xor (2 ^ n) (a (n - 1))

end

end A290113.P18274701690071565095

namespace A290113

/-- `xor(2^n, a(n-1))` -/
def P18274701690071565095.Spec : Prop :=
  ∀ n, (P18274701690071565095.a n : ℤ) = A290113 n

end A290113

/-! ## A290113.P5526494158826402554

`5-2*(1-a(n-1))` with `a(0)=1, a(1)=3, a(2)=5`
-/

namespace A290113.P5526494158826402554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 5] fun n a =>
  5 - 2 * (1 - a (n - 1))

end

end A290113.P5526494158826402554

namespace A290113

/-- `5-2*(1-a(n-1))` -/
def P5526494158826402554.Spec : Prop :=
  ∀ n, P5526494158826402554.a n = A290113 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5526494158826402554.correct : P5526494158826402554.Spec := by
  sequence_tactic Tactics.keepers_merged [A290113] [A290113.P5526494158826402554.a, A290113.P12940986176026262881.a] []

end A290113

/-! ## A290113.P4341635670185306534

`or(abs(2-n), 2^(n+1))-(n+1)`
-/

namespace A290113.P4341635670185306534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor |2 - (n : ℤ)| (2 ^ (n + 1) : ℤ) - (n + 1 : ℤ)

end

end A290113.P4341635670185306534

namespace A290113

/-- `or(abs(2-n), 2^(n+1))-(n+1)` -/
def P4341635670185306534.Spec : Prop :=
  ∀ n, P4341635670185306534.a n = A290113 n

end A290113

/-! ## A290113.P10272124444192932319

`floor(a(n-1)+a(n-1)+3)` with `a(0)=1, a(1)=3, a(2)=5`

`floor` is left out, it is the identity on integers.
-/

namespace A290113.P10272124444192932319
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3, 5] fun n a =>
  a (n - 1) + (a (n - 1) + 3)

end

end A290113.P10272124444192932319

namespace A290113

/-- `floor(a(n-1)+a(n-1)+3)` -/
def P10272124444192932319.Spec : Prop :=
  ∀ n, (P10272124444192932319.a n : ℤ) = A290113 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10272124444192932319.correct : P10272124444192932319.Spec := by
  sequence_tactic Tactics.keepers_merged [A290113] [A290113.P10272124444192932319.a, A290113.P12940986176026262881.a] []

end A290113

/-! ## A290113.P12466444028416416137

`or(1, A091270(n))`
-/

namespace A290113.P12466444028416416137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A091270 n)

end

end A290113.P12466444028416416137

namespace A290113

/-- `or(1, A091270(n))` -/
def P12466444028416416137.Spec : Prop :=
  ∀ n, P12466444028416416137.a n = A290113 n

end A290113

/-! ## A290113.P3392491923708575148

`or(1, A290073(n))`
-/

namespace A290113.P3392491923708575148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A290073 n)

end

end A290113.P3392491923708575148

namespace A290113

/-- `or(1, A290073(n))` -/
def P3392491923708575148.Spec : Prop :=
  ∀ n, P3392491923708575148.a n = A290113 n

end A290113

/-! ## A290113.P15306100104642281980

`or(1, A290194(n))`
-/

namespace A290113.P15306100104642281980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A290194 n)

end

end A290113.P15306100104642281980

namespace A290113

/-- `or(1, A290194(n))` -/
def P15306100104642281980.Spec : Prop :=
  ∀ n, P15306100104642281980.a n = A290113 n

end A290113

/-! ## A290113.P13813331979638552850

`2*A296965(n)+1`
-/

namespace A290113.P13813331979638552850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A296965 n + 1

end

end A290113.P13813331979638552850

namespace A290113

/-- `2*A296965(n)+1` -/
def P13813331979638552850.Spec : Prop :=
  ∀ n, P13813331979638552850.a n = A290113 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13813331979638552850.correct : P13813331979638552850.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290113] [A290113.P13813331979638552850.a, A290113.P12940986176026262881.a] [A296965, A296965.P14080696877631728677.a]

end A290113

/-! ## A290113.P5250414535015110100

`A401544(n+2)-3`
-/

namespace A290113.P5250414535015110100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401544 (n + 2) - 3

end

end A290113.P5250414535015110100

namespace A290113

/-- `A401544(n+2)-3` -/
def P5250414535015110100.Spec : Prop :=
  ∀ n, P5250414535015110100.a n = A290113 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5250414535015110100.correct : P5250414535015110100.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290113] [A290113.P5250414535015110100.a, A290113.P12940986176026262881.a] [A401544, A401544.P3111510912022119941.a]

end A290113

/-! ## A290113.P10793362644506371976

`∑[A078485(n+1)]+n`
-/

namespace A290113.P10793362644506371976
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078485 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A290113.P10793362644506371976

namespace A290113

/-- `∑[A078485(n+1)]+n` -/
def P10793362644506371976.Spec : Prop :=
  ∀ n, P10793362644506371976.a n = A290113 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10793362644506371976.correct : P10793362644506371976.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290113] [A290113.P10793362644506371976.f1, A290113.P10793362644506371976.a, A290113.P12940986176026262881.a] [A078485, A078485.P15658383341369921247.a]

end A290113

/-!
# A290114: Decimal representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 643", based on the 5-celled von Neumann neighborhood.

The programs for A290114, the canonical program `A290114.P18261043994628863072` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290114 has offset 0).

The definition of A290114 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A290114.P17716741224984202364

`ogf((1-2x^2+2x^3)/(1-3x+2x^2))`
-/

namespace A290114.P17716741224984202364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -2, 2] [1, -3, 2] n

end

end A290114.P17716741224984202364

namespace A290114

/-- `ogf((1-2x^2+2x^3)/(1-3x+2x^2))` -/
def P17716741224984202364.Spec : Prop :=
  ∀ n, P17716741224984202364.a n = A290114 n

/-- Found by the tactic `generating_function`. -/
theorem P17716741224984202364.correct : P17716741224984202364.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A290114, Nat.add_sub_cancel, A290114.P17716741224984202364.a, A290114.P18261043994628863072.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A290114

/-! ## A290114.P18261043994628863072

`2*a(n-1)+1` with `a(0)=1, a(1)=3, a(2)=5`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A290114

/-- `2*a(n-1)+1` -/
def P18261043994628863072.Spec : Prop :=
  ∀ n, (P18261043994628863072.a n : ℤ) = A290114 n

theorem P18261043994628863072.correct : P18261043994628863072.Spec := by
  intro n
  simp only [A290114]

end A290114

/-! ## A290114.P3565025908449888580

`lcm(2, a(n-1))+1` with `a(0)=1, a(1)=3, a(2)=5`
-/

namespace A290114.P3565025908449888580
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3, 5] fun n a =>
  Nat.lcm 2 (a (n - 1)) + 1

end

end A290114.P3565025908449888580

namespace A290114

/-- `lcm(2, a(n-1))+1` -/
def P3565025908449888580.Spec : Prop :=
  ∀ n, (P3565025908449888580.a n : ℤ) = A290114 n

end A290114

/-! ## A290114.P6670112824408957660

`or(1, 2*a(n-1))` with `a(0)=1, a(1)=3, a(2)=5`
-/

namespace A290114.P6670112824408957660
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3, 5] fun n a =>
  Nat.lor 1 (2 * a (n - 1))

end

end A290114.P6670112824408957660

namespace A290114

/-- `or(1, 2*a(n-1))` -/
def P6670112824408957660.Spec : Prop :=
  ∀ n, (P6670112824408957660.a n : ℤ) = A290114 n

end A290114

/-! ## A290114.P17037991958422496825

`xor(1, 2*a(n-1))` with `a(0)=1, a(1)=3, a(2)=5`
-/

namespace A290114.P17037991958422496825
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3, 5] fun n a =>
  Nat.xor 1 (2 * a (n - 1))

end

end A290114.P17037991958422496825

namespace A290114

/-- `xor(1, 2*a(n-1))` -/
def P17037991958422496825.Spec : Prop :=
  ∀ n, (P17037991958422496825.a n : ℤ) = A290114 n

end A290114

/-! ## A290114.P7564958713929617066

`∑[2*a(n-1)]` with `a(0)=1, a(1)=2, a(2)=2, a(3)=6`
-/

namespace A290114.P7564958713929617066
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 2, 6] fun n f1 =>
  2 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A290114.P7564958713929617066

namespace A290114

/-- `∑[2*a(n-1)]` -/
def P7564958713929617066.Spec : Prop :=
  ∀ n, (P7564958713929617066.a n : ℤ) = A290114 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7564958713929617066.correct : P7564958713929617066.Spec := by
  sequence_tactic Tactics.keepers_merged [A290114] [A290114.P7564958713929617066.f1, A290114.P7564958713929617066.a, A290114.P18261043994628863072.a] []

end A290114

/-! ## A290114.P5610503467330422980

`2*ceil(3*2^(n-2))-1`
-/

namespace A290114.P5610503467330422980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ⌈3 * (2 : ℚ) ^ ((n : ℤ) - 2 : ℤ)⌉ - 1

end

end A290114.P5610503467330422980

namespace A290114

/-- `2*ceil(3*2^(n-2))-1` -/
def P5610503467330422980.Spec : Prop :=
  ∀ n, P5610503467330422980.a n = A290114 n

end A290114

/-! ## A290114.P4054353791577905145

`3-2*(1-a(n-1))` with `a(0)=1, a(1)=3, a(2)=5`
-/

namespace A290114.P4054353791577905145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 5] fun n a =>
  3 - 2 * (1 - a (n - 1))

end

end A290114.P4054353791577905145

namespace A290114

/-- `3-2*(1-a(n-1))` -/
def P4054353791577905145.Spec : Prop :=
  ∀ n, P4054353791577905145.a n = A290114 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4054353791577905145.correct : P4054353791577905145.Spec := by
  sequence_tactic Tactics.keepers_merged [A290114] [A290114.P4054353791577905145.a, A290114.P18261043994628863072.a] []

end A290114

/-! ## A290114.P11297525325125321670

`a(n-1)+a(n-1)+1` with `a(0)=1, a(1)=3, a(2)=5`
-/

namespace A290114.P11297525325125321670
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3, 5] fun n a =>
  a (n - 1) + a (n - 1) + 1

end

end A290114.P11297525325125321670

namespace A290114

/-- `a(n-1)+a(n-1)+1` -/
def P11297525325125321670.Spec : Prop :=
  ∀ n, (P11297525325125321670.a n : ℤ) = A290114 n

/-- Found by the tactic `unfold_ring`. -/
theorem P11297525325125321670.correct : P11297525325125321670.Spec := by
  intro n
  simp only [A290114, Nat.add_sub_cancel, A290114.P11297525325125321670.a, A290114.P18261043994628863072.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A290114

/-! ## A290114.P3685571736576000923

`or(1, A055010(n))`
-/

namespace A290114.P3685571736576000923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A055010 n)

end

end A290114.P3685571736576000923

namespace A290114

/-- `or(1, A055010(n))` -/
def P3685571736576000923.Spec : Prop :=
  ∀ n, P3685571736576000923.a n = A290114 n

end A290114

/-! ## A290114.P4393334346867835912

`or(1, A083329(n))`
-/

namespace A290114.P4393334346867835912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A083329 n)

end

end A290114.P4393334346867835912

namespace A290114

/-- `or(1, A083329(n))` -/
def P4393334346867835912.Spec : Prop :=
  ∀ n, P4393334346867835912.a n = A290114 n

end A290114

/-! ## A290114.P3397959114085789062

`or(1, A369491(n))`
-/

namespace A290114.P3397959114085789062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A369491 n)

end

end A290114.P3397959114085789062

namespace A290114

/-- `or(1, A369491(n))` -/
def P3397959114085789062.Spec : Prop :=
  ∀ n, P3397959114085789062.a n = A290114 n

end A290114

/-! ## A290114.P17900588145694009507

`or(1, A296953(n)+1)`
-/

namespace A290114.P17900588145694009507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A296953 n + 1)

end

end A290114.P17900588145694009507

namespace A290114

/-- `or(1, A296953(n)+1)` -/
def P17900588145694009507.Spec : Prop :=
  ∀ n, P17900588145694009507.a n = A290114 n

end A290114

/-! ## A290114.P12766856645370840169

`or(1, A003945(n)-1)`
-/

namespace A290114.P12766856645370840169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A003945 n - 1)

end

end A290114.P12766856645370840169

namespace A290114

/-- `or(1, A003945(n)-1)` -/
def P12766856645370840169.Spec : Prop :=
  ∀ n, P12766856645370840169.a n = A290114 n

end A290114

/-! ## A290114.P4076323289545836565

`or(1, A042950(n)-1)`
-/

namespace A290114.P4076323289545836565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A042950 n - 1)

end

end A290114.P4076323289545836565

namespace A290114

/-- `or(1, A042950(n)-1)` -/
def P4076323289545836565.Spec : Prop :=
  ∀ n, P4076323289545836565.a n = A290114 n

end A290114

/-! ## A290114.P13137410849669037003

`or(1, A266550(n+2))`
-/

namespace A290114.P13137410849669037003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A266550 (n + 2))

end

end A290114.P13137410849669037003

namespace A290114

/-- `or(1, A266550(n+2))` -/
def P13137410849669037003.Spec : Prop :=
  ∀ n, P13137410849669037003.a n = A290114 n

end A290114

/-! ## A290114.P7237805276662789297

`xor(1, A058764(n)-2)`
-/

namespace A290114.P7237805276662789297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A058764 n - 2)

end

end A290114.P7237805276662789297

namespace A290114

/-- `xor(1, A058764(n)-2)` -/
def P7237805276662789297.Spec : Prop :=
  ∀ n, P7237805276662789297.a n = A290114 n

end A290114

/-! ## A290114.P13753545499376456516

`or(1, ∑[A122391(n+1)])`
-/

namespace A290114.P13753545499376456516
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122391 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A290114.P13753545499376456516

namespace A290114

/-- `or(1, ∑[A122391(n+1)])` -/
def P13753545499376456516.Spec : Prop :=
  ∀ n, P13753545499376456516.a n = A290114 n

end A290114

/-! ## A290114.P10333149049551477056

`or(1, A103204(n+1)-2)`
-/

namespace A290114.P10333149049551477056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A103204 (n + 1) - 2)

end

end A290114.P10333149049551477056

namespace A290114

/-- `or(1, A103204(n+1)-2)` -/
def P10333149049551477056.Spec : Prop :=
  ∀ n, P10333149049551477056.a n = A290114 n

end A290114

/-!
# A290116: Primes of the form k! / 2 - 1.

The programs for A290116, there is no canonical definition to state claims against.
-/

/-! ## A290116.P16025338453622369305

`(A082671(n+1)!-2)/2`
-/

namespace A290116.P16025338453622369305
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((Nat.factorial (A082671 (n + 1)).toNat : ℤ) - 2 : ℚ) / 2

end

end A290116.P16025338453622369305

/-! ## A290116.P13916769015601696822

`A139172(A082671(n+1))`
-/

namespace A290116.P13916769015601696822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139172 (A082671 (n + 1)).toNat

end

end A290116.P13916769015601696822

/-!
# A290117: Primes of the form k! / 4 - 1.

The programs for A290117, there is no canonical definition to state claims against.
-/

/-! ## A290117.P16221527579253744759

`(A139199(n+1)!-4)/4`
-/

namespace A290117.P16221527579253744759
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((Nat.factorial (A139199 (n + 1)).toNat : ℤ) - 4 : ℚ) / 4

end

end A290117.P16221527579253744759

/-! ## A290117.P13820810372040280430

`A139174(A139199(n+1))`
-/

namespace A290117.P13820810372040280430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139174 (A139199 (n + 1)).toNat

end

end A290117.P13820810372040280430

/-! ## A290117.P804945322813977486

`A139151(A139199(n+1))-A239374(n+2)`
-/

namespace A290117.P804945322813977486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139151 (A139199 (n + 1)).toNat - A239374 (n + 2)

end

end A290117.P804945322813977486

/-!
# A290119: Primes of the form k!/6 - 1.

The programs for A290119, there is no canonical definition to state claims against.
-/

/-! ## A290119.P985935303195455629

`A139176(A139201(n+1))`
-/

namespace A290119.P985935303195455629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139176 (A139201 (n + 1)).toNat

end

end A290119.P985935303195455629

/-!
# A290120: Primes of the form k!/7 - 1.

The programs for A290120, there is no canonical definition to state claims against.
-/

/-! ## A290120.P5713257246076491223

`A139177(∪[A139193(n+1), A139202(n+1)])`
-/

namespace A290120.P5713257246076491223
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139193 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139202 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139177 (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n)

end

end A290120.P5713257246076491223

/-!
# A290121: Primes of the form k!/8 - 1.

The programs for A290121, there is no canonical definition to state claims against.
-/

/-! ## A290121.P16891633290837875106

`A139183(A139203(n+1))`
-/

namespace A290121.P16891633290837875106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139183 (A139203 (n + 1)).toNat

end

end A290121.P16891633290837875106

/-!
# A290123: Primes of the form k!/10 - 1.

The programs for A290123, there is no canonical definition to state claims against.
-/

/-! ## A290123.P8913559071593598745

`A139185(A139205(n+1))`
-/

namespace A290123.P8913559071593598745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139185 (A139205 (n + 1)).toNat

end

end A290123.P8913559071593598745

/-!
# A290124: a(n) = a(n-1) + 12*a(n-2) with a(1) = 1 and a(2) = 2.

The programs for A290124, the canonical program `A290124.P7662643301865949452` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290124 has offset 1).

The definition of A290124 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+12*a(n-2)` (program `A290124.P7662643301865949452`, by `A290124.P7662643301865949452.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A290124.P885341105024087323

`ogf((1+x)/(1-x-12x^2))`
-/

namespace A290124.P885341105024087323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1] [1, -1, -12] n

end

end A290124.P885341105024087323

namespace A290124

/-- `ogf((1+x)/(1-x-12x^2))` -/
def P885341105024087323.Spec : Prop :=
  ∀ n, P885341105024087323.a n = A290124 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P885341105024087323.correct : P885341105024087323.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A290124, Nat.add_sub_cancel, A290124.P885341105024087323.a, A290124.P7662643301865949452.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A290124

/-! ## A290124.P7662643301865949452

`a(n-1)+12*a(n-2)` with `a(0)=1, a(1)=2`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A290124

/-- `a(n-1)+12*a(n-2)` -/
def P7662643301865949452.Spec : Prop :=
  ∀ n, (P7662643301865949452.a n : ℤ) = A290124 (n + 1)

theorem P7662643301865949452.correct : P7662643301865949452.Spec := by
  intro n
  simp only [A290124, Nat.add_sub_cancel]

end A290124

/-! ## A290124.P12682508765148219067

`5/28*4^(n+1)-2/21*(-3)^(n+1)`
-/

namespace A290124.P12682508765148219067
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (5 : ℚ) / 28 * (4 ^ (n + 1) : ℚ) - (2 : ℚ) / 21 * ((-3) ^ (n + 1) : ℚ)

end

end A290124.P12682508765148219067

namespace A290124

/-- `5/28*4^(n+1)-2/21*(-3)^(n+1)` -/
def P12682508765148219067.Spec : Prop :=
  ∀ n, P12682508765148219067.a n = (A290124 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P12682508765148219067.correct : P12682508765148219067.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A290124, Nat.add_sub_cancel, A290124.P12682508765148219067.a, A290124.P7662643301865949452.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A290124, Nat.add_sub_cancel, A290124.P12682508765148219067.a, A290124.P7662643301865949452.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A290124

/-! ## A290124.P14567272967744080294

`a(n-1)-4*(a(n-2)-4*a(n-2))` with `a(0)=1, a(1)=2`
-/

namespace A290124.P14567272967744080294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n - 1) - 4 * (a (n - 2) - 4 * a (n - 2))

end

end A290124.P14567272967744080294

namespace A290124

/-- `a(n-1)-4*(a(n-2)-4*a(n-2))` -/
def P14567272967744080294.Spec : Prop :=
  ∀ n, P14567272967744080294.a n = A290124 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P14567272967744080294.correct : P14567272967744080294.Spec := by
  sequence_tactic Tactics.keepers_merged [A290124] [A290124.P14567272967744080294.a, A290124.P7662643301865949452.a] []

end A290124

/-!
# A290125: Square array read by antidiagonals T(n,k) = sigma(k + n) - sigma(k) - n, with n>=0 and k>=1.

The programs for A290125, the canonical program `A290125.P11745824612414643476` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290125 has offset 0).

The definition of A290125 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000203(row(n)-col(n)+1+col(n))-A000203(row(n)-col(n)+1)-col(n)` (program `A290125.P11745824612414643476`, by `A290125.P11745824612414643476.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A290125.P11745824612414643476

`A000203(row(n)-col(n)+1+col(n))-A000203(row(n)-col(n)+1)-col(n)`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A290125

/-- `A000203(row(n)-col(n)+1+col(n))-A000203(row(n)-col(n)+1)-col(n)` -/
def P11745824612414643476.Spec : Prop :=
  ∀ n, P11745824612414643476.a n = A290125 n

theorem P11745824612414643476.correct : P11745824612414643476.Spec := by
  intro n
  simp only [A290125]

end A290125

/-! ## A290125.P16787224858347959595

`A001065(A002024(n+1))-A001065(A004736(n+1))`
-/

namespace A290125.P16787224858347959595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001065 (A002024 (n + 1)).toNat - A001065 (A004736 (n + 1)).toNat

end

end A290125.P16787224858347959595

namespace A290125

/-- `A001065(A002024(n+1))-A001065(A004736(n+1))` -/
def P16787224858347959595.Spec : Prop :=
  ∀ n, P16787224858347959595.a n = A290125 n

end A290125

/-! ## A290125.P7646538022955286908

`A341216(n+1)-A341219(A008290(n))`
-/

namespace A290125.P7646538022955286908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341216 (n + 1) - A341219 (A008290 n).toNat

end

end A290125.P7646538022955286908

namespace A290125

/-- `A341216(n+1)-A341219(A008290(n))` -/
def P7646538022955286908.Spec : Prop :=
  ∀ n, P7646538022955286908.a n = A290125 n

end A290125

/-! ## A290125.P10633387739057883512

`A350942(A101024(n)+A006927(n+1))`
-/

namespace A290125.P10633387739057883512
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350942 (A101024 n + A006927 (n + 1)).toNat

end

end A290125.P10633387739057883512

namespace A290125

/-- `A350942(A101024(n)+A006927(n+1))` -/
def P10633387739057883512.Spec : Prop :=
  ∀ n, P10633387739057883512.a n = A290125 n

end A290125

/-! ## A290125.P12135517074219854081

`A375107(xor(A022629(n), A185544(n)))`
-/

namespace A290125.P12135517074219854081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375107 (Int.xor (A022629 n) (A185544 n)).toNat

end

end A290125.P12135517074219854081

namespace A290125

/-- `A375107(xor(A022629(n), A185544(n)))` -/
def P12135517074219854081.Spec : Prop :=
  ∀ n, P12135517074219854081.a n = A290125 n

end A290125

/-!
# A290126: Least k such that the sum of the n greatest divisors of k is a prime number.

The programs for A290126, there is no canonical definition to state claims against.
-/

/-! ## A290126.P14887229845742298348

`2*A364832(A032255(n))`
-/

namespace A290126.P14887229845742298348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A364832 (A032255 n).toNat

end

end A290126.P14887229845742298348

/-! ## A290126.P14982424736033504799

`A346560(A296553(n+1)+2)`
-/

namespace A290126.P14982424736033504799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346560 (A296553 (n + 1) + 2).toNat

end

end A290126.P14982424736033504799

/-!
# A290127: a(n) = (1/5760)*(n + 5)*(15*n^7 + 225*n^6 + 1265*n^5 + 3707*n^4 + 7120*n^3 + 4900*n^2 - 6480*n + 27648).

The programs for A290127, there is no canonical definition to state claims against.
-/

/-! ## A290127.P125629605835640134

`A290053(A167499(n+3))`
-/

namespace A290127.P125629605835640134
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290053 (A167499 (n + 3)).toNat

end

end A290127.P125629605835640134

/-!
# A290130: Numbers k > 0 such that either 3*k+4, k-2, k+2, n+k or 3*k+5, k-1, k+1, k+5 are all primes.

The programs for A290130, there is no canonical definition to state claims against.
-/

/-! ## A290130.P8310480291217662974

`floor(A309354(n+1)/3)-1`
-/

namespace A290130.P8310480291217662974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A309354 (n + 1) : ℚ) / 3⌋ - 1

end

end A290130.P8310480291217662974

/-! ## A290130.P2825247625248121622

`A126760(A309354(n+1))-2`
-/

namespace A290130.P2825247625248121622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126760 (A309354 (n + 1)).toNat - 2

end

end A290130.P2825247625248121622

/-! ## A290130.P4403653375652787718

`A093390(A309354(n+1))`
-/

namespace A290130.P4403653375652787718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093390 (A309354 (n + 1)).toNat

end

end A290130.P4403653375652787718

/-! ## A290130.P1955309599178106952

`A002264(A309354(n+1)-3)`
-/

namespace A290130.P1955309599178106952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002264 (A309354 (n + 1) - 3).toNat

end

end A290130.P1955309599178106952

/-! ## A290130.P11771489496827854879

`A008620(A309354(n+1)-6)`
-/

namespace A290130.P11771489496827854879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008620 (A309354 (n + 1) - 6).toNat

end

end A290130.P11771489496827854879

/-!
# A290131: Number of regions in a regular drawing of the complete bipartite graph K_{n,n}.

The programs for A290131, there is no canonical definition to state claims against.
-/

/-! ## A290131.P11030342210615393506

`A141255(1+n)/2-n`
-/

namespace A290131.P11030342210615393506
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A141255 (1 + n) : ℚ) / 2 - (n : ℚ)

end

end A290131.P11030342210615393506

/-! ## A290131.P9870062393887654039

`2*(A332612(n+1)+n²)`
-/

namespace A290131.P9870062393887654039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A332612 (n + 1) + (n ^ 2 : ℤ))

end

end A290131.P9870062393887654039

/-! ## A290131.P14225293778277285764

`n²+A344993(n)/2-n`
-/

namespace A290131.P14225293778277285764
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℚ) + (A344993 n : ℚ) / 2 - (n : ℚ)

end

end A290131.P14225293778277285764

/-! ## A290131.P14848776642070938586

`(A114146(n+1)-2)/4-n`
-/

namespace A290131.P14848776642070938586
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A114146 (n + 1) - 2 : ℚ) / 4 - (n : ℚ)

end

end A290131.P14848776642070938586

/-! ## A290131.P14846766306187468134

`(A344993(n)+A001105(n))/2-n`
-/

namespace A290131.P14846766306187468134
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A344993 n + A001105 n : ℚ) / 2 - (n : ℚ)

end

end A290131.P14846766306187468134

/-! ## A290131.P1241895060685049366

`floor(A114043(n+1)/2-n)`
-/

namespace A290131.P1241895060685049366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A114043 (n + 1) : ℚ) / 2 - (n : ℚ)⌋

end

end A290131.P1241895060685049366

/-! ## A290131.P8102210680898006099

`(A114043(n+1)-A005408(n))/2`
-/

namespace A290131.P8102210680898006099
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A114043 (n + 1) - A005408 n : ℚ) / 2

end

end A290131.P8102210680898006099

/-! ## A290131.P14211428744698647269

`A115005(n+1)-n`
-/

namespace A290131.P14211428744698647269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115005 (n + 1) - (n : ℤ)

end

end A290131.P14211428744698647269

/-! ## A290131.P12048131651641846225

`A306302(n)-2*n`
-/

namespace A290131.P12048131651641846225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306302 n - (2 * n : ℤ)

end

end A290131.P12048131651641846225

/-! ## A290131.P17062376416982168947

`A141255(n+1)-A306302(n)`
-/

namespace A290131.P17062376416982168947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141255 (n + 1) - A306302 n

end

end A290131.P17062376416982168947

/-! ## A290131.P16129777996386921152

`A001489(n)+A306302(n)-n`
-/

namespace A290131.P16129777996386921152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001489 n + (A306302 n - (n : ℤ))

end

end A290131.P16129777996386921152

/-! ## A290131.P6270785395104771039

`A331771(n+1)/4-n`
-/

namespace A290131.P6270785395104771039
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A331771 (n + 1) : ℚ) / 4 - (n : ℚ)

end

end A290131.P6270785395104771039

/-! ## A290131.P2149773539733465542

`2*A331754(n+1)`
-/

namespace A290131.P2149773539733465542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A331754 (n + 1)

end

end A290131.P2149773539733465542

/-! ## A290131.P4165359784998247165

`A290132(n+1)+1-A331755(n+1)`
-/

namespace A290131.P4165359784998247165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290132 (n + 1) + (1 - A331755 (n + 1))

end

end A290131.P4165359784998247165

/-! ## A290131.P8605244697993257856

`2*(A331756(n)-n)`
-/

namespace A290131.P8605244697993257856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A331756 n - (n : ℤ))

end

end A290131.P8605244697993257856

/-! ## A290131.P2877416246307135785

`A331754(n+1)+A331756(n)-n`
-/

namespace A290131.P2877416246307135785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331754 (n + 1) + (A331756 n - (n : ℤ))

end

end A290131.P2877416246307135785

/-! ## A290131.P13891479575380452817

`A114043(n+1)+A159065(n+1)-A290132(n+1)`
-/

namespace A290131.P13891479575380452817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114043 (n + 1) + (A159065 (n + 1) - A290132 (n + 1))

end

end A290131.P13891479575380452817

/-!
# A290132: The number of edges in a graph induced by a regular drawing of K_{n,n}.

The programs for A290132, there is no canonical definition to state claims against.
-/

/-! ## A290132.P13299652097548554954

`2*(n+1)+A290131(n+1)+A159065(n+1)-1`
-/

namespace A290132.P13299652097548554954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * (n + 1) : ℤ) + A290131 (n + 1) + A159065 (n + 1) - 1

end

end A290132.P13299652097548554954

/-! ## A290132.P8825794431197646820

`A290131(n+1)+A331755(n+1)-1`
-/

namespace A290132.P8825794431197646820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290131 (n + 1) + (A331755 (n + 1) - 1)

end

end A290132.P8825794431197646820

/-! ## A290132.P7365880930297377202

`A115005(n+1)+A331755(n+1)-(n+1)`
-/

namespace A290132.P7365880930297377202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115005 (n + 1) + (A331755 (n + 1) - (n + 1 : ℤ))

end

end A290132.P7365880930297377202

/-! ## A290132.P4912783113208831931

`A159065(n+1)+A306302(n)+1`
-/

namespace A290132.P4912783113208831931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159065 (n + 1) + (A306302 n + 1)

end

end A290132.P4912783113208831931

/-! ## A290132.P4384265385298773483

`n+1+A159065(n+1)+A115005(n+1)`
-/

namespace A290132.P4384265385298773483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) + (A159065 (n + 1) + A115005 (n + 1))

end

end A290132.P4384265385298773483

/-! ## A290132.P3603718530517221746

`A114043(n+1)+A159065(n+1)-A290131(n+1)`
-/

namespace A290132.P3603718530517221746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114043 (n + 1) + (A159065 (n + 1) - A290131 (n + 1))

end

end A290132.P3603718530517221746

/-!
# A290133: Number of unique X-rays of n X n binary matrices with exactly n ones.

The programs for A290133, there is no canonical definition to state claims against.
-/

/-! ## A290133.P4317592613256209113

`A022567(round(sqrt(n²+1)))-1`
-/

namespace A290133.P4317592613256209113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022567 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat - 1

end

end A290133.P4317592613256209113

/-! ## A290133.P11528899814723387345

`A057428(n)+A022567(n)`
-/

namespace A290133.P11528899814723387345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057428 n + A022567 n

end

end A290133.P11528899814723387345

/-! ## A290133.P2555955393825931609

`abs(A057427(n)-A022567(n))`
-/

namespace A290133.P2555955393825931609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A057427 n - A022567 n|

end

end A290133.P2555955393825931609

/-! ## A290133.P9117552360112882415

`A028310(n)+A022567(n)-(n+1)`
-/

namespace A290133.P9117552360112882415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 n + A022567 n - (n + 1 : ℤ)

end

end A290133.P9117552360112882415

/-! ## A290133.P12995464447081979564

`A192096(n)/2-A057427(n)`
-/

namespace A290133.P12995464447081979564
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A192096 n : ℚ) / 2 - (A057427 n : ℚ)

end

end A290133.P12995464447081979564

/-! ## A290133.P6129971518914520488

`A192096(n)/2-A060576(n+1)`
-/

namespace A290133.P6129971518914520488
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A192096 n : ℚ) / 2 - (A060576 (n + 1) : ℚ)

end

end A290133.P6129971518914520488

/-! ## A290133.P11326774862853642624

`A192096(n)/2-A001221(A008578(n+1))`
-/

namespace A290133.P11326774862853642624
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A192096 n : ℚ) / 2 - (A001221 (A008578 (n + 1)).toNat : ℚ)

end

end A290133.P11326774862853642624

/-! ## A290133.P8706261010562733366

`A293377(∑[n+2]-1)-A057427(n)`
-/

namespace A290133.P8706261010562733366
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293377 (∑ j ∈ Finset.range (n + 1), f1 j - 1) - A057427 n

end

end A290133.P8706261010562733366

/-! ## A290133.P13454545836749765148

`A286335(∑[n+3])-A057427(n)`
-/

namespace A290133.P13454545836749765148
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286335 (∑ j ∈ Finset.range (n + 1), f1 j) - A057427 n

end

end A290133.P13454545836749765148

/-! ## A290133.P1614605872572499129

`A286335(∑[n+3])-char[A007318(n)]`
-/

namespace A290133.P1614605872572499129
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286335 (∑ j ∈ Finset.range (n + 1), f1 j) - ((if ∃ j, f2 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A290133.P1614605872572499129

/-! ## A290133.P3121846867345954636

`A286335(∑[n+3])-char[A004070(n)]`
-/

namespace A290133.P3121846867345954636
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004070 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286335 (∑ j ∈ Finset.range (n + 1), f1 j) - ((if ∃ j, f2 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A290133.P3121846867345954636

/-!
# A290134: Number of unique X-rays of n X n binary matrices with exactly floor(n^2/2) ones.

The programs for A290134, there is no canonical definition to state claims against.
-/

/-! ## A290134.P16028323944844248459

`A008620(∑[A131428(n)])`
-/

namespace A290134.P16028323944844248459
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131428 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008620 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A290134.P16028323944844248459

/-! ## A290134.P14181126840602797996

`A248231(A398110(n+1))`
-/

namespace A290134.P14181126840602797996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248231 (A398110 (n + 1)).toNat

end

end A290134.P14181126840602797996

/-! ## A290134.P14408049358910570680

`A002264(∑[A131428(n)])+1`
-/

namespace A290134.P14408049358910570680
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131428 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002264 (∑ j ∈ Finset.range (n + 1), f1 j).toNat + 1

end

end A290134.P14408049358910570680

/-! ## A290134.P3623519969637025017

`A175070(A309861(n))+A148328(n)`
-/

namespace A290134.P3623519969637025017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175070 (A309861 n).toNat + A148328 n

end

end A290134.P3623519969637025017

/-!
# A290135: Numbers that are the sum of two proper prime powers (A246547).

The programs for A290135, there is no canonical definition to state claims against.
-/

/-! ## A290135.P7824268529446666970

`∪[2*A246547(n+1), A225102(n+1)]`
-/

namespace A290135.P7824268529446666970
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A246547 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225102 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A290135.P7824268529446666970

/-!
# A290136: Positive numbers that are not the sum of two nonprime squarefree numbers (A000469).

The programs for A290136, there is no canonical definition to state claims against.
-/

/-! ## A290136.P129417280921934796

`eq[0, A100699(n+1)]+1`
-/

namespace A290136.P129417280921934796
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100699 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A290136.P129417280921934796

/-! ## A290136.P16744998607579464511

`eq[A023923(n), A285796(n)]`
-/

namespace A290136.P16744998607579464511
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023923 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285796 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A290136.P16744998607579464511

/-! ## A290136.P2628500993725226968

`eq[A285796(n), A340998(n)]`
-/

namespace A290136.P2628500993725226968
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285796 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340998 (n + 140)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A290136.P2628500993725226968

/-! ## A290136.P12916998570211468165

`record[gcd(A000027(n+1), A100699(n+1))]`
-/

namespace A290136.P12916998570211468165
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000027 (n + 1)) (A100699 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A290136.P12916998570211468165

/-! ## A290136.P12906217829137909843

`lt[A002283(A100699(n+1)), A000005(n+1)]+1`
-/

namespace A290136.P12906217829137909843
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002283 (A100699 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A290136.P12906217829137909843

/-!
# A290137: Number of compositions (ordered partitions) of n into nonprime squarefree parts (A000469).

The programs for A290137, there is no canonical definition to state claims against.
-/

/-! ## A290137.P1312743735008282284

`A336351(n+2)-A185284(2*n+1)`
-/

namespace A290137.P1312743735008282284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336351 (n + 2) - A185284 (2 * n + 1)

end

end A290137.P1312743735008282284

/-! ## A290137.P9973214448858429376

`A336351(n+2)-A212619(A122762(n))`
-/

namespace A290137.P9973214448858429376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336351 (n + 2) - A212619 (A122762 n).toNat

end

end A290137.P9973214448858429376

/-! ## A290137.P8615538543226913614

`A336351(A151764(n+1)+1)`
-/

namespace A290137.P8615538543226913614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336351 (A151764 (n + 1) + 1).toNat

end

end A290137.P8615538543226913614

/-!
# A290138: Number of maximal subgroups of the symmetric group S_n.

The programs for A290138, there is no canonical definition to state claims against.
-/

/-! ## A290138.P7958241342906827549

`A367115(n)+A280827(A367062(n))`
-/

namespace A290138.P7958241342906827549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367115 n + A280827 (A367062 n).toNat

end

end A290138.P7958241342906827549

/-! ## A290138.P6744186156927590331

`A317078(A270890(n+1))+A143419(2*n+1)`
-/

namespace A290138.P6744186156927590331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317078 (A270890 (n + 1)).toNat + A143419 (2 * n + 1)

end

end A290138.P6744186156927590331

/-!
# A290140: The number of maximal subsemigroups of the Jones monoid on the set [1..n].

The programs for A290140, the canonical program `A290140.P17750765533903182694` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290140 has offset 1).

The definition of A290140 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A290140.P123329563317778186

`ogf((1-x+x^2-x^3-3x^4+x^5)/(1-3x+2x^2+x^3-x^4))`
-/

namespace A290140.P123329563317778186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, 1, -1, -3, 1] [1, -3, 2, 1, -1] n

end

end A290140.P123329563317778186

namespace A290140

/-- `ogf((1-x+x^2-x^3-3x^4+x^5)/(1-3x+2x^2+x^3-x^4))` -/
def P123329563317778186.Spec : Prop :=
  ∀ n, P123329563317778186.a n = A290140 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P123329563317778186.correct : P123329563317778186.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A290140, Nat.add_sub_cancel, A290140.P123329563317778186.a, A290140.P17750765533903182694.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A290140

/-! ## A290140.P17750765533903182694

`3*a(n-1)-2*a(n-2)-a(n-3)+a(n-4)` with `a(0)=1, a(1)=2, a(2)=5, a(3)=9, a(4)=13, a(5)=19`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A290140

/-- `3*a(n-1)-2*a(n-2)-a(n-3)+a(n-4)` -/
def P17750765533903182694.Spec : Prop :=
  ∀ n, P17750765533903182694.a n = A290140 (n + 1)

theorem P17750765533903182694.correct : P17750765533903182694.Spec := by
  intro n
  simp only [A290140, Nat.add_sub_cancel]

end A290140

/-! ## A290140.P10017966245753508026

`a(n-1)+A198834(n)+2` with `a(0)=1, a(1)=2, a(2)=5`
-/

namespace A290140.P10017966245753508026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 5] fun n a =>
  a (n - 1) + (A198834 n + 2)

end

end A290140.P10017966245753508026

namespace A290140

/-- `a(n-1)+A198834(n)+2` -/
def P10017966245753508026.Spec : Prop :=
  ∀ n, P10017966245753508026.a n = A290140 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10017966245753508026.correct : P10017966245753508026.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290140] [A290140.P10017966245753508026.a, A290140.P17750765533903182694.a] [A198834, A198834.P293684814417992349.a]

end A290140

/-! ## A290140.P5495366239501810427

`A284122(1+n)+A060576(n)`
-/

namespace A290140.P5495366239501810427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284122 (1 + n) + A060576 n

end

end A290140.P5495366239501810427

namespace A290140

/-- `A284122(1+n)+A060576(n)` -/
def P5495366239501810427.Spec : Prop :=
  ∀ n, P5495366239501810427.a n = A290140 (n + 1)

end A290140

/-! ## A290140.P5360244128996666891

`A284122(n+1)+A000035(A008578(n+1))`
-/

namespace A290140.P5360244128996666891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284122 (n + 1) + A000035 (A008578 (n + 1)).toNat

end

end A290140.P5360244128996666891

namespace A290140

/-- `A284122(n+1)+A000035(A008578(n+1))` -/
def P5360244128996666891.Spec : Prop :=
  ∀ n, P5360244128996666891.a n = A290140 (n + 1)

end A290140

/-! ## A290140.P13241032189537260279

`∑[A000045(n+1)]%A000032(n)+2*n`
-/

namespace A290140.P13241032189537260279
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ j ∈ Finset.range (n + 1), f1 j) (A000032 n) + (2 * n : ℤ)

end

end A290140.P13241032189537260279

namespace A290140

/-- `∑[A000045(n+1)]%A000032(n)+2*n` -/
def P13241032189537260279.Spec : Prop :=
  ∀ n, P13241032189537260279.a n = A290140 (n + 1)

end A290140

/-! ## A290140.P9172748554151990631

`A004442(A004275(n))+Δ[A001595(n)]`
-/

namespace A290140.P9172748554151990631
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001595 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004442 (A004275 n).toNat + (f1 (n + 1) - f1 n)

end

end A290140.P9172748554151990631

namespace A290140

/-- `A004442(A004275(n))+Δ[A001595(n)]` -/
def P9172748554151990631.Spec : Prop :=
  ∀ n, P9172748554151990631.a n = A290140 (n + 1)

end A290140

/-! ## A290140.P640000390511401561

`A055389(n)+A004273(n)%A192979(n)`
-/

namespace A290140.P640000390511401561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055389 n + Int.tmod (A004273 n) (A192979 n)

end

end A290140.P640000390511401561

namespace A290140

/-- `A055389(n)+A004273(n)%A192979(n)` -/
def P640000390511401561.Spec : Prop :=
  ∀ n, P640000390511401561.a n = A290140 (n + 1)

end A290140

/-! ## A290140.P9137633486168167658

`A284122(n+1)+A014963(∑[n+1])%3`
-/

namespace A290140.P9137633486168167658
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284122 (n + 1) + Int.tmod (A014963 (∑ j ∈ Finset.range (n + 1), f1 j)) 3

end

end A290140.P9137633486168167658

namespace A290140

/-- `A284122(n+1)+A014963(∑[n+1])%3` -/
def P9137633486168167658.Spec : Prop :=
  ∀ n, P9137633486168167658.a n = A290140 (n + 1)

end A290140

/-! ## A290140.P16933030005762436748

`A303696(A004273(n²))+A004273(n)`
-/

namespace A290140.P16933030005762436748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303696 (A004273 (n ^ 2)).toNat + A004273 n

end

end A290140.P16933030005762436748

namespace A290140

/-- `A303696(A004273(n²))+A004273(n)` -/
def P16933030005762436748.Spec : Prop :=
  ∀ n, P16933030005762436748.a n = A290140 (n + 1)

end A290140

/-!
# A290141: Numbers n that have a record maximum (> n) in their aliquot sequence.

The programs for A290141, there is no canonical definition to state claims against.
-/

/-! ## A290141.P6074088124893343281

`lcm(A005101(A248713(n+1)), A199333(n+2))`
-/

namespace A290141.P6074088124893343281
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A005101 (A248713 (n + 1)).toNat) (A199333 (n + 2))

end

end A290141.P6074088124893343281

/-! ## A290141.P9940990397547607213

`lcm(A173490(A248713(n+1)), A318882(4*n+11))`
-/

namespace A290141.P9940990397547607213
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A173490 (A248713 (n + 1)).toNat) (A318882 (4 * n + 11))

end

end A290141.P9940990397547607213

/-!
# A290142: Records of the maxima of the aliquot sequences of the numbers in A290141.

The programs for A290142, there is no canonical definition to state claims against.
-/

/-! ## A290142.P18422727713123515150

`A115060(A290141(n+1))`
-/

namespace A290142.P18422727713123515150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115060 (A290141 (n + 1)).toNat

end

end A290142.P18422727713123515150

/-! ## A290142.P14131437789336601564

`record[A115060(A005101(n+1))]`
-/

namespace A290142.P14131437789336601564
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115060 (A005101 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A290142.P14131437789336601564

/-! ## A290142.P5267990114390904005

`record[A115060(A173490(n+1))]`
-/

namespace A290142.P5267990114390904005
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115060 (A173490 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A290142.P5267990114390904005

/-! ## A290142.P7912560964556860750

`record[A115060(A205098(n+1))]`
-/

namespace A290142.P7912560964556860750
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115060 (A205098 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A290142.P7912560964556860750

/-!
# A290143: Numbers n such that transient part of the unitary aliquot sequence for n sets a new record.

The programs for A290143, there is no canonical definition to state claims against.
-/

/-! ## A290143.P16376856132763489141

`∏{p}[A288102(2^n), #]`
-/

namespace A290143.P16376856132763489141
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288102 (2 ^ n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A290143.P16376856132763489141

/-! ## A290143.P11709401085025593487

`∏{p}[A288104(2^n), #]`
-/

namespace A290143.P11709401085025593487
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288104 (2 ^ n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A290143.P11709401085025593487

/-! ## A290143.P12880125347131946195

`∏{p}[A249122(A188129(n)), #]`
-/

namespace A290143.P12880125347131946195
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249122 (A188129 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A290143.P12880125347131946195

/-! ## A290143.P3842110476626072907

`(2^n+6)%A000040(A014322(n))`
-/

namespace A290143.P3842110476626072907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (2 ^ n + 6 : ℤ) (A000040 (A014322 n).toNat)

end

end A290143.P3842110476626072907

/-!
# A290144: Record lengths of transient part of the unitary aliquot sequences of the numbers in A290143.

The programs for A290144, there is no canonical definition to state claims against.
-/

/-! ## A290144.P12129863061195771541

`record[A318883(n+1)+1]`
-/

namespace A290144.P12129863061195771541
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318883 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A290144.P12129863061195771541

/-! ## A290144.P13820362732181641623

`A318883(A290143(n+1))+1`
-/

namespace A290144.P13820362732181641623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318883 (A290143 (n + 1)).toNat + 1

end

end A290144.P13820362732181641623

/-! ## A290144.P10814425560015955523

`record[A097032(n+1)-1]`
-/

namespace A290144.P10814425560015955523
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097032 (n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A290144.P10814425560015955523

/-! ## A290144.P17250504884693833776

`A023443(record[A097032(n+1)])`
-/

namespace A290144.P17250504884693833776
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097032 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A290144.P17250504884693833776

/-! ## A290144.P8446685273362175529

`A000196(A132916(A132916(n+1)))+n`
-/

namespace A290144.P8446685273362175529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (A132916 (A132916 (n + 1)).toNat).toNat + (n : ℤ)

end

end A290144.P8446685273362175529

/-!
# A290145: Numbers n that have a record maximum in their unitary aliquot sequence.

The programs for A290145, there is no canonical definition to state claims against.
-/

/-! ## A290145.P12211865344913098818

`record[A017593(3*n+2)/A007318(A001405(n+2))]`
-/

namespace A290145.P12211865344913098818
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A017593 (3 * n + 2) : ℚ) / (A007318 (A001405 (n + 2)).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A290145.P12211865344913098818

/-!
# A290146: Records of the maxima of the unitary aliquot sequences of the numbers in A290145.

The programs for A290146, there is no canonical definition to state claims against.
-/

/-! ## A290146.P5720097534708185734

`18*A201647(A005520(n+1))`
-/

namespace A290146.P5720097534708185734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  18 * A201647 (A005520 (n + 1)).toNat

end

end A290146.P5720097534708185734

/-! ## A290146.P3100368969709338147

`18*A346604(A282505(n+1))`
-/

namespace A290146.P3100368969709338147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  18 * A346604 (A282505 (n + 1)).toNat

end

end A290146.P3100368969709338147

/-!
# A290147: Expansion of (1-sqrt(1-8*x-8*x^2))/(4*x).

The programs for A290147, there is no canonical definition to state claims against.
-/

/-! ## A290147.P17621693838905348014

`A004525(3*A379328(n))`
-/

namespace A290147.P17621693838905348014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (3 * A379328 n).toNat

end

end A290147.P17621693838905348014

/-! ## A290147.P17652707930262113478

`A004526(3*A379328(n))`
-/

namespace A290147.P17652707930262113478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (3 * A379328 n).toNat

end

end A290147.P17652707930262113478

/-!
# A290148: a(n) is the integer resulting from the concatenation of the unit digit of n-1 to the digits of n without its own unit digit.

The programs for A290148, there is no canonical definition to state claims against.
-/

/-! ## A290148.P3874507649858614813

`A004086(A103205(n)%A029494(n+1))`
-/

namespace A290148.P3874507649858614813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004086 (Int.tmod (A103205 n) (A029494 (n + 1))).toNat

end

end A290148.P3874507649858614813

/-! ## A290148.P11158210933433408778

`fo[A381225(n)-1]`
-/

namespace A290148.P11158210933433408778
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381225 n - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A290148.P11158210933433408778

/-! ## A290148.P5076277765185385930

`or(n, A205295(lt[∏{p}[n, -#], 0]))`
-/

namespace A290148.P5076277765185385930
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), (-(p : ℤ))

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (n : ℤ) (A205295 (SequenceMachineLib.nth (fun j => f1 j < (f3 j : ℤ)) n))

end

end A290148.P5076277765185385930

/-! ## A290148.P11631228356792765893

`or(n, n*A185255(3*(n+1)))`
-/

namespace A290148.P11631228356792765893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (n : ℤ) ((n : ℤ) * A185255 (3 * (n + 1)))

end

end A290148.P11631228356792765893

/-!
# A290150: Numbers k such that (316*10^k - 1)/9 is prime.

The programs for A290150, there is no canonical definition to state claims against.
-/

/-! ## A290150.P6841603077564103893

`eq[A036853(A222043(n+1)), A307757(n)]`
-/

namespace A290150.P6841603077564103893
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036853 (A222043 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307757 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A290150.P6841603077564103893

/-!
# A290154: Smallest number k such that exactly half the numbers in [1..k] are prime(n)-smooth.

The programs for A290154, there is no canonical definition to state claims against.
-/

/-! ## A290154.P13410432477182816391

`A233583(A126283(n+1)+3)`
-/

namespace A290154.P13410432477182816391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233583 (A126283 (n + 1) + 3).toNat

end

end A290154.P13410432477182816391

/-! ## A290154.P12493345827205662377

`A126283(n+1)+A078311(A097074(n))`
-/

namespace A290154.P12493345827205662377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126283 (n + 1) + A078311 (A097074 n).toNat

end

end A290154.P12493345827205662377

/-! ## A290154.P8526083590216877347

`A126283(n+1)+A040000(A136108(n))`
-/

namespace A290154.P8526083590216877347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126283 (n + 1) + A040000 (A136108 n).toNat

end

end A290154.P8526083590216877347

/-! ## A290154.P5597827037766123345

`A126283(n+1)+A010696(A000623(n+1))`
-/

namespace A290154.P5597827037766123345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126283 (n + 1) + A010696 (A000623 (n + 1)).toNat

end

end A290154.P5597827037766123345

/-! ## A290154.P22775799254280768

`A126283(n+1)+A034444(A014234(n+1))`
-/

namespace A290154.P22775799254280768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126283 (n + 1) + A034444 (A014234 (n + 1)).toNat

end

end A290154.P22775799254280768

/-!
# A290155: Let a(n) be the sequence of 0's and 1's that represents n. Then a(0) = 0; and a((1b)_2) = 1a(|b|)b where |b| denotes the length of b.

The programs for A290155, there is no canonical definition to state claims against.
-/

/-! ## A290155.P16651398365310512998

`A007088(A010097(n))`
-/

namespace A290155.P16651398365310512998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A010097 n).toNat

end

end A290155.P16651398365310512998

/-! ## A290155.P15154003010469460505

`A185544(2*A010097(n))`
-/

namespace A290155.P15154003010469460505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185544 (2 * A010097 n).toNat

end

end A290155.P15154003010469460505

/-! ## A290155.P16636067669402264062

`A127906(A010097(n))/A010097(A028310(n))`
-/

namespace A290155.P16636067669402264062
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A127906 (A010097 n).toNat : ℚ) / (A010097 (A028310 n).toNat : ℚ)

end

end A290155.P16636067669402264062

/-!
# A290158: a(n) = n! * [x^n] exp(-n*x)/(1 + LambertW(-x)).

The programs for A290158, the canonical program `A290158.P368856206487503733` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290158 has offset 0).

The definition of A290158 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A290158.P368856206487503733

`∑{#}[n, (-n)^(n-#)*#^#*C(n, #)]`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A290158

/-- `∑{#}[n, (-n)^(n-#)*#^#*C(n, #)]` -/
def P368856206487503733.Spec : Prop :=
  ∀ n, P368856206487503733.a n = (A290158 n : ℚ)

end A290158

/-! ## A290158.P16709416642792480077

`A362856(∑[4*n])`
-/

namespace A290158.P16709416642792480077
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362856 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A290158.P16709416642792480077

namespace A290158

/-- `A362856(∑[4*n])` -/
def P16709416642792480077.Spec : Prop :=
  ∀ n, P16709416642792480077.a n = A290158 n

end A290158

/-!
# A290160: Decimal representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 670", based on the 5-celled von Neumann neighborhood.

The programs for A290160, there is no canonical definition to state claims against.
-/

/-! ## A290160.P6161832843920299850

`A290213(A046469(n))`
-/

namespace A290160.P6161832843920299850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290213 (A046469 n).toNat

end

end A290160.P6161832843920299850

/-! ## A290160.P12480840640032325405

`A255408(A290213(n))`
-/

namespace A290160.P12480840640032325405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255408 (A290213 n).toNat

end

end A290160.P12480840640032325405

/-! ## A290160.P6826476707867096953

`A290213(n)%(2*A366582(n+5))`
-/

namespace A290160.P6826476707867096953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A290213 n) (2 * A366582 (n + 5))

end

end A290160.P6826476707867096953

/-!
# A290163: Primes p such that A288814(4*p) - A288814(3*p) = 7.

The programs for A290163, there is no canonical definition to state claims against.
-/

/-! ## A290163.P115667234539331199

`∩[A153184(n+1), A290164(n+1)]`
-/

namespace A290163.P115667234539331199
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153184 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290164 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A290163.P115667234539331199

/-! ## A290163.P18433337396903353866

`∩[A153261(n+1), A290164(n+1)]`
-/

namespace A290163.P18433337396903353866
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153261 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290164 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A290163.P18433337396903353866

/-! ## A290163.P783098769455641916

`∩[A264737(n+1), A329991(n+1)]`
-/

namespace A290163.P783098769455641916
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264737 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329991 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A290163.P783098769455641916

/-!
# A290164: Primes p such that both 4*p - 3 and 3*p - 4 are prime.

The programs for A290164, there is no canonical definition to state claims against.
-/

/-! ## A290164.P16733624133430467168

`∩[A157978(n+1), A258261(n+1)]`
-/

namespace A290164.P16733624133430467168
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157978 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258261 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A290164.P16733624133430467168

/-! ## A290164.P14926761799628102825

`∩[A157978(n+1), A228121(n+1)]`
-/

namespace A290164.P14926761799628102825
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157978 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228121 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A290164.P14926761799628102825

/-! ## A290164.P446004880543861960

`∩[A228121(n+1), p?[A170821(n+2)]]`
-/

namespace A290164.P446004880543861960
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228121 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A170821 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => (f3 j).toNat.Prime) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A290164.P446004880543861960

/-! ## A290164.P1673050158388389042

`∩[A258261(n+1), p?[A170821(n+2)]]`
-/

namespace A290164.P1673050158388389042
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258261 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A170821 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => (f3 j).toNat.Prime) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A290164.P1673050158388389042

/-! ## A290164.P14913224629171686874

`p?[A051686(A087370(n+1))+A024893(n+1)]`
-/

namespace A290164.P14913224629171686874
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051686 (A087370 (n + 1)).toNat + A024893 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A290164.P14913224629171686874

/-!
# A290168: If n is even then a(n) = n^2*(n+2)/8, otherwise a(n) = (n-1)*n*(n+1)/8.

The programs for A290168, the canonical program `A290168.P6380866840987164291` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290168 has offset 0).

The definition of A290168 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A290168.P6380866840987164291

`ogf((2x^2+x^3+3x^4)/(1-x-3x^2+3x^3+3x^4-3x^5-x^6+x^7))`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A290168

/-- `ogf((2x^2+x^3+3x^4)/(1-x-3x^2+3x^3+3x^4-3x^5-x^6+x^7))` -/
def P6380866840987164291.Spec : Prop :=
  ∀ n, P6380866840987164291.a n = A290168 n

theorem P6380866840987164291.correct : P6380866840987164291.Spec := by
  intro n
  simp only [A290168]

end A290168

/-! ## A290168.P13741056638106440884

`C(∑[log2(gcd(2, n))], 2)*n`
-/

namespace A290168.P13741056638106440884
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (Nat.gcd 2 n : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.roundAway (∑ j ∈ Finset.range (n + 1), f1 j)).toNat 2 * n

end

end A290168.P13741056638106440884

namespace A290168

/-- `C(∑[log2(gcd(2, n))], 2)*n` -/
def P13741056638106440884.Spec : Prop :=
  ∀ n, (P13741056638106440884.a n : ℤ) = A290168 n

end A290168

/-! ## A290168.P7949177193356024546

`C(∑[char[2*n]], 2)*n`
-/

namespace A290168.P7949177193356024546
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j) 2 * n

end

end A290168.P7949177193356024546

namespace A290168

/-- `C(∑[char[2*n]], 2)*n` -/
def P7949177193356024546.Spec : Prop :=
  ∀ n, (P7949177193356024546.a n : ℤ) = A290168 n

end A290168

/-! ## A290168.P13611688691207358305

`(or(1, n)²-1)*n/8`
-/

namespace A290168.P13611688691207358305
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((Nat.lor 1 n ^ 2 : ℤ) - 1 : ℚ) * ((n : ℚ) / 8)

end

end A290168.P13611688691207358305

namespace A290168

/-- `(or(1, n)²-1)*n/8` -/
def P13611688691207358305.Spec : Prop :=
  ∀ n, P13611688691207358305.a n = (A290168 n : ℚ)

end A290168

/-! ## A290168.P7055472467178790380

`n*C(ceil((n+1)/2), 2)`
-/

namespace A290168.P7055472467178790380
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * Nat.choose ⌈(n + 1 : ℚ) / 2⌉.toNat 2

end

end A290168.P7055472467178790380

namespace A290168

/-- `n*C(ceil((n+1)/2), 2)` -/
def P7055472467178790380.Spec : Prop :=
  ∀ n, (P7055472467178790380.a n : ℤ) = A290168 n

end A290168

/-! ## A290168.P15731138339692893718

`n*∑[n-lcm(2, n)/2]`
-/

namespace A290168.P15731138339692893718
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) - (Nat.lcm 2 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A290168.P15731138339692893718

namespace A290168

/-- `n*∑[n-lcm(2, n)/2]` -/
def P15731138339692893718.Spec : Prop :=
  ∀ n, P15731138339692893718.a n = (A290168 n : ℚ)

end A290168

/-! ## A290168.P9610104449505488485

`n/2*∑[n%or(1, n)]`
-/

namespace A290168.P9610104449505488485
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % Nat.lor 1 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / 2 * ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ)

end

end A290168.P9610104449505488485

namespace A290168

/-- `n/2*∑[n%or(1, n)]` -/
def P9610104449505488485.Spec : Prop :=
  ∀ n, P9610104449505488485.a n = (A290168 n : ℚ)

end A290168

/-! ## A290168.P7105313999389370666

`n/2*∑[n*∑[(-1)^n]]`
-/

namespace A290168.P7105313999389370666
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / 2 * ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ)

end

end A290168.P7105313999389370666

namespace A290168

/-- `n/2*∑[n*∑[(-1)^n]]` -/
def P7105313999389370666.Spec : Prop :=
  ∀ n, P7105313999389370666.a n = (A290168 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P7105313999389370666.correct : P7105313999389370666.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A290168, Nat.add_sub_cancel, A290168.P7105313999389370666.f2, A290168.P7105313999389370666.f1, A290168.P7105313999389370666.a, A290168.P6380866840987164291.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      try simp only [Finset.sum_range_succ]
      try push_cast
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A290168

/-! ## A290168.P12816593437355725540

`n*∑[floor(n/2-a(n-1))]` with `a(0)=0`
-/

namespace A290168.P12816593437355725540
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  ⌊(n : ℚ) / 2 - (f1 (n - 1) : ℚ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A290168.P12816593437355725540

namespace A290168

/-- `n*∑[floor(n/2-a(n-1))]` -/
def P12816593437355725540.Spec : Prop :=
  ∀ n, P12816593437355725540.a n = A290168 n

end A290168

/-! ## A290168.P3400018944864441420

`n*∑[a(n-2)+a(n-2)^a(n-1)]` with `a(0)=0, a(1)=0`
-/

namespace A290168.P3400018944864441420
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 0] fun n f1 =>
  f1 (n - 2) + f1 (n - 2) ^ f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A290168.P3400018944864441420

namespace A290168

/-- `n*∑[a(n-2)+a(n-2)^a(n-1)]` -/
def P3400018944864441420.Spec : Prop :=
  ∀ n, (P3400018944864441420.a n : ℤ) = A290168 n

end A290168

/-! ## A290168.P18265153709694200347

`n*A110660(n)/2`
-/

namespace A290168.P18265153709694200347
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * A110660 n : ℚ) / 2

end

end A290168.P18265153709694200347

namespace A290168

/-- `n*A110660(n)/2` -/
def P18265153709694200347.Spec : Prop :=
  ∀ n, P18265153709694200347.a n = (A290168 n : ℚ)

end A290168

/-! ## A290168.P14416656631905689293

`A131475(n)-A111384(n)`
-/

namespace A290168.P14416656631905689293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131475 n - A111384 n

end

end A290168.P14416656631905689293

namespace A290168

/-- `A131475(n)-A111384(n)` -/
def P14416656631905689293.Spec : Prop :=
  ∀ n, P14416656631905689293.a n = A290168 n

end A290168

/-! ## A290168.P2475176975848494478

`A292551(n)-A317300(n)`
-/

namespace A290168.P2475176975848494478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292551 n - A317300 n

end

end A290168.P2475176975848494478

namespace A290168

/-- `A292551(n)-A317300(n)` -/
def P2475176975848494478.Spec : Prop :=
  ∀ n, P2475176975848494478.a n = A290168 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2475176975848494478.correct : P2475176975848494478.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A290168, Nat.add_sub_cancel, A290168.P2475176975848494478.a, A290168.P6380866840987164291.a, A292551, A292551.P8875257464476525026.a, A317300, A317300.P13438762233841147975.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [0, 0, 2, 1, 3] [1, -1, -3, 3, 3, -3, -1, 1] [1] [1, -1, -3, 3, 3, -3, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [0, 1, -2, 1, 7, -1] [1, -1, -3, 3, 3, -3, -1, 1] [1] [1, -1, -3, 3, 3, -3, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A290168

/-! ## A290168.P15096872547924616085

`lcm(A029579(n), A123596(n))`
-/

namespace A290168.P15096872547924616085
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A029579 n) (A123596 n)

end

end A290168.P15096872547924616085

namespace A290168

/-- `lcm(A029579(n), A123596(n))` -/
def P15096872547924616085.Spec : Prop :=
  ∀ n, (P15096872547924616085.a n : ℤ) = A290168 n

end A290168

/-! ## A290168.P174082353186090751

`A211539(n)+A060423(n+1)`
-/

namespace A290168.P174082353186090751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211539 n + A060423 (n + 1)

end

end A290168.P174082353186090751

namespace A290168

/-- `A211539(n)+A060423(n+1)` -/
def P174082353186090751.Spec : Prop :=
  ∀ n, P174082353186090751.a n = A290168 n

/-- Found by the tactic `common_recurrence`. -/
theorem P174082353186090751.correct : P174082353186090751.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A290168, Nat.add_sub_cancel, A290168.P174082353186090751.a, A290168.P6380866840987164291.a, A060423, A060423.P6661555164251420653.a, A211539, A211539.P10983255820154818639.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [0, 0, 2, 1, 3] [1, -1, -3, 3, 3, -3, -1, 1] [1] [1, -1, -3, 3, 3, -3, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [0, 0, 0, 0, 0, 5, 1] [1, -1, -3, 3, 3, -3, -1, 1] [1] [1, -1, -3, 3, 3, -3, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A290168

/-! ## A290168.P11878162869652071168

`A006918(n+1)+A060423(n+1)-A330640(n+1)`
-/

namespace A290168.P11878162869652071168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006918 (n + 1) + (A060423 (n + 1) - A330640 (n + 1))

end

end A290168.P11878162869652071168

namespace A290168

/-- `A006918(n+1)+A060423(n+1)-A330640(n+1)` -/
def P11878162869652071168.Spec : Prop :=
  ∀ n, P11878162869652071168.a n = A290168 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11878162869652071168.correct : P11878162869652071168.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A290168, Nat.add_sub_cancel, A290168.P11878162869652071168.a, A290168.P6380866840987164291.a, A006918, A006918.P15968856841439663541.a, A060423, A060423.P6661555164251420653.a, A330640, A330640.P1733543479566854379.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [0, 0, 2, 1, 3] [1, -1, -3, 3, 3, -3, -1, 1] [1] [1, -1, -3, 3, 3, -3, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1, -1, -1, 2, 0, -1, 1] [1, -2, -1, 4, -1, -2, 1] [1, 1] [1, -1, -3, 3, 3, -3, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [0, 0, 0, 0, 0, 5, 1] [1, -1, -3, 3, 3, -3, -1, 1] [1] [1, -1, -3, 3, 3, -3, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [0, 1] [1, -2, -1, 4, -1, -2, 1] [1, 1] [1, -1, -3, 3, 3, -3, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A290168

/-! ## A290168.P16298354897623405922

`A060423(n+1)+A080838(n+2)-A080838(n+1)`
-/

namespace A290168.P16298354897623405922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060423 (n + 1) + (A080838 (n + 2) - A080838 (n + 1))

end

end A290168.P16298354897623405922

namespace A290168

/-- `A060423(n+1)+A080838(n+2)-A080838(n+1)` -/
def P16298354897623405922.Spec : Prop :=
  ∀ n, P16298354897623405922.a n = A290168 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16298354897623405922.correct : P16298354897623405922.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A290168, Nat.add_sub_cancel, A290168.P16298354897623405922.a, A290168.P6380866840987164291.a, A060423, A060423.P6661555164251420653.a, A080838, A080838.P13835426070764825620.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [0, 0, 2, 1, 3] [1, -1, -3, 3, 3, -3, -1, 1] [1] [1, -1, -3, 3, 3, -3, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega, show m + 9 - 1 = m + 8 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [0, 0, 0, 2, 1] [1, -2, -1, 4, -1, -2, 1] [1, 1] [1, -1, -3, 3, 3, -3, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [0, 0, 0, 0, 0, 5, 1] [1, -1, -3, 3, 3, -3, -1, 1] [1] [1, -1, -3, 3, 3, -3, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [0, 0, 0, 2, 1] [1, -2, -1, 4, -1, -2, 1] [1, 1] [1, -1, -3, 3, 3, -3, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A290168

/-! ## A290168.P684890707463042184

`∑{#}[floor(n/2), n*#]`
-/

namespace A290168.P684890707463042184
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, n * k

end

end A290168.P684890707463042184

namespace A290168

/-- `∑{#}[floor(n/2), n*#]` -/
def P684890707463042184.Spec : Prop :=
  ∀ n, (P684890707463042184.a n : ℤ) = A290168 n

end A290168

/-! ## A290168.P8212018020149045887

`n*fp[2*fp[∑[n]]]`
-/

namespace A290168.P8212018020149045887
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun j => n < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A290168.P8212018020149045887

namespace A290168

/-- `n*fp[2*fp[∑[n]]]` -/
def P8212018020149045887.Spec : Prop :=
  ∀ n, (P8212018020149045887.a n : ℤ) = A290168 n

end A290168

/-!
# A290169: a(n) = least k such that both the sum of the smallest n divisors of k and the sum of its greatest n divisors are prime numbers.

The programs for A290169, there is no canonical definition to state claims against.
-/

/-! ## A290169.P6885573399471144748

`lcm(∑{d}[n+1, #]+1, A000005(2^n*∑[6^n]))`
-/

namespace A290169.P6885573399471144748
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm ((∑ d ∈ Nat.divisors (f1 n), d + 1 : ℕ) : ℤ) (A000005 (2 ^ n * (∑ j ∈ Finset.range (n + 1), f2 j)))

end

end A290169.P6885573399471144748

/-!
# A290172: Bases b for which there exists an integer y such that y^2 in base b consists of three identical digits.

The programs for A290172, there is no canonical definition to state claims against.
-/

/-! ## A290172.P5055919085151958962

`lt[A007913(n²+1+n), n]`
-/

namespace A290172.P5055919085151958962
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007913 (n ^ 2 + 1 + n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A290172.P5055919085151958962

/-! ## A290172.P9977725231289679906

`lt[n+1, A008833((n+1)²-n)]`
-/

namespace A290172.P9977725231289679906
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008833 ((n + 1) ^ 2 - n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A290172.P9977725231289679906

/-! ## A290172.P17725333211994787231

`lt[A007913(n*(n+1)+1)+1, n]`
-/

namespace A290172.P17725333211994787231
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007913 (n * (n + 1) + 1) + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A290172.P17725333211994787231

/-!
# A290176: Bases b for which there exists an integer y such that y^3 in base b looks like [c,d,c,d] for some base-b digits c, d.

The programs for A290176, there is no canonical definition to state claims against.
-/

/-! ## A290176.P11892674691101310994

`lt[A364911(n), A336551(n²+1)]`
-/

namespace A290176.P11892674691101310994
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364911 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336551 (n ^ 2 + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A290176.P11892674691101310994

/-! ## A290176.P5686528963222266161

`lt[A007947(A002522(n)), A336349(n+1)]`
-/

namespace A290176.P5686528963222266161
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (A002522 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336349 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A290176.P5686528963222266161

/-!
# A290179: Permanent of the Vandermonde matrix of the first n prime numbers.

The programs for A290179, there is no canonical definition to state claims against.
-/

/-! ## A290179.P762935371365753860

`A389595(A002110(n))`
-/

namespace A290179.P762935371365753860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389595 (A002110 n).toNat

end

end A290179.P762935371365753860

/-!
# A290180: Coefficients in expansion of E_8*Delta^2 where Delta is the generating function of Ramanujan's tau function (A000594).

The programs for A290180, there is no canonical definition to state claims against.
-/

/-! ## A290180.P15509111028575069305

`∑{#}[n, A027364(#+1)*A027364(n-#+1)]`
-/

namespace A290180.P15509111028575069305
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A027364 (k + 1) * A027364 ((n : ℤ) - (k : ℤ) + 1).toNat

end

end A290180.P15509111028575069305

/-!
# A290184: Numbers k such that k mod phi(k) = lambda(k).

The programs for A290184, there is no canonical definition to state claims against.
-/

/-! ## A290184.P12912566574067536283

`A128672(A355547(n+1))`
-/

namespace A290184.P12912566574067536283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128672 (A355547 (n + 1)).toNat

end

end A290184.P12912566574067536283

/-! ## A290184.P3558058440125595008

`∩[A035166(n+1), A291022(n+1)]`
-/

namespace A290184.P3558058440125595008
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035166 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291022 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A290184.P3558058440125595008

/-! ## A290184.P4601011515764420861

`∩[A128672(n+1), A291022(n+1)]`
-/

namespace A290184.P4601011515764420861
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128672 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291022 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A290184.P4601011515764420861

/-! ## A290184.P10246760500310984440

`∩[A128672(n+1), A350780(n+1)]`
-/

namespace A290184.P10246760500310984440
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128672 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350780 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A290184.P10246760500310984440

/-!
# A290186: Expansion of (1+x)/ ((1+x)^3-7*x).

The programs for A290186, the canonical program `A290186.P7268601813827595339` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290186 has offset 0).

The definition of A290186 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+x)/(1-4x+3x^2+x^3))` (program `A290186.P7268601813827595339`, by `A290186.P7268601813827595339.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A290186.P7268601813827595339

`ogf((1+x)/(1-4x+3x^2+x^3))`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A290186

/-- `ogf((1+x)/(1-4x+3x^2+x^3))` -/
def P7268601813827595339.Spec : Prop :=
  ∀ n, P7268601813827595339.a n = A290186 n

theorem P7268601813827595339.correct : P7268601813827595339.Spec := by
  intro n
  simp only [A290186]

end A290186

/-! ## A290186.P16377834564182734282

`A215404(n+2)+A215404(n+1)`
-/

namespace A290186.P16377834564182734282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215404 (n + 2) + A215404 (n + 1)

end

end A290186.P16377834564182734282

namespace A290186

/-- `A215404(n+2)+A215404(n+1)` -/
def P16377834564182734282.Spec : Prop :=
  ∀ n, P16377834564182734282.a n = A290186 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16377834564182734282.correct : P16377834564182734282.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A290186, Nat.add_sub_cancel, A290186.P16377834564182734282.a, A290186.P7268601813827595339.a, A215404, A215404.P12073808530060612332.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 1] [1, -4, 3, 1] [1] [1, -4, 3, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A290186

/-! ## A290186.P13953003917313446094

`∑[A215404(2+n)-A215404(n)]`
-/

namespace A290186.P13953003917313446094
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215404 (2 + n) - A215404 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A290186.P13953003917313446094

namespace A290186

/-- `∑[A215404(2+n)-A215404(n)]` -/
def P13953003917313446094.Spec : Prop :=
  ∀ n, P13953003917313446094.a n = A290186 n

end A290186

/-! ## A290186.P9916948664495346807

`∑[A116423(n+1)+A116423(n+2)]`
-/

namespace A290186.P9916948664495346807
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116423 (n + 1) + A116423 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A290186.P9916948664495346807

namespace A290186

/-- `∑[A116423(n+1)+A116423(n+2)]` -/
def P9916948664495346807.Spec : Prop :=
  ∀ n, P9916948664495346807.a n = A290186 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9916948664495346807.correct : P9916948664495346807.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A290186, Nat.add_sub_cancel, A290186.P9916948664495346807.f1, A290186.P9916948664495346807.a, A290186.P7268601813827595339.a, A116423, A116423.P766899357930844803.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 1] [1, -4, 3, 1] [1, -1] [1, -5, 7, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A290186

/-! ## A290186.P17924865673811276918

`∑[A136776(n+2)-A085810(n+1)]`
-/

namespace A290186.P17924865673811276918
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136776 (n + 2) - A085810 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A290186.P17924865673811276918

namespace A290186

/-- `∑[A136776(n+2)-A085810(n+1)]` -/
def P17924865673811276918.Spec : Prop :=
  ∀ n, P17924865673811276918.a n = A290186 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17924865673811276918.correct : P17924865673811276918.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A290186, Nat.add_sub_cancel, A290186.P17924865673811276918.f1, A290186.P17924865673811276918.a, A290186.P7268601813827595339.a, A085810, A085810.P1022814564311812616.a, A136776, A136776.P984565126646447848.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 1] [1, -4, 3, 1] [1, -1] [1, -5, 7, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A290186

/-! ## A290186.P13261241779029595725

`A116423(n+3)+A116423(n+3)-A085810(n+3)`
-/

namespace A290186.P13261241779029595725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116423 (n + 3) + (A116423 (n + 3) - A085810 (n + 3))

end

end A290186.P13261241779029595725

namespace A290186

/-- `A116423(n+3)+A116423(n+3)-A085810(n+3)` -/
def P13261241779029595725.Spec : Prop :=
  ∀ n, P13261241779029595725.a n = A290186 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13261241779029595725.correct : P13261241779029595725.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A290186, Nat.add_sub_cancel, A290186.P13261241779029595725.a, A290186.P7268601813827595339.a, A085810, A085810.P1022814564311812616.a, A116423, A116423.P766899357930844803.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 1] [1, -4, 3, 1] [1] [1, -4, 3, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A290186

/-! ## A290186.P17672400596041870006

`(A085810(n+4)+A085810(n+4))%A085810(n+3)`
-/

namespace A290186.P17672400596041870006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A085810 (n + 4) + A085810 (n + 4)) (A085810 (n + 3))

end

end A290186.P17672400596041870006

namespace A290186

/-- `(A085810(n+4)+A085810(n+4))%A085810(n+3)` -/
def P17672400596041870006.Spec : Prop :=
  ∀ n, P17672400596041870006.a n = A290186 n

end A290186

/-! ## A290186.P752734993864170539

`∑{#}[n+1, (-1)^(n+1-#)*C(n+1, #)*A217274(#)]`
-/

namespace A290186.P752734993864170539
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n + 1 : ℤ) - (k : ℤ) : ℤ) * (Nat.choose (n + 1) k : ℚ) * (A217274 k : ℚ)

end

end A290186.P752734993864170539

namespace A290186

/-- `∑{#}[n+1, (-1)^(n+1-#)*C(n+1, #)*A217274(#)]` -/
def P752734993864170539.Spec : Prop :=
  ∀ n, P752734993864170539.a n = (A290186 n : ℚ)

end A290186

/-!
# A290188: Primes of the form k!*3^k + 1.

The programs for A290188, there is no canonical definition to state claims against.
-/

/-! ## A290188.P9834396644032113352

`A037082(∪[A054569(n+1), A296859(n+1)])`
-/

namespace A290188.P9834396644032113352
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054569 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296859 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037082 (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n)

end

end A290188.P9834396644032113352

/-!
# A290190: Minimum sum of mutual Manhattan distances of n distinct grid points in a cubic lattice.

The programs for A290190, there is no canonical definition to state claims against.
-/

/-! ## A290190.P18354367327353801891

`∑[∑[A356166(A156180(n))]]`
-/

namespace A290190.P18354367327353801891
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356166 (A156180 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A290190.P18354367327353801891

/-! ## A290190.P4697299317601628124

`∑[∑[A006519(A000129(n+1))]]`
-/

namespace A290190.P4697299317601628124
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006519 (A000129 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A290190.P4697299317601628124

/-! ## A290190.P14501940291864368600

`∑[∑[A006519(A100163(n+1))]]`
-/

namespace A290190.P14501940291864368600
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006519 (A100163 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A290190.P14501940291864368600

/-! ## A290190.P11138971887921880054

`∑[∑[A006519(A100189(n+1))]]`
-/

namespace A290190.P11138971887921880054
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006519 (A100189 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A290190.P11138971887921880054

/-!
# A290191: Binary representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 673", based on the 5-celled von Neumann neighborhood.

The programs for A290191, the canonical program `A290191.P8570507958163931517` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290191 has offset 0).

The definition of A290191 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 100 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A290191.P16096942912630140748

`∑[abs(or(1, (-10)^n))]`
-/

namespace A290191.P16096942912630140748
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.lor 1 ((-10) ^ n)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A290191.P16096942912630140748

namespace A290191

/-- `∑[abs(or(1, (-10)^n))]` -/
def P16096942912630140748.Spec : Prop :=
  ∀ n, P16096942912630140748.a n = A290191 n

end A290191

/-! ## A290191.P8570507958163931517

`∑[10^n]-n%2`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A290191

/-- `∑[10^n]-n%2` -/
def P8570507958163931517.Spec : Prop :=
  ∀ n, P8570507958163931517.a n = A290191 n

theorem P8570507958163931517.correct : P8570507958163931517.Spec := by
  intro n
  simp only [A290191]

end A290191

/-! ## A290191.P8658417874579471527

`∑[10^n]-and(1, n)`
-/

namespace A290191.P8658417874579471527
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (Nat.land 1 n : ℤ)

end

end A290191.P8658417874579471527

namespace A290191

/-- `∑[10^n]-and(1, n)` -/
def P8658417874579471527.Spec : Prop :=
  ∀ n, P8658417874579471527.a n = A290191 n

/-- Found by the tactic `unfold_simp`. -/
theorem P8658417874579471527.correct : P8658417874579471527.Spec := by
  intro n
  simp only [A290191, Nat.add_sub_cancel, A290191.P8658417874579471527.f1, A290191.P8658417874579471527.a, A290191.P8570507958163931517.f1, A290191.P8570507958163931517.a, SequenceMachineLib.memo_apply]
  try simp

end A290191

/-! ## A290191.P2781795659410137382

`xor(and(1, n), ∑[10^n])`
-/

namespace A290191.P2781795659410137382
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (Nat.land 1 n) (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A290191.P2781795659410137382

namespace A290191

/-- `xor(and(1, n), ∑[10^n])` -/
def P2781795659410137382.Spec : Prop :=
  ∀ n, (P2781795659410137382.a n : ℤ) = A290191 n

end A290191

/-! ## A290191.P545454882122564092

`∑[10^n]-char[or(1, n)]`
-/

namespace A290191.P545454882122564092
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10 ^ n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ)

end

end A290191.P545454882122564092

namespace A290191

/-- `∑[10^n]-char[or(1, n)]` -/
def P545454882122564092.Spec : Prop :=
  ∀ n, P545454882122564092.a n = A290191 n

end A290191

/-! ## A290191.P11721614461639771107

`ogf((1+10x^2)/(1-10x-x^2+10x^3))`
-/

namespace A290191.P11721614461639771107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 10] [1, -10, -1, 10] n

end

end A290191.P11721614461639771107

namespace A290191

/-- `ogf((1+10x^2)/(1-10x-x^2+10x^3))` -/
def P11721614461639771107.Spec : Prop :=
  ∀ n, P11721614461639771107.a n = A290191 n

/-- Found by the tactic `generating_function`. -/
theorem P11721614461639771107.correct : P11721614461639771107.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A290191, Nat.add_sub_cancel, A290191.P11721614461639771107.a, A290191.P8570507958163931517.f1, A290191.P8570507958163931517.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      try simp only [Finset.sum_range_succ]
      try push_cast
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A290191

/-! ## A290191.P3701560313739952084

`or(1, n)-∑[1-10^n]`
-/

namespace A290191.P3701560313739952084
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (10 ^ n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor 1 n : ℤ) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A290191.P3701560313739952084

namespace A290191

/-- `or(1, n)-∑[1-10^n]` -/
def P3701560313739952084.Spec : Prop :=
  ∀ n, P3701560313739952084.a n = A290191 n

end A290191

/-! ## A290191.P13108993875758147276

`∑[10^n]-Δ[floor(n/2)]`
-/

namespace A290191.P13108993875758147276
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10 ^ n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (f2 (n + 1) - f2 n)

end

end A290191.P13108993875758147276

namespace A290191

/-- `∑[10^n]-Δ[floor(n/2)]` -/
def P13108993875758147276.Spec : Prop :=
  ∀ n, P13108993875758147276.a n = A290191 n

end A290191

/-! ## A290191.P4691535328848695323

`xor(1, a(n-1)+10^n)` with `a(0)=1`
-/

namespace A290191.P4691535328848695323
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.xor 1 (a (n - 1) + 10 ^ n)

end

end A290191.P4691535328848695323

namespace A290191

/-- `xor(1, a(n-1)+10^n)` -/
def P4691535328848695323.Spec : Prop :=
  ∀ n, (P4691535328848695323.a n : ℤ) = A290191 n

end A290191

/-! ## A290191.P8720820013355459759

`∑[abs(A103461(n))]`
-/

namespace A290191.P8720820013355459759
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A103461 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A290191.P8720820013355459759

namespace A290191

/-- `∑[abs(A103461(n))]` -/
def P8720820013355459759.Spec : Prop :=
  ∀ n, P8720820013355459759.a n = A290191 n

end A290191

/-! ## A290191.P1042371748328331199

`xor(1, ∑[A098611(n)])`
-/

namespace A290191.P1042371748328331199
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098611 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A290191.P1042371748328331199

namespace A290191

/-- `xor(1, ∑[A098611(n)])` -/
def P1042371748328331199.Spec : Prop :=
  ∀ n, P1042371748328331199.a n = A290191 n

end A290191

/-! ## A290191.P17442991486326058756

`A094026(or(1, n)+n)`
-/

namespace A290191.P17442991486326058756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094026 (Nat.lor 1 n + n)

end

end A290191.P17442991486326058756

namespace A290191

/-- `A094026(or(1, n)+n)` -/
def P17442991486326058756.Spec : Prop :=
  ∀ n, P17442991486326058756.a n = A290191 n

end A290191

/-! ## A290191.P2988110782210940335

`A309761(A084265(n))`
-/

namespace A290191.P2988110782210940335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309761 (A084265 n).toNat

end

end A290191.P2988110782210940335

namespace A290191

/-- `A309761(A084265(n))` -/
def P2988110782210940335.Spec : Prop :=
  ∀ n, P2988110782210940335.a n = A290191 n

end A290191

/-! ## A290191.P11445699134470181975

`∑[A002283(n)+1-A062157(n)]`
-/

namespace A290191.P11445699134470181975
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002283 n + (1 - A062157 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A290191.P11445699134470181975

namespace A290191

/-- `∑[A002283(n)+1-A062157(n)]` -/
def P11445699134470181975.Spec : Prop :=
  ∀ n, P11445699134470181975.a n = A290191 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11445699134470181975.correct : P11445699134470181975.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290191] [A290191.P11445699134470181975.f1, A290191.P11445699134470181975.a, A290191.P8570507958163931517.f1, A290191.P8570507958163931517.a] [A002283, A002283.P2252111154706607536.a, A062157, A062157.P13834877263571195293.a]

end A290191

/-! ## A290191.P2447861008699049204

`Δ[A014824(n)-A110654(n+1)]`
-/

namespace A290191.P2447861008699049204
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014824 n - A110654 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A290191.P2447861008699049204

namespace A290191

/-- `Δ[A014824(n)-A110654(n+1)]` -/
def P2447861008699049204.Spec : Prop :=
  ∀ n, P2447861008699049204.a n = A290191 n

end A290191

/-! ## A290191.P144469991985850388

`∑[A011557(n)+n-A014681(n)]`
-/

namespace A290191.P144469991985850388
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011557 n + ((n : ℤ) - A014681 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A290191.P144469991985850388

namespace A290191

/-- `∑[A011557(n)+n-A014681(n)]` -/
def P144469991985850388.Spec : Prop :=
  ∀ n, P144469991985850388.a n = A290191 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P144469991985850388.correct : P144469991985850388.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290191] [A290191.P144469991985850388.f1, A290191.P144469991985850388.a, A290191.P8570507958163931517.f1, A290191.P8570507958163931517.a] [A011557, A011557.P11220211478167790856.a, A014681, A014681.P5993139036264792398.a]

end A290191

/-!
# A290192: Binary representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 705", based on the 5-celled von Neumann neighborhood.

The programs for A290192, the canonical program `A290192.P5553061541143478397` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290192 has offset 0).

The definition of A290192 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 100 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A290192.P15386559321897218400

`ogf((1+91x^3+89x^4+10x^5)/(1-10x-x^2+10x^3))`
-/

namespace A290192.P15386559321897218400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 0, 91, 89, 10] [1, -10, -1, 10] n

end

end A290192.P15386559321897218400

namespace A290192

/-- `ogf((1+91x^3+89x^4+10x^5)/(1-10x-x^2+10x^3))` -/
def P15386559321897218400.Spec : Prop :=
  ∀ n, P15386559321897218400.a n = A290192 n

end A290192

/-! ## A290192.P4797899775727839249

`xor(A014306(n²), A290070(n))`
-/

namespace A290192.P4797899775727839249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A014306 (n ^ 2)) (A290070 n)

end

end A290192.P4797899775727839249

namespace A290192

/-- `xor(A014306(n²), A290070(n))` -/
def P4797899775727839249.Spec : Prop :=
  ∀ n, P4797899775727839249.a n = A290192 n

end A290192

/-! ## A290192.P17823160429669438965

`A290111(n)-char[A103517(n)]`
-/

namespace A290192.P17823160429669438965
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103517 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290111 n - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A290192.P17823160429669438965

namespace A290192

/-- `A290111(n)-char[A103517(n)]` -/
def P17823160429669438965.Spec : Prop :=
  ∀ n, P17823160429669438965.a n = A290192 n

end A290192

/-! ## A290192.P11034043662194915464

`A290111(n)-char[A208332(n+1)]`
-/

namespace A290192.P11034043662194915464
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208332 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290111 n - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A290192.P11034043662194915464

namespace A290192

/-- `A290111(n)-char[A208332(n+1)]` -/
def P11034043662194915464.Spec : Prop :=
  ∀ n, P11034043662194915464.a n = A290192 n

end A290192

/-! ## A290192.P12518201952685472289

`xor(A000035(A007918(n)), A290070(n))`
-/

namespace A290192.P12518201952685472289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A000035 (A007918 n).toNat) (A290070 n)

end

end A290192.P12518201952685472289

namespace A290192

/-- `xor(A000035(A007918(n)), A290070(n))` -/
def P12518201952685472289.Spec : Prop :=
  ∀ n, P12518201952685472289.a n = A290192 n

end A290192

/-! ## A290192.P5553061541143478397

`A290070(n)+A290194(n)-A290073(n)`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A290192

/-- `A290070(n)+A290194(n)-A290073(n)` -/
def P5553061541143478397.Spec : Prop :=
  ∀ n, P5553061541143478397.a n = A290192 n

theorem P5553061541143478397.correct : P5553061541143478397.Spec := by
  intro n
  simp only [A290192]

end A290192

/-! ## A290192.P7053642549644108014

`A290111(n)+A290194(n)-A290113(n)`
-/

namespace A290192.P7053642549644108014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290111 n + (A290194 n - A290113 n)

end

end A290192.P7053642549644108014

namespace A290192

/-- `A290111(n)+A290194(n)-A290113(n)` -/
def P7053642549644108014.Spec : Prop :=
  ∀ n, P7053642549644108014.a n = A290192 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7053642549644108014.correct : P7053642549644108014.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290192] [A290192.P7053642549644108014.a, A290192.P5553061541143478397.a] [A290070, A290070.P6745444455141305829.a, A290073, A290073.P2813329921165927220.a, A290111, A290111.P6308211452929282687.a, A290113, A290113.P12940986176026262881.a, A290194, A290194.P11162832273039395956.a]

end A290192

/-!
# A290193: Binary representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 705", based on the 5-celled von Neumann neighborhood.

The programs for A290193, there is no canonical definition to state claims against.
-/

/-! ## A290193.P16320317769619913040

`A290197(n)+A283649(n)-A283708(n)`
-/

namespace A290193.P16320317769619913040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290197 n + A283649 n - A283708 n

end

end A290193.P16320317769619913040

/-! ## A290193.P11176875375146246804

`A283649(n)+A007088(A290199(n))-A283708(n)`
-/

namespace A290193.P11176875375146246804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283649 n + A007088 (A290199 n).toNat - A283708 n

end

end A290193.P11176875375146246804

/-! ## A290193.P15922581024854747879

`A007088(A290195(n))`
-/

namespace A290193.P15922581024854747879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A290195 n).toNat

end

end A290193.P15922581024854747879

/-! ## A290193.P8801066090062427895

`A305989(A290194(n))`
-/

namespace A290193.P8801066090062427895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305989 (A290194 n).toNat

end

end A290193.P8801066090062427895

/-!
# A290194: Decimal representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 705", based on the 5-celled von Neumann neighborhood.

The programs for A290194, the canonical program `A290194.P11162832273039395956` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290194 has offset 0).

The definition of A290194 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 332 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A290194.P11162832273039395956

`ogf((1+3x^3+x^4+2x^5)/(1-2x-x^2+2x^3))`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A290194

/-- `ogf((1+3x^3+x^4+2x^5)/(1-2x-x^2+2x^3))` -/
def P11162832273039395956.Spec : Prop :=
  ∀ n, P11162832273039395956.a n = A290194 n

theorem P11162832273039395956.correct : P11162832273039395956.Spec := by
  intro n
  simp only [A290194]

end A290194

/-! ## A290194.P10451885953134344599

`2*a(n-1)+a(n-2)-2*a(n-3)` with `a(0)=1, a(1)=2, a(2)=5, a(3)=13, a(4)=28, a(5)=61`
-/

namespace A290194.P10451885953134344599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 5, 13, 28, 61] fun n a =>
  2 * a (n - 1) + a (n - 2) - 2 * a (n - 3)

end

end A290194.P10451885953134344599

namespace A290194

/-- `2*a(n-1)+a(n-2)-2*a(n-3)` -/
def P10451885953134344599.Spec : Prop :=
  ∀ n, P10451885953134344599.a n = A290194 n

/-- Found by the tactic `generating_function`. -/
theorem P10451885953134344599.correct : P10451885953134344599.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A290194, Nat.add_sub_cancel, A290194.P10451885953134344599.a, A290194.P11162832273039395956.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A290194

/-! ## A290194.P5751131178915767198

`and(∑[2^(n-char[2])], A290828(n))`
-/

namespace A290194.P5751131178915767198
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

open Classical in
def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (SequenceMachineLib.roundAway (∑ j ∈ Finset.range (n + 1), f1 j)) (A290828 n)

end

end A290194.P5751131178915767198

namespace A290194

/-- `and(∑[2^(n-char[2])], A290828(n))` -/
def P5751131178915767198.Spec : Prop :=
  ∀ n, P5751131178915767198.a n = A290194 n

end A290194

/-! ## A290194.P11268412279485304223

`xor(A091270(n), A267043(n))`
-/

namespace A290194.P11268412279485304223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A091270 n) (A267043 n)

end

end A290194.P11268412279485304223

namespace A290194

/-- `xor(A091270(n), A267043(n))` -/
def P11268412279485304223.Spec : Prop :=
  ∀ n, P11268412279485304223.a n = A290194 n

end A290194

/-! ## A290194.P12911036491189905651

`xor(char[A290082(n+3)], A290073(n))`
-/

namespace A290194.P12911036491189905651
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290082 (n + 3)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) (A290073 n)

end

end A290194.P12911036491189905651

namespace A290194

/-- `xor(char[A290082(n+3)], A290073(n))` -/
def P12911036491189905651.Spec : Prop :=
  ∀ n, P12911036491189905651.a n = A290194 n

end A290194

/-! ## A290194.P12102702806954183382

`A290828(n)-A289296(n)%(n+1)`
-/

namespace A290194.P12102702806954183382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290828 n - Int.tmod (A289296 n) (n + 1 : ℤ)

end

end A290194.P12102702806954183382

namespace A290194

/-- `A290828(n)-A289296(n)%(n+1)` -/
def P12102702806954183382.Spec : Prop :=
  ∀ n, P12102702806954183382.a n = A290194 n

end A290194

/-! ## A290194.P6233463372835039718

`xor(A000035(A007918(n)), A290073(n))`
-/

namespace A290194.P6233463372835039718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A000035 (A007918 n).toNat) (A290073 n)

end

end A290194.P6233463372835039718

namespace A290194

/-- `xor(A000035(A007918(n)), A290073(n))` -/
def P6233463372835039718.Spec : Prop :=
  ∀ n, P6233463372835039718.a n = A290194 n

end A290194

/-! ## A290194.P16642036937656390619

`A289098(n)-xor(A289098(n), A290828(n))`
-/

namespace A290194.P16642036937656390619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289098 n - Int.xor (A289098 n) (A290828 n)

end

end A290194.P16642036937656390619

namespace A290194

/-- `A289098(n)-xor(A289098(n), A290828(n))` -/
def P16642036937656390619.Spec : Prop :=
  ∀ n, P16642036937656390619.a n = A290194 n

end A290194

/-! ## A290194.P15783233629306113399

`floor(A007583(n)/A005578(n)-A000035(n))`
-/

namespace A290194.P15783233629306113399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A007583 n : ℚ) / (A005578 n : ℚ) - (A000035 n : ℚ)⌋

end

end A290194.P15783233629306113399

namespace A290194

/-- `floor(A007583(n)/A005578(n)-A000035(n))` -/
def P15783233629306113399.Spec : Prop :=
  ∀ n, P15783233629306113399.a n = A290194 n

end A290194

/-!
# A290195: Decimal representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 705", based on the 5-celled von Neumann neighborhood.

The programs for A290195, the canonical program `A290195.P9621791207342674564` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290195 has offset 0).

The definition of A290195 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 333 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A290195.P9761144374901586006

`ogf((1+6x^3-20x^4+16x^5)/(1-x-4x^2+4x^3))`
-/

namespace A290195.P9761144374901586006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 0, 6, -20, 16] [1, -1, -4, 4] n

end

end A290195.P9761144374901586006

namespace A290195

/-- `ogf((1+6x^3-20x^4+16x^5)/(1-x-4x^2+4x^3))` -/
def P9761144374901586006.Spec : Prop :=
  ∀ n, P9761144374901586006.a n = A290195 n

end A290195

/-! ## A290195.P12248767860408448985

`a(n-1)+4*a(n-2)-4*a(n-3)` with `a(0)=1, a(1)=1, a(2)=5, a(3)=11, a(4)=7, a(5)=47`
-/

namespace A290195.P12248767860408448985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 5, 11, 7, 47] fun n a =>
  a (n - 1) + 4 * a (n - 2) - 4 * a (n - 3)

end

end A290195.P12248767860408448985

namespace A290195

/-- `a(n-1)+4*a(n-2)-4*a(n-3)` -/
def P12248767860408448985.Spec : Prop :=
  ∀ n, P12248767860408448985.a n = A290195 n

end A290195

/-! ## A290195.P1759412408461361961

`4*a(n-2)+3` with `a(0)=1, a(1)=1, a(2)=5, a(3)=11, a(4)=7`
-/

namespace A290195.P1759412408461361961
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 5, 11, 7] fun n a =>
  4 * a (n - 2) + 3

end

end A290195.P1759412408461361961

namespace A290195

/-- `4*a(n-2)+3` -/
def P1759412408461361961.Spec : Prop :=
  ∀ n, (P1759412408461361961.a n : ℤ) = A290195 n

end A290195

/-! ## A290195.P9621791207342674564

`xor(and(n, A011782(n)), A283651(n))`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A290195

/-- `xor(and(n, A011782(n)), A283651(n))` -/
def P9621791207342674564.Spec : Prop :=
  ∀ n, P9621791207342674564.a n = A290195 n

theorem P9621791207342674564.correct : P9621791207342674564.Spec := by
  intro n
  simp only [A290195]

end A290195

/-! ## A290195.P16637003136801310664

`xor(A130779(n), A283651(A028310(n)))`
-/

namespace A290195.P16637003136801310664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A130779 n) (A283651 (A028310 n).toNat)

end

end A290195.P16637003136801310664

namespace A290195

/-- `xor(A130779(n), A283651(A028310(n)))` -/
def P16637003136801310664.Spec : Prop :=
  ∀ n, P16637003136801310664.a n = A290195 n

end A290195

/-! ## A290195.P6909208451730064983

`and(A290114(n), A290829(n))`
-/

namespace A290195.P6909208451730064983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A290114 n) (A290829 n)

end

end A290195.P6909208451730064983

namespace A290195

/-- `and(A290114(n), A290829(n))` -/
def P6909208451730064983.Spec : Prop :=
  ∀ n, P6909208451730064983.a n = A290195 n

end A290195

/-! ## A290195.P16841345210050165405

`or(1, and(A055010(n), A283651(n)))`
-/

namespace A290195.P16841345210050165405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (Int.land (A055010 n) (A283651 n))

end

end A290195.P16841345210050165405

namespace A290195

/-- `or(1, and(A055010(n), A283651(n)))` -/
def P16841345210050165405.Spec : Prop :=
  ∀ n, P16841345210050165405.a n = A290195 n

end A290195

/-! ## A290195.P12287501469791924396

`or(1, and(A055010(n), A284485(n)))`
-/

namespace A290195.P12287501469791924396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (Int.land (A055010 n) (A284485 n))

end

end A290195.P12287501469791924396

namespace A290195

/-- `or(1, and(A055010(n), A284485(n)))` -/
def P12287501469791924396.Spec : Prop :=
  ∀ n, P12287501469791924396.a n = A290195 n

end A290195

/-! ## A290195.P17603870112341993048

`or(1, and(A284485(n), A290114(n)))`
-/

namespace A290195.P17603870112341993048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (Int.land (A284485 n) (A290114 n))

end

end A290195.P17603870112341993048

namespace A290195

/-- `or(1, and(A284485(n), A290114(n)))` -/
def P17603870112341993048.Spec : Prop :=
  ∀ n, P17603870112341993048.a n = A290195 n

end A290195

/-! ## A290195.P7791258128884782341

`and(A055010(A233583(n+1)), A290829(n))`
-/

namespace A290195.P7791258128884782341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A055010 (A233583 (n + 1)).toNat) (A290829 n)

end

end A290195.P7791258128884782341

namespace A290195

/-- `and(A055010(A233583(n+1)), A290829(n))` -/
def P7791258128884782341.Spec : Prop :=
  ∀ n, P7791258128884782341.a n = A290195 n

end A290195

/-! ## A290195.P7084094542001510830

`and(A290114(n)²*A289099(n), A290114(n))`
-/

namespace A290195.P7084094542001510830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A290114 n ^ 2 * A289099 n) (A290114 n)

end

end A290195.P7084094542001510830

namespace A290195

/-- `and(A290114(n)²*A289099(n), A290114(n))` -/
def P7084094542001510830.Spec : Prop :=
  ∀ n, P7084094542001510830.a n = A290195 n

end A290195

/-! ## A290195.P3167100853229203588

`and(A290114(n)²*A099035(n+1), A290114(n))`
-/

namespace A290195.P3167100853229203588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A290114 n ^ 2 * A099035 (n + 1)) (A290114 n)

end

end A290195.P3167100853229203588

namespace A290195

/-- `and(A290114(n)²*A099035(n+1), A290114(n))` -/
def P3167100853229203588.Spec : Prop :=
  ∀ n, P3167100853229203588.a n = A290195 n

end A290195

/-!
# A290196: Binary representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 721", based on the 5-celled von Neumann neighborhood.

The programs for A290196, the canonical program `A290196.P16120277252629656812` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290196 has offset 0).

The definition of A290196 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 100 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A290196.P16120277252629656812

`∑[10^n]-a(floor(3/n))` with `a(0)=1, a(1)=10`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A290196

/-- `∑[10^n]-a(floor(3/n))` -/
def P16120277252629656812.Spec : Prop :=
  ∀ n, P16120277252629656812.a n = A290196 n

theorem P16120277252629656812.correct : P16120277252629656812.Spec := by
  intro n
  simp only [A290196]

end A290196

/-! ## A290196.P16757876209685746053

`A007088(A290198(n))`
-/

namespace A290196.P16757876209685746053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A290198 n).toNat

end

end A290196.P16757876209685746053

namespace A290196

/-- `A007088(A290198(n))` -/
def P16757876209685746053.Spec : Prop :=
  ∀ n, P16757876209685746053.a n = A290196 n

end A290196

/-!
# A290197: Binary representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 721", based on the 5-celled von Neumann neighborhood.

The programs for A290197, there is no canonical definition to state claims against.
-/

/-! ## A290197.P13530071822423696302

`A290193(n)+A283708(n)-A283649(n)`
-/

namespace A290197.P13530071822423696302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290193 n + A283708 n - A283649 n

end

end A290197.P13530071822423696302

/-! ## A290197.P13543757906873908623

`A007088(A290199(n))`
-/

namespace A290197.P13543757906873908623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A290199 n).toNat

end

end A290197.P13543757906873908623

/-! ## A290197.P797241833229188522

`A305989(A290198(n))`
-/

namespace A290197.P797241833229188522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305989 (A290198 n).toNat

end

end A290197.P797241833229188522

/-!
# A290198: Decimal representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 721", based on the 5-celled von Neumann neighborhood.

The programs for A290198, the canonical program `A290198.P6667121910537351259` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290198 has offset 0).

The definition of A290198 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 332 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A290198.P9316532977806852077

`ogf((1-x+x^2+2x^3+x^4-2x^5)/(1-3x+2x^2))`
-/

namespace A290198.P9316532977806852077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, 1, 2, 1, -2] [1, -3, 2] n

end

end A290198.P9316532977806852077

namespace A290198

/-- `ogf((1-x+x^2+2x^3+x^4-2x^5)/(1-3x+2x^2))` -/
def P9316532977806852077.Spec : Prop :=
  ∀ n, P9316532977806852077.a n = A290198 n

end A290198

/-! ## A290198.P9316301608197235094

`floor(2^(n+1-acot(a(n-1))))` with `a(0)=1`
-/

namespace A290198.P9316301608197235094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌊(2 : ℝ) ^ ((n + 1 : ℝ) - SequenceMachineLib.acot (a (n - 1) : ℝ))⌋

end

end A290198.P9316301608197235094

namespace A290198

/-- `floor(2^(n+1-acot(a(n-1))))` -/
def P9316301608197235094.Spec : Prop :=
  ∀ n, P9316301608197235094.a n = A290198 n

end A290198

/-! ## A290198.P5864258587163280589

`floor(2^(n+1-1/a(n-1)))` with `a(0)=1`
-/

namespace A290198.P5864258587163280589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌊(2 : ℝ) ^ ((n + 1 : ℚ) - 1 / (a (n - 1) : ℚ) : ℝ)⌋

end

end A290198.P5864258587163280589

namespace A290198

/-- `floor(2^(n+1-1/a(n-1)))` -/
def P5864258587163280589.Spec : Prop :=
  ∀ n, P5864258587163280589.a n = A290198 n

end A290198

/-! ## A290198.P9423939837513839675

`A095121(n)-(char[2]+char[3])`
-/

namespace A290198.P9423939837513839675
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095121 n - (((if ∃ j, f1 j = n then 1 else 0) + (if ∃ j, f2 j = n then 1 else 0) : ℕ) : ℤ)

end

end A290198.P9423939837513839675

namespace A290198

/-- `A095121(n)-(char[2]+char[3])` -/
def P9423939837513839675.Spec : Prop :=
  ∀ n, P9423939837513839675.a n = A290198 n

end A290198

/-! ## A290198.P6667121910537351259

`A290682(n)-C(n, C(2, n))`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A290198

/-- `A290682(n)-C(n, C(2, n))` -/
def P6667121910537351259.Spec : Prop :=
  ∀ n, P6667121910537351259.a n = A290198 n

theorem P6667121910537351259.correct : P6667121910537351259.Spec := by
  intro n
  simp only [A290198]

end A290198

/-! ## A290198.P18253019258663951123

`xor(∑[2^n], A308628(3*n+4))`
-/

namespace A290198.P18253019258663951123
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) (A308628 (3 * n + 4))

end

end A290198.P18253019258663951123

namespace A290198

/-- `xor(∑[2^n], A308628(3*n+4))` -/
def P18253019258663951123.Spec : Prop :=
  ∀ n, P18253019258663951123.a n = A290198 n

end A290198

/-! ## A290198.P12498205127189029708

`A185114(n)+A091270(n)`
-/

namespace A290198.P12498205127189029708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185114 n + A091270 n

end

end A290198.P12498205127189029708

namespace A290198

/-- `A185114(n)+A091270(n)` -/
def P12498205127189029708.Spec : Prop :=
  ∀ n, P12498205127189029708.a n = A290198 n

end A290198

/-! ## A290198.P3988588470507019547

`or(A026622(n), A174317(n))`
-/

namespace A290198.P3988588470507019547
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A026622 n) (A174317 n)

end

end A290198.P3988588470507019547

namespace A290198

/-- `or(A026622(n), A174317(n))` -/
def P3988588470507019547.Spec : Prop :=
  ∀ n, P3988588470507019547.a n = A290198 n

end A290198

/-! ## A290198.P5208561097184651359

`ceil(A296965(n+1)-n/A063867(n+1))`
-/

namespace A290198.P5208561097184651359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A296965 (n + 1) : ℚ) - (n : ℚ) / (A063867 (n + 1) : ℚ)⌉

end

end A290198.P5208561097184651359

namespace A290198

/-- `ceil(A296965(n+1)-n/A063867(n+1))` -/
def P5208561097184651359.Spec : Prop :=
  ∀ n, P5208561097184651359.a n = A290198 n

end A290198

/-! ## A290198.P2254996498700879287

`A290194(n)+and(A134451(n), A283523(n))`
-/

namespace A290198.P2254996498700879287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290194 n + Int.land (A134451 n) (A283523 n)

end

end A290198.P2254996498700879287

namespace A290198

/-- `A290194(n)+and(A134451(n), A283523(n))` -/
def P2254996498700879287.Spec : Prop :=
  ∀ n, P2254996498700879287.a n = A290198 n

end A290198

/-!
# A290199: Decimal representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 721", based on the 5-celled von Neumann neighborhood.

The programs for A290199, the canonical program `A290199.P940950629369003112` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290199 has offset 0).

The definition of A290199 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 333 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A290199.P15266398267031266389

`1+2*a(n-1)` with `a(0)=1, a(1)=1, a(2)=5, a(3)=11, a(4)=15`
-/

namespace A290199.P15266398267031266389
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 5, 11, 15] fun n a =>
  1 + 2 * a (n - 1)

end

end A290199.P15266398267031266389

namespace A290199

/-- `1+2*a(n-1)` -/
def P15266398267031266389.Spec : Prop :=
  ∀ n, (P15266398267031266389.a n : ℤ) = A290199 n

end A290199

/-! ## A290199.P940950629369003112

`A000225(n)+and(n+1, A011782(n))`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A290199

/-- `A000225(n)+and(n+1, A011782(n))` -/
def P940950629369003112.Spec : Prop :=
  ∀ n, P940950629369003112.a n = A290199 n

theorem P940950629369003112.correct : P940950629369003112.Spec := by
  intro n
  simp only [A290199]

end A290199

/-! ## A290199.P13834489594433098119

`A000918(n)+and(n+1, A011782(n))+1`
-/

namespace A290199.P13834489594433098119
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000918 n + Int.land (n + 1 : ℤ) (A011782 n) + 1

end

end A290199.P13834489594433098119

namespace A290199

/-- `A000918(n)+and(n+1, A011782(n))+1` -/
def P13834489594433098119.Spec : Prop :=
  ∀ n, P13834489594433098119.a n = A290199 n

/-- Found by the tactic `unfold_references`. -/
theorem P13834489594433098119.correct : P13834489594433098119.Spec := by
  intro n
  simp only [A290199, Nat.add_sub_cancel, A290199.P13834489594433098119.a, A290199.P940950629369003112.a, A000225, A000225.P6535533121115206393.a, A000918, A000918.P14329454465793069288.a, A011782, A011782.P7461078519819856082.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A290199

/-! ## A290199.P14220121399688867331

`A000225(n)+and(A011782(n), A052955(n))`
-/

namespace A290199.P14220121399688867331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 n + Int.land (A011782 n) (A052955 n)

end

end A290199.P14220121399688867331

namespace A290199

/-- `A000225(n)+and(A011782(n), A052955(n))` -/
def P14220121399688867331.Spec : Prop :=
  ∀ n, P14220121399688867331.a n = A290199 n

end A290199

/-! ## A290199.P6889288531842985093

`A000225(n)+and(A011782(n), A060546(n))`
-/

namespace A290199.P6889288531842985093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 n + Int.land (A011782 n) (A060546 n)

end

end A290199.P6889288531842985093

namespace A290199

/-- `A000225(n)+and(A011782(n), A060546(n))` -/
def P6889288531842985093.Spec : Prop :=
  ∀ n, P6889288531842985093.a n = A290199 n

end A290199

/-! ## A290199.P1987316466412670181

`A000225(n)+and(A011782(n), A102363(n))`
-/

namespace A290199.P1987316466412670181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 n + Int.land (A011782 n) (A102363 n)

end

end A290199.P1987316466412670181

namespace A290199

/-- `A000225(n)+and(A011782(n), A102363(n))` -/
def P1987316466412670181.Spec : Prop :=
  ∀ n, P1987316466412670181.a n = A290199 n

end A290199

/-! ## A290199.P12114277489098812438

`A000225(n)+and(A011782(n), A128209(n))`
-/

namespace A290199.P12114277489098812438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 n + Int.land (A011782 n) (A128209 n)

end

end A290199.P12114277489098812438

namespace A290199

/-- `A000225(n)+and(A011782(n), A128209(n))` -/
def P12114277489098812438.Spec : Prop :=
  ∀ n, P12114277489098812438.a n = A290199 n

end A290199

/-! ## A290199.P9065711996072953791

`A000225(n)+and(n+1, -A003945(n))`
-/

namespace A290199.P9065711996072953791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 n + Int.land (n + 1 : ℤ) (-A003945 n)

end

end A290199.P9065711996072953791

namespace A290199

/-- `A000225(n)+and(n+1, -A003945(n))` -/
def P9065711996072953791.Spec : Prop :=
  ∀ n, P9065711996072953791.a n = A290199 n

end A290199

/-! ## A290199.P6181561432555018132

`A000225(n)+and(n+1, A129952(n))`
-/

namespace A290199.P6181561432555018132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 n + Int.land (n + 1 : ℤ) (A129952 n)

end

end A290199.P6181561432555018132

namespace A290199

/-- `A000225(n)+and(n+1, A129952(n))` -/
def P6181561432555018132.Spec : Prop :=
  ∀ n, P6181561432555018132.a n = A290199 n

end A290199

/-! ## A290199.P2813058789748117273

`A089633(A340375(∑[5*n])+∑[n])`
-/

namespace A290199.P2813058789748117273
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 * n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089633 (A340375 (∑ j ∈ Finset.range (n + 1), f1 j) + ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)).toNat

end

end A290199.P2813058789748117273

namespace A290199

/-- `A089633(A340375(∑[5*n])+∑[n])` -/
def P2813058789748117273.Spec : Prop :=
  ∀ n, P2813058789748117273.a n = A290199 n

end A290199

