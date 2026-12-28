import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
import Seq.B000.C004
import Seq.B000.C005
import Seq.B000.C006
import Seq.B000.C009
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C012
import Seq.B000.C013
import Seq.B000.C015
import Seq.B000.C016
import Seq.B000.C017
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C026
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C047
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
import Seq.B002.C000
import Seq.B002.C001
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
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C002
import Seq.B006.C001
import Seq.B006.C002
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
import Seq.Opaque.C024
import SequenceMachineLib.Triangle
import Tactics.Generated.keepers_merged_references
import Tactics.Generated.unfold_grind_references
import Tactics.Generated.unfold_ring
import Tactics.Generated.window7_closers_references
import Tactics.generating_function
import Tactics.recursion_induction
import Tactics.unfold_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A367002: a(n) is the smallest prime factor of n*2^n-1.

The programs for A367002, there is no canonical definition to state claims against.
-/

/-! ## A367002.P8613252695962731150

`A094460(A168642(n))`
-/

namespace A367002.P8613252695962731150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094460 (A168642 n).toNat

end

end A367002.P8613252695962731150

/-!
# A367003: a(n) is the largest prime factor of n*2^n-1.

The programs for A367003, the canonical program `A367003.P10899407354706323176` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A367003 has offset 1).

The definition of A367003 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A367003.P10899407354706323176

`A006530(A003261(n+1))`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A367003

/-- `A006530(A003261(n+1))` -/
def P10899407354706323176.Spec : Prop :=
  ∀ n, P10899407354706323176.a n = A367003 (n + 1)

theorem P10899407354706323176.correct : P10899407354706323176.Spec := by
  intro n
  simp only [A367003, Nat.add_sub_cancel]

end A367003

/-! ## A367003.P2221144373966310201

`A006530(∑[(n+2)*2^n]-1)`
-/

namespace A367003.P2221144373966310201
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 2) * 2 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (∑ j ∈ Finset.range (n + 1), f1 j - 1)

end

end A367003.P2221144373966310201

namespace A367003

/-- `A006530(∑[(n+2)*2^n]-1)` -/
def P2221144373966310201.Spec : Prop :=
  ∀ n, P2221144373966310201.a n = A367003 (n + 1)

end A367003

/-! ## A367003.P6222117536687603630

`A002034(A003261(n+1))`
-/

namespace A367003.P6222117536687603630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002034 (A003261 (n + 1)).toNat

end

end A367003.P6222117536687603630

namespace A367003

/-- `A002034(A003261(n+1))` -/
def P6222117536687603630.Spec : Prop :=
  ∀ n, P6222117536687603630.a n = A367003 (n + 1)

end A367003

/-!
# A367005: a(n) is the largest prime factor of n*2^n+1 for n>0, and a(0)=1.

The programs for A367005, the canonical program `A367005.P7593407316265420145` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A367005 has offset 0).

The definition of A367005 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A367005.P7593407316265420145

`A006530(A002064(n))`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A367005

/-- `A006530(A002064(n))` -/
def P7593407316265420145.Spec : Prop :=
  ∀ n, P7593407316265420145.a n = A367005 n

theorem P7593407316265420145.correct : P7593407316265420145.Spec := by
  intro n
  simp only [A367005]

end A367005

/-! ## A367005.P17559345881379586617

`A006530(∏{p}[n*2^n+1, #])`
-/

namespace A367005.P17559345881379586617
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * 2 ^ n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (∏ p ∈ Nat.primeFactors (f1 n), p)

end

end A367005.P17559345881379586617

namespace A367005

/-- `A006530(∏{p}[n*2^n+1, #])` -/
def P17559345881379586617.Spec : Prop :=
  ∀ n, P17559345881379586617.a n = A367005 n

end A367005

/-! ## A367005.P1084902116203502960

`A006530(1+2^n*n)`
-/

namespace A367005.P1084902116203502960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (1 + 2 ^ n * n)

end

end A367005.P1084902116203502960

namespace A367005

/-- `A006530(1+2^n*n)` -/
def P1084902116203502960.Spec : Prop :=
  ∀ n, P1084902116203502960.a n = A367005 n

/-- Found by the tactic `unfold_grind_references`. -/
theorem P1084902116203502960.correct : P1084902116203502960.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A367005] [A367005.P1084902116203502960.a, A367005.P7593407316265420145.a] [A002064, A002064.P16424863031535762998.a, A006530, A006530.P7497384957521200611.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a]

end A367005

/-! ## A367005.P4977962263867427036

`A069902(A134401(n))`
-/

namespace A367005.P4977962263867427036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069902 (A134401 n).toNat

end

end A367005.P4977962263867427036

namespace A367005

/-- `A069902(A134401(n))` -/
def P4977962263867427036.Spec : Prop :=
  ∀ n, P4977962263867427036.a n = A367005 n

end A367005

/-! ## A367005.P2157763563784805912

`A085392(A048495(n+1))`
-/

namespace A367005.P2157763563784805912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085392 (A048495 (n + 1)).toNat

end

end A367005.P2157763563784805912

namespace A367005

/-- `A085392(A048495(n+1))` -/
def P2157763563784805912.Spec : Prop :=
  ∀ n, P2157763563784805912.a n = A367005 n

end A367005

/-!
# A367007: Number of distinct prime factors of n*2^n + 1.

The programs for A367007, there is no canonical definition to state claims against.
-/

/-! ## A367007.P15512317691424944489

`A124765(n*A302029(2*(n+1)))`
-/

namespace A367007.P15512317691424944489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124765 ((n : ℤ) * A302029 (2 * (n + 1))).toNat

end

end A367007.P15512317691424944489

/-! ## A367007.P5809898213613225759

`A103921(A186813(n)*A287628(n))`
-/

namespace A367007.P5809898213613225759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103921 (A186813 n * A287628 n).toNat

end

end A367007.P5809898213613225759

/-! ## A367007.P16363308676684600780

`A319443(A295720(n))`
-/

namespace A367007.P16363308676684600780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319443 (A295720 n).toNat

end

end A367007.P16363308676684600780

/-! ## A367007.P9997481842854569317

`A112758(A320947(n+1))`
-/

namespace A367007.P9997481842854569317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112758 (A320947 (n + 1)).toNat

end

end A367007.P9997481842854569317

/-!
# A367008: Number of prime factors of n*2^n + 1, counted with multiplicity.

The programs for A367008, there is no canonical definition to state claims against.
-/

/-! ## A367008.P10866448598397347640

`∑{e}[A000085(A367009(n)), #]`
-/

namespace A367008.P10866448598397347640
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000085 (A367009 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A367008.P10866448598397347640

/-!
# A367009: Number of divisors of n*2^n + 1.

The programs for A367009, there is no canonical definition to state claims against.
-/

/-! ## A367009.P11016017055441740094

`∏{e}[1+2^n*n, #+1]`
-/

namespace A367009.P11016017055441740094
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + 2 ^ n * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1)

end

end A367009.P11016017055441740094

/-! ## A367009.P11697212114990591020

`∑{d}[1+n*2^n, #%2]`
-/

namespace A367009.P11697212114990591020
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n * 2 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), d % 2

end

end A367009.P11697212114990591020

/-! ## A367009.P528779969069959453

`∑{d}[2^n*n+1, and(1, #)]`
-/

namespace A367009.P528779969069959453
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n * n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), Nat.land 1 d

end

end A367009.P528779969069959453

/-! ## A367009.P10627601984402430078

`∑{d}[1+2^n*n, gcd(n, #)]`
-/

namespace A367009.P10627601984402430078
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + 2 ^ n * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), Nat.gcd n d

end

end A367009.P10627601984402430078

/-! ## A367009.P14801341758638949511

`∑{d}[2^n*n+1, ceil(1/#)]`
-/

namespace A367009.P14801341758638949511
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), ⌈1 / (d : ℚ)⌉

end

end A367009.P14801341758638949511

/-!
# A367010: a(n) is the sum of the divisors of n*2^n + 1.

The programs for A367010, the canonical program `A367010.P5022623583468863854` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A367010 has offset 0).

The definition of A367010 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A367010.P5022623583468863854

`A000203(n*2^n+1)`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A367010

/-- `A000203(n*2^n+1)` -/
def P5022623583468863854.Spec : Prop :=
  ∀ n, P5022623583468863854.a n = A367010 n

theorem P5022623583468863854.correct : P5022623583468863854.Spec := by
  intro n
  simp only [A367010]

end A367010

/-! ## A367010.P1234332380431840809

`∑{d}[1+2^n*n, #]`
-/

namespace A367010.P1234332380431840809
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + 2 ^ n * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), d

end

end A367010.P1234332380431840809

namespace A367010

/-- `∑{d}[1+2^n*n, #]` -/
def P1234332380431840809.Spec : Prop :=
  ∀ n, (P1234332380431840809.a n : ℤ) = A367010 n

/-- Found by the tactic `unfold_references`. -/
theorem P1234332380431840809.correct : P1234332380431840809.Spec := by
  sequence_tactic Tactics.unfold_references [A367010] [A367010.P1234332380431840809.f1, A367010.P1234332380431840809.a, A367010.P5022623583468863854.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a] {features := []}

end A367010

/-! ## A367010.P9575689245212500647

`A008438(A001787(n))`
-/

namespace A367010.P9575689245212500647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008438 (A001787 n).toNat

end

end A367010.P9575689245212500647

namespace A367010

/-- `A008438(A001787(n))` -/
def P9575689245212500647.Spec : Prop :=
  ∀ n, P9575689245212500647.a n = A367010 n

end A367010

/-! ## A367010.P3991043736612929127

`A318876(A048495(n+1))`
-/

namespace A367010.P3991043736612929127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318876 (A048495 (n + 1)).toNat

end

end A367010.P3991043736612929127

namespace A367010

/-- `A318876(A048495(n+1))` -/
def P3991043736612929127.Spec : Prop :=
  ∀ n, P3991043736612929127.a n = A367010 n

end A367010

/-! ## A367010.P14858949174189455021

`A069184(A002064(n))`
-/

namespace A367010.P14858949174189455021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069184 (A002064 n).toNat

end

end A367010.P14858949174189455021

namespace A367010

/-- `A069184(A002064(n))` -/
def P14858949174189455021.Spec : Prop :=
  ∀ n, P14858949174189455021.a n = A367010 n

end A367010

/-!
# A367011: a(n) = Sum_{k=0..n} k! * k^(n-k).

The programs for A367011, the canonical program `A367011.P9773450347159116369` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A367011 has offset 0).

The definition of A367011 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A367011.anchor (n : ℕ) : (A367011 n : ℚ) = ∑ k ∈ Finset.range (n + 1), (Nat.factorial k : ℚ) * (k : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ)` in `Proof.A367.A367011`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A367011.P9773450347159116369

`∑{#}[n, #!*#^(n-#)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A367011

/-- `∑{#}[n, #!*#^(n-#)]` -/
def P9773450347159116369.Spec : Prop :=
  ∀ n, P9773450347159116369.a n = (A367011 n : ℚ)

end A367011

/-! ## A367011.P11044222025731805323

`A233764(A026938(n))`
-/

namespace A367011.P11044222025731805323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233764 (A026938 n).toNat

end

end A367011.P11044222025731805323

namespace A367011

/-- `A233764(A026938(n))` -/
def P11044222025731805323.Spec : Prop :=
  ∀ n, P11044222025731805323.a n = A367011 n

end A367011

/-!
# A367012: a(n) = Sum_{k=0..n} k! * (n-k)^k.

The programs for A367012, the canonical program `A367012.P15531455030175182122` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A367012 has offset 0).

The definition of A367012 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, #!*(n-#)^#]` (program `A367012.P15531455030175182122`, by `A367012.P15531455030175182122.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A367012.P15531455030175182122

`∑{#}[n, #!*(n-#)^#]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A367012

/-- `∑{#}[n, #!*(n-#)^#]` -/
def P15531455030175182122.Spec : Prop :=
  ∀ n, P15531455030175182122.a n = A367012 n

theorem P15531455030175182122.correct : P15531455030175182122.Spec := by
  intro n
  simp only [A367012]

end A367012

/-!
# A367013: Let q be the n-th prime power (A246655), then a(n) = q - Kronecker(-4,q).

The programs for A367013, the canonical program `A367013.P12253066160494337018` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A367013 has offset 1).

The definition of A367013 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1280 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A367013.P12253066160494337018

`A201629(A246655(1+n))`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A367013

/-- `A201629(A246655(1+n))` -/
def P12253066160494337018.Spec : Prop :=
  ∀ n, P12253066160494337018.a n = A367013 (n + 1)

theorem P12253066160494337018.correct : P12253066160494337018.Spec := by
  intro n
  simp only [A367013, Nat.add_sub_cancel]

end A367013

/-! ## A367013.P16940949195234791240

`A246655(n+1)+A163805(A246655(n+1))`
-/

namespace A367013.P16940949195234791240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246655 (n + 1) + A163805 (A246655 (n + 1)).toNat

end

end A367013.P16940949195234791240

namespace A367013

/-- `A246655(n+1)+A163805(A246655(n+1))` -/
def P16940949195234791240.Spec : Prop :=
  ∀ n, P16940949195234791240.a n = A367013 (n + 1)

end A367013

/-!
# A367014: Let q be the n-th prime power (A246655), then a(n) = q^3 + q^2 - q; number of solutions to x*y = z*w in the finite field F_q.

The programs for A367014, the canonical program `A367014.P6786588476739690245` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A367014 has offset 1).

The definition of A367014 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A367014.P6786588476739690245

`A329119(1+n)+A060615(n)+1`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A367014

/-- `A329119(1+n)+A060615(n)+1` -/
def P6786588476739690245.Spec : Prop :=
  ∀ n, P6786588476739690245.a n = A367014 (n + 1)

theorem P6786588476739690245.correct : P6786588476739690245.Spec := by
  intro n
  simp only [A367014, Nat.add_sub_cancel]

end A367014

/-! ## A367014.P3417549461092948412

`A329119(n+1)+A246655(n+1)²`
-/

namespace A367014.P3417549461092948412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329119 (n + 1) + A246655 (n + 1) ^ 2

end

end A367014.P3417549461092948412

namespace A367014

/-- `A329119(n+1)+A246655(n+1)²` -/
def P3417549461092948412.Spec : Prop :=
  ∀ n, P3417549461092948412.a n = A367014 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3417549461092948412.correct : P3417549461092948412.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A367014] [A367014.P3417549461092948412.a, A367014.P6786588476739690245.a] [A060615, A060615.P13306185114690502045.a, A246655, A246655.P2302191067120461210.a, A329119, A329119.P13011440153290457078.a, A000961, A000961.P15008477845107890738.f1, A000961.P15008477845107890738.f2, A000961.P15008477845107890738.a, A007531, A007531.P15538264737483534371.a, A000079, A000079.P10855139691139572931.a, A061345, A061345.P12671314331313567408.f1, A061345.P12671314331313567408.a, A081061, A081061.P11142281922485975947.f1, A081061.P11142281922485975947.a, A374134, A374134.P15663071369572716484.f1, A374134.P15663071369572716484.a]

end A367014

/-! ## A367014.P13357750593286418339

`sqrt(A003841(n+1))+A246655(n+1)²`
-/

namespace A367014.P13357750593286418339
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A003841 (n + 1) : ℝ) + (A246655 (n + 1) ^ 2 : ℝ)

end

end A367014.P13357750593286418339

namespace A367014

/-- `sqrt(A003841(n+1))+A246655(n+1)²` -/
def P13357750593286418339.Spec : Prop :=
  ∀ n, P13357750593286418339.a n = (A367014 (n + 1) : ℝ)

end A367014

/-! ## A367014.P5983600592555186603

`A246655(n+1)²²-A059238(n+1)`
-/

namespace A367014.P5983600592555186603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A246655 (n + 1) ^ 2) ^ 2 - A059238 (n + 1)

end

end A367014.P5983600592555186603

namespace A367014

/-- `A246655(n+1)²²-A059238(n+1)` -/
def P5983600592555186603.Spec : Prop :=
  ∀ n, P5983600592555186603.a n = A367014 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P5983600592555186603.correct : P5983600592555186603.Spec := by
  sequence_tactic Tactics.window7_closers_references [A367014] [A367014.P5983600592555186603.a, A367014.P6786588476739690245.a] [A059238, A059238.P6314019284050348555.a, A060615, A060615.P13306185114690502045.a, A246655, A246655.P2302191067120461210.a, A329119, A329119.P13011440153290457078.a, A000961, A000961.P15008477845107890738.f1, A000961.P15008477845107890738.f2, A000961.P15008477845107890738.a, A007531, A007531.P15538264737483534371.a, A000079, A000079.P10855139691139572931.a, A061345, A061345.P12671314331313567408.f1, A061345.P12671314331313567408.a, A081061, A081061.P11142281922485975947.f1, A081061.P11142281922485975947.a, A374134, A374134.P15663071369572716484.f1, A374134.P15663071369572716484.a]

end A367014

/-! ## A367014.P4015993006998737309

`(A246655(n+1)+A060615(n))*A246655(n+1)`
-/

namespace A367014.P4015993006998737309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A246655 (n + 1) + A060615 n) * A246655 (n + 1)

end

end A367014.P4015993006998737309

namespace A367014

/-- `(A246655(n+1)+A060615(n))*A246655(n+1)` -/
def P4015993006998737309.Spec : Prop :=
  ∀ n, P4015993006998737309.a n = A367014 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P4015993006998737309.correct : P4015993006998737309.Spec := by
  sequence_tactic Tactics.window7_closers_references [A367014] [A367014.P4015993006998737309.a, A367014.P6786588476739690245.a] [A060615, A060615.P13306185114690502045.a, A246655, A246655.P2302191067120461210.a, A329119, A329119.P13011440153290457078.a, A000961, A000961.P15008477845107890738.f1, A000961.P15008477845107890738.f2, A000961.P15008477845107890738.a, A007531, A007531.P15538264737483534371.a, A000079, A000079.P10855139691139572931.a, A061345, A061345.P12671314331313567408.f1, A061345.P12671314331313567408.a, A081061, A081061.P11142281922485975947.f1, A081061.P11142281922485975947.a, A374134, A374134.P15663071369572716484.f1, A374134.P15663071369572716484.a]

end A367014

/-! ## A367014.P2696250396984634386

`A329119(n+1)+Δ[A024918(n+1)]²`
-/

namespace A367014.P2696250396984634386
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024918 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329119 (n + 1) + (f1 (n + 1) - f1 n) ^ 2

end

end A367014.P2696250396984634386

namespace A367014

/-- `A329119(n+1)+Δ[A024918(n+1)]²` -/
def P2696250396984634386.Spec : Prop :=
  ∀ n, P2696250396984634386.a n = A367014 (n + 1)

end A367014

/-! ## A367014.P14976295175320461457

`(A060615(n)+A000961(n+2))*A000961(n+2)`
-/

namespace A367014.P14976295175320461457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A060615 n + A000961 (n + 2)) * A000961 (n + 2)

end

end A367014.P14976295175320461457

namespace A367014

/-- `(A060615(n)+A000961(n+2))*A000961(n+2)` -/
def P14976295175320461457.Spec : Prop :=
  ∀ n, P14976295175320461457.a n = A367014 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P14976295175320461457.correct : P14976295175320461457.Spec := by
  sequence_tactic Tactics.window7_closers_references [A367014] [A367014.P14976295175320461457.a, A367014.P6786588476739690245.a] [A000961, A000961.P15008477845107890738.f1, A000961.P15008477845107890738.f2, A000961.P15008477845107890738.a, A060615, A060615.P13306185114690502045.a, A329119, A329119.P13011440153290457078.a, A000079, A000079.P10855139691139572931.a, A007531, A007531.P15538264737483534371.a, A061345, A061345.P12671314331313567408.f1, A061345.P12671314331313567408.a, A246655, A246655.P2302191067120461210.a, A081061, A081061.P11142281922485975947.f1, A081061.P11142281922485975947.a, A374134, A374134.P15663071369572716484.f1, A374134.P15663071369572716484.a, A073491, A073491.P11977570695969770324.f1, A073491.P11977570695969770324.f2, A073491.P11977570695969770324.a, A340363, A340363.P15438000431600784952.a]

end A367014

/-! ## A367014.P145323206683048498

`A085490(A246655(n+1))`
-/

namespace A367014.P145323206683048498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085490 (A246655 (n + 1)).toNat

end

end A367014.P145323206683048498

namespace A367014

/-- `A085490(A246655(n+1))` -/
def P145323206683048498.Spec : Prop :=
  ∀ n, P145323206683048498.a n = A367014 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P145323206683048498.correct : P145323206683048498.Spec := by
  sequence_tactic Tactics.window7_closers_references [A367014] [A367014.P145323206683048498.a, A367014.P6786588476739690245.a] [A060615, A060615.P13306185114690502045.a, A085490, A085490.P10919642999791457831.a, A246655, A246655.P2302191067120461210.a, A329119, A329119.P13011440153290457078.a, A000961, A000961.P15008477845107890738.f1, A000961.P15008477845107890738.f2, A000961.P15008477845107890738.a, A007531, A007531.P15538264737483534371.a, A000079, A000079.P10855139691139572931.a, A061345, A061345.P12671314331313567408.f1, A061345.P12671314331313567408.a, A081061, A081061.P11142281922485975947.f1, A081061.P11142281922485975947.a, A374134, A374134.P15663071369572716484.f1, A374134.P15663071369572716484.a]

end A367014

/-! ## A367014.P17516769311859265813

`A081437(A181062(n+2))`
-/

namespace A367014.P17516769311859265813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081437 (A181062 (n + 2)).toNat

end

end A367014.P17516769311859265813

namespace A367014

/-- `A081437(A181062(n+2))` -/
def P17516769311859265813.Spec : Prop :=
  ∀ n, P17516769311859265813.a n = A367014 (n + 1)

end A367014

/-!
# A367015: Number of regions formed after n points have been placed in general position on each edge of a triangle (as in A365929).

The programs for A367015, the canonical program `A367015.P1138836504718945194` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A367015 has offset 0).

The definition of A367015 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A367015.P1531343585993484468

`ogf((1-x+18x^2+26x^3+10x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A367015.P1531343585993484468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, 18, 26, 10] [1, -5, 10, -10, 5, -1] n

end

end A367015.P1531343585993484468

namespace A367015

/-- `ogf((1-x+18x^2+26x^3+10x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P1531343585993484468.Spec : Prop :=
  ∀ n, P1531343585993484468.a n = A367015 n

/-- Found by the tactic `generating_function`. -/
theorem P1531343585993484468.correct : P1531343585993484468.Spec := by
  sequence_tactic Tactics.generating_function [A367015] [A367015.P1531343585993484468.a, A367015.P1138836504718945194.a] [] {numerator := [1, -1, 18, 26, 10], denominator := [1, -5, 10, -10, 5, -1], expansion := "program", seeds := 5, shifts := [1, 2, 3, 4, 5], features := []}

end A367015

/-! ## A367015.P17796200513347678177

`3*n²*(n*(3*n-4)+5)/4+1`
-/

namespace A367015.P17796200513347678177
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((3 * n ^ 2 : ℤ) * ((n : ℤ) * ((3 * n : ℤ) - 4) + 5) : ℚ) / 4 + 1

end

end A367015.P17796200513347678177

namespace A367015

/-- `3*n²*(n*(3*n-4)+5)/4+1` -/
def P17796200513347678177.Spec : Prop :=
  ∀ n, P17796200513347678177.a n = (A367015 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P17796200513347678177.correct : P17796200513347678177.Spec := by
  sequence_tactic Tactics.recursion_induction [A367015] [A367015.P17796200513347678177.a, A367015.P1138836504718945194.a] [] {seeds := 5, shifts := [1, 2, 3, 4, 5], recursive := "canonical"}

end A367015

/-! ## A367015.P1138836504718945194

`5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` with `a(0)=1, a(1)=4, a(2)=28, a(3)=136, a(4)=445`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A367015

/-- `5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` -/
def P1138836504718945194.Spec : Prop :=
  ∀ n, P1138836504718945194.a n = A367015 n

theorem P1138836504718945194.correct : P1138836504718945194.Spec := by
  intro n
  simp only [A367015]

end A367015

/-! ## A367015.P3728114616934015166

`∑{#}[2, C(3*n, #)*C(n, #)]`
-/

namespace A367015.P3728114616934015166
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose (3 * n) k * Nat.choose n k

end

end A367015.P3728114616934015166

namespace A367015

/-- `∑{#}[2, C(3*n, #)*C(n, #)]` -/
def P3728114616934015166.Spec : Prop :=
  ∀ n, (P3728114616934015166.a n : ℤ) = A367015 n

end A367015

/-! ## A367015.P2954956233254830607

`A374378(A139276(n))`
-/

namespace A367015.P2954956233254830607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374378 (A139276 n).toNat

end

end A367015.P2954956233254830607

namespace A367015

/-- `A374378(A139276(n))` -/
def P2954956233254830607.Spec : Prop :=
  ∀ n, P2954956233254830607.a n = A367015 n

end A367015

/-!
# A367016: G.f. satisfies A(x) = 1 + x*A(x)^4*(1 - x).

The programs for A367016, the canonical program `A367016.P13970985754106917565` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A367016 has offset 0).

The definition of A367016 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A367016.P13970985754106917565

`∑{#}[n, (-1)^(n-#)*C(#, n-#)*A002293(#)]`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A367016

/-- `∑{#}[n, (-1)^(n-#)*C(#, n-#)*A002293(#)]` -/
def P13970985754106917565.Spec : Prop :=
  ∀ n, P13970985754106917565.a n = (A367016 n : ℚ)

end A367016

/-! ## A367016.P17852265578695931417

`A020913(A161798(n))`
-/

namespace A367016.P17852265578695931417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020913 (A161798 n).toNat

end

end A367016.P17852265578695931417

namespace A367016

/-- `A020913(A161798(n))` -/
def P17852265578695931417.Spec : Prop :=
  ∀ n, P17852265578695931417.a n = A367016 n

end A367016

/-!
# A367017: G.f. satisfies A(x) = 1 + x*A(x)^5*(1 - x).

The programs for A367017, the canonical program `A367017.P1599948391230164342` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A367017 has offset 0).

The definition of A367017 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A367017.P1599948391230164342

`∑{#}[n, (-1)^(n-#)*C(#, n-#)*A002294(#)]`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A367017

/-- `∑{#}[n, (-1)^(n-#)*C(#, n-#)*A002294(#)]` -/
def P1599948391230164342.Spec : Prop :=
  ∀ n, P1599948391230164342.a n = (A367017 n : ℚ)

end A367017

/-! ## A367017.P12989020189336008797

`A301301(floor(A362245(n)/2))`
-/

namespace A367017.P12989020189336008797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A301301 ⌊(A362245 n : ℚ) / 2⌋.toNat

end

end A367017.P12989020189336008797

namespace A367017

/-- `A301301(floor(A362245(n)/2))` -/
def P12989020189336008797.Spec : Prop :=
  ∀ n, P12989020189336008797.a n = A367017 n

end A367017

/-!
# A367018: Composite squarefree k that are not divisible by 6.

The programs for A367018, the canonical program `A367018.P17947161287673502210` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A367018 has offset 1).

The definition of A367018 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8979 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A367018.P17947161287673502210

`filter[A366413(n+1), A097325(#)]`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A367018

/-- `filter[A366413(n+1), A097325(#)]` -/
def P17947161287673502210.Spec : Prop :=
  ∀ n, P17947161287673502210.a n = A367018 (n + 1)

theorem P17947161287673502210.correct : P17947161287673502210.Spec := by
  intro n
  simp only [A367018, Nat.add_sub_cancel]

end A367018

/-! ## A367018.P15409004790171553483

`filter[A120944(1+n), A097325(#)]`
-/

namespace A367018.P15409004790171553483
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120944 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A097325 (f1 j).toNat = 1) n)

end

end A367018.P15409004790171553483

namespace A367018

/-- `filter[A120944(1+n), A097325(#)]` -/
def P15409004790171553483.Spec : Prop :=
  ∀ n, P15409004790171553483.a n = A367018 (n + 1)

end A367018

/-! ## A367018.P15292065073517452861

`filter[A000469(2+n), A097325(#)]`
-/

namespace A367018.P15292065073517452861
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000469 (2 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A097325 (f1 j).toNat = 1) n)

end

end A367018.P15292065073517452861

namespace A367018

/-- `filter[A000469(2+n), A097325(#)]` -/
def P15292065073517452861.Spec : Prop :=
  ∀ n, P15292065073517452861.a n = A367018 (n + 1)

end A367018

/-! ## A367018.P7853573683130724770

`filter[A047253(n+2), A354819(#)]`
-/

namespace A367018.P7853573683130724770
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047253 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354819 (f1 j).toNat = 1) n)

end

end A367018.P7853573683130724770

namespace A367018

/-- `filter[A047253(n+2), A354819(#)]` -/
def P7853573683130724770.Spec : Prop :=
  ∀ n, P7853573683130724770.a n = A367018 (n + 1)

end A367018

/-! ## A367018.P2990134539359335056

`∩[A047253(n+1), A120944(n+1)]`
-/

namespace A367018.P2990134539359335056
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047253 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120944 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A367018.P2990134539359335056

namespace A367018

/-- `∩[A047253(n+1), A120944(n+1)]` -/
def P2990134539359335056.Spec : Prop :=
  ∀ n, (P2990134539359335056.a n : ℤ) = A367018 (n + 1)

end A367018

/-! ## A367018.P10861671379001321841

`∩[A047253(n+1), A366413(n+1)]`
-/

namespace A367018.P10861671379001321841
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047253 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366413 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A367018.P10861671379001321841

namespace A367018

/-- `∩[A047253(n+1), A366413(n+1)]` -/
def P10861671379001321841.Spec : Prop :=
  ∀ n, (P10861671379001321841.a n : ℤ) = A367018 (n + 1)

end A367018

/-! ## A367018.P3429831218940748328

`filter[A398781(n+2), A354819(#)]`
-/

namespace A367018.P3429831218940748328
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398781 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354819 (f1 j).toNat = 1) n)

end

end A367018.P3429831218940748328

namespace A367018

/-- `filter[A398781(n+2), A354819(#)]` -/
def P3429831218940748328.Spec : Prop :=
  ∀ n, P3429831218940748328.a n = A367018 (n + 1)

end A367018

/-! ## A367018.P2855758937822095147

`∩[A120944(n+1), A398781(n+1)]`
-/

namespace A367018.P2855758937822095147
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120944 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398781 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A367018.P2855758937822095147

namespace A367018

/-- `∩[A120944(n+1), A398781(n+1)]` -/
def P2855758937822095147.Spec : Prop :=
  ∀ n, (P2855758937822095147.a n : ℤ) = A367018 (n + 1)

end A367018

/-! ## A367018.P5759833582556836889

`filter[A232741(n+2), A354819(#)]`
-/

namespace A367018.P5759833582556836889
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232741 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354819 (f1 j).toNat = 1) n)

end

end A367018.P5759833582556836889

namespace A367018

/-- `filter[A232741(n+2), A354819(#)]` -/
def P5759833582556836889.Spec : Prop :=
  ∀ n, P5759833582556836889.a n = A367018 (n + 1)

end A367018

/-! ## A367018.P17331584079315499456

`∩[A120944(n+1), A232741(n+1)]`
-/

namespace A367018.P17331584079315499456
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120944 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232741 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A367018.P17331584079315499456

namespace A367018

/-- `∩[A120944(n+1), A232741(n+1)]` -/
def P17331584079315499456.Spec : Prop :=
  ∀ n, (P17331584079315499456.a n : ℤ) = A367018 (n + 1)

end A367018

/-! ## A367018.P309957059270051229

`∩[A232741(n+1), A366413(n+1)]`
-/

namespace A367018.P309957059270051229
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232741 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366413 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A367018.P309957059270051229

namespace A367018

/-- `∩[A232741(n+1), A366413(n+1)]` -/
def P309957059270051229.Spec : Prop :=
  ∀ n, (P309957059270051229.a n : ℤ) = A367018 (n + 1)

end A367018

/-! ## A367018.P7809492798308626052

`∩[A004525(A047263(2*(n+2))), A120944(n+1)]`
-/

namespace A367018.P7809492798308626052
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A047263 (2 * (n + 2))).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120944 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A367018.P7809492798308626052

namespace A367018

/-- `∩[A004525(A047263(2*(n+2))), A120944(n+1)]` -/
def P7809492798308626052.Spec : Prop :=
  ∀ n, (P7809492798308626052.a n : ℤ) = A367018 (n + 1)

end A367018

/-!
# A367020: Largest prime factor of A000058(n) = A007018(n) + 1 (Sylvester's sequence).

The programs for A367020, there is no canonical definition to state claims against.
-/

/-! ## A367020.P9618830982364484526

`A126263(A091336(n+1))`
-/

namespace A367020.P9618830982364484526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126263 (A091336 (n + 1)).toNat

end

end A367020.P9618830982364484526

/-! ## A367020.P16706297893746206610

`A126263(∑[(C(n+1, lcm(2, n+2)/2)/(n+1))!])`
-/

namespace A367020.P16706297893746206610
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (SequenceMachineLib.roundAway ((Nat.choose (n + 1) (SequenceMachineLib.roundAway ((Nat.lcm 2 (n + 2) : ℚ) / 2)).toNat : ℚ) / (n + 1 : ℚ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126263 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A367020.P16706297893746206610

/-!
# A367021: Numbers that can be written as both the sum of two or more consecutive nonprimes and the sum of two or more consecutive primes.

The programs for A367021, there is no canonical definition to state claims against.
-/

/-! ## A367021.P14644234214414500871

`A050936(comp[A175740(n)-A333253(2*(n+2))])`
-/

namespace A367021.P14644234214414500871
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175740 n - A333253 (2 * (n + 2))

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050936 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A367021.P14644234214414500871

/-!
# A367022: Triangle read by rows, T(n, k) = [x^k] p(n), where p(n) = 4^n * hypergeom([1/2, -n - 1, -n], [2, 2], x).

The programs for A367022, the canonical program `A367022.P3554268763725929727` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A367022 has offset 0).

The definition of A367022 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4043 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A367022.P3554268763725929727

`A262616(n)*A367023(n)`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A367022

/-- `A262616(n)*A367023(n)` -/
def P3554268763725929727.Spec : Prop :=
  ∀ n, P3554268763725929727.a n = A367022 n

theorem P3554268763725929727.correct : P3554268763725929727.Spec := by
  intro n
  simp only [A367022]

end A367022

/-!
# A367023: Triangle read by rows, T(n, k) = [x^k] p(n), where p(n) = hypergeom([1/2, -n - 1, -n], [2, 2], 4*x).

The programs for A367023, the canonical program `A367023.P2348328639544061988` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A367023 has offset 0).

The definition of A367023 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A367023.P14473872251328691856

`A001263(C(row(n)+1, 2)+col(n)+1)*C(2*col(n), col(n))/(col(n)+1)`
-/

namespace A367023.P14473872251328691856
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001263 (Nat.choose (SequenceMachineLib.triRow n + 1) 2 + (SequenceMachineLib.triCol n + 1)) * (Nat.choose (2 * SequenceMachineLib.triCol n) (SequenceMachineLib.triCol n) : ℤ) : ℚ) / (SequenceMachineLib.triCol n + 1 : ℚ)

end

end A367023.P14473872251328691856

namespace A367023

/-- `A001263(C(row(n)+1, 2)+col(n)+1)*C(2*col(n), col(n))/(col(n)+1)` -/
def P14473872251328691856.Spec : Prop :=
  ∀ n, P14473872251328691856.a n = (A367023 n : ℚ)

end A367023

/-! ## A367023.P2348328639544061988

`C(row(n), col(n))*C(row(n)+1, col(n))*C(2*col(n), col(n))/(col(n)+1)²`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A367023

/-- `C(row(n), col(n))*C(row(n)+1, col(n))*C(2*col(n), col(n))/(col(n)+1)²` -/
def P2348328639544061988.Spec : Prop :=
  ∀ n, P2348328639544061988.a n = (A367023 n : ℚ)

end A367023

/-! ## A367023.P4764003373597176070

`A000108(col(n))*A001263(n+1)`
-/

namespace A367023.P4764003373597176070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000108 (SequenceMachineLib.triCol n) * A001263 (n + 1)

end

end A367023.P4764003373597176070

namespace A367023

/-- `A000108(col(n))*A001263(n+1)` -/
def P4764003373597176070.Spec : Prop :=
  ∀ n, P4764003373597176070.a n = A367023 n

end A367023

/-! ## A367023.P11303405867879866340

`A000108(A002262(n))*A001263(n+1)`
-/

namespace A367023.P11303405867879866340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000108 (A002262 n).toNat * A001263 (n + 1)

end

end A367023.P11303405867879866340

namespace A367023

/-- `A000108(A002262(n))*A001263(n+1)` -/
def P11303405867879866340.Spec : Prop :=
  ∀ n, P11303405867879866340.a n = A367023 n

end A367023

/-! ## A367023.P5742867029757572195

`ceil(A132787(n+1)/2)*A000108(A002262(n))`
-/

namespace A367023.P5742867029757572195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A132787 (n + 1) : ℚ) / 2⌉ * A000108 (A002262 n).toNat

end

end A367023.P5742867029757572195

namespace A367023

/-- `ceil(A132787(n+1)/2)*A000108(A002262(n))` -/
def P5742867029757572195.Spec : Prop :=
  ∀ n, P5742867029757572195.a n = A367023 n

end A367023

/-! ## A367023.P1064222930023411037

`ceil(A132787(n+1)/2)*A120588(A002260(n+1))`
-/

namespace A367023.P1064222930023411037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A132787 (n + 1) : ℚ) / 2⌉ * A120588 (A002260 (n + 1)).toNat

end

end A367023.P1064222930023411037

namespace A367023

/-- `ceil(A132787(n+1)/2)*A120588(A002260(n+1))` -/
def P1064222930023411037.Spec : Prop :=
  ∀ n, P1064222930023411037.a n = A367023 n

end A367023

/-! ## A367023.P2480082126029924015

`A000108(A002262(n))*A131198(A007401(n+1))`
-/

namespace A367023.P2480082126029924015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000108 (A002262 n).toNat * A131198 (A007401 (n + 1)).toNat

end

end A367023.P2480082126029924015

namespace A367023

/-- `A000108(A002262(n))*A131198(A007401(n+1))` -/
def P2480082126029924015.Spec : Prop :=
  ∀ n, P2480082126029924015.a n = A367023 n

end A367023

/-! ## A367023.P14274858738069560613

`A000108(A002262(n))*A132808(A132119(n+1))`
-/

namespace A367023.P14274858738069560613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000108 (A002262 n).toNat * A132808 (A132119 (n + 1)).toNat

end

end A367023.P14274858738069560613

namespace A367023

/-- `A000108(A002262(n))*A132808(A132119(n+1))` -/
def P14274858738069560613.Spec : Prop :=
  ∀ n, P14274858738069560613.a n = A367023 n

end A367023

/-! ## A367023.P11595253645692465441

`(A132789(n+1)-A014473(n))*A000108(A002262(n))`
-/

namespace A367023.P11595253645692465441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A132789 (n + 1) - A014473 n) * A000108 (A002262 n).toNat

end

end A367023.P11595253645692465441

namespace A367023

/-- `(A132789(n+1)-A014473(n))*A000108(A002262(n))` -/
def P11595253645692465441.Spec : Prop :=
  ∀ n, P11595253645692465441.a n = A367023 n

end A367023

/-! ## A367023.P12860087023391441824

`A133200(n+1)/A238303(n)*A000108(A002262(n))`
-/

namespace A367023.P12860087023391441824
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A133200 (n + 1) : ℚ) / (A238303 n : ℚ) * (A000108 (A002262 n).toNat : ℚ)

end

end A367023.P12860087023391441824

namespace A367023

/-- `A133200(n+1)/A238303(n)*A000108(A002262(n))` -/
def P12860087023391441824.Spec : Prop :=
  ∀ n, P12860087023391441824.a n = (A367023 n : ℚ)

end A367023

/-! ## A367023.P8197615455420244280

`A174124(n)/A154325(n)*A120588(A002260(n+1))`
-/

namespace A367023.P8197615455420244280
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A174124 n : ℚ) / (A154325 n : ℚ) * (A120588 (A002260 (n + 1)).toNat : ℚ)

end

end A367023.P8197615455420244280

namespace A367023

/-- `A174124(n)/A154325(n)*A120588(A002260(n+1))` -/
def P8197615455420244280.Spec : Prop :=
  ∀ n, P8197615455420244280.a n = (A367023 n : ℚ)

end A367023

/-! ## A367023.P541758331490519721

`(A132789(n+1)-A014473(n))*A120588(A002260(n+1))`
-/

namespace A367023.P541758331490519721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A132789 (n + 1) - A014473 n) * A120588 (A002260 (n + 1)).toNat

end

end A367023.P541758331490519721

namespace A367023

/-- `(A132789(n+1)-A014473(n))*A120588(A002260(n+1))` -/
def P541758331490519721.Spec : Prop :=
  ∀ n, P541758331490519721.a n = A367023 n

end A367023

/-! ## A367023.P1465519748105078735

`A050169(n+1)*A161642(n)*A120588(A002260(n+1))`
-/

namespace A367023.P1465519748105078735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050169 (n + 1) * A161642 n * A120588 (A002260 (n + 1)).toNat

end

end A367023.P1465519748105078735

namespace A367023

/-- `A050169(n+1)*A161642(n)*A120588(A002260(n+1))` -/
def P1465519748105078735.Spec : Prop :=
  ∀ n, P1465519748105078735.a n = A367023 n

end A367023

/-! ## A367023.P3549471057968791896

`A367022(n)/A262616(n)`
-/

namespace A367023.P3549471057968791896
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A367022 n : ℚ) / (A262616 n : ℚ)

end

end A367023.P3549471057968791896

namespace A367023

/-- `A367022(n)/A262616(n)` -/
def P3549471057968791896.Spec : Prop :=
  ∀ n, P3549471057968791896.a n = (A367023 n : ℚ)

end A367023

/-!
# A367024: Triangle read by rows, T(n, k) = [x^k] -hypergeom([-1/2, -n, -n], [1, 1], 4*x).

The programs for A367024, the canonical program `A367024.P16098938451136770042` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A367024 has offset 0).

The definition of A367024 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A367024.P16098938451136770042

`C(row(n), col(n))²*C(2*col(n), col(n))/(2*col(n)-1)`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A367024

/-- `C(row(n), col(n))²*C(2*col(n), col(n))/(2*col(n)-1)` -/
def P16098938451136770042.Spec : Prop :=
  ∀ n, P16098938451136770042.a n = (A367024 n : ℚ)

end A367024

/-!
# A367025: Triangle read by rows, T(n, k) = [x^k] p(n), where p(n) = (1 - hypergeom([-1/2, -n - 1, -n - 1], [1, 1], 4*x)) / (2*x).

The programs for A367025, the canonical program `A367025.P11624512386607221950` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A367025 has offset 0).

The definition of A367025 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A367025.P11624512386607221950

`C(row(n)+1, row(n)-col(n))²*C(2*col(n), col(n))/(col(n)+1)`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A367025

/-- `C(row(n)+1, row(n)-col(n))²*C(2*col(n), col(n))/(col(n)+1)` -/
def P11624512386607221950.Spec : Prop :=
  ∀ n, P11624512386607221950.a n = (A367025 n : ℚ)

end A367025

/-! ## A367025.P10146504294939857551

`C(row(n)+1, col(n)+1)²*A000108(col(n))`
-/

namespace A367025.P10146504294939857551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (SequenceMachineLib.triRow n + 1) (SequenceMachineLib.triCol n + 1) ^ 2 : ℤ) * A000108 (SequenceMachineLib.triCol n)

end

end A367025.P10146504294939857551

namespace A367025

/-- `C(row(n)+1, col(n)+1)²*A000108(col(n))` -/
def P10146504294939857551.Spec : Prop :=
  ∀ n, P10146504294939857551.a n = A367025 n

end A367025

/-!
# A367028: G.f. satisfies A(x) = 1 + x*A(x) - x^2*A(x)^3.

The programs for A367028, the canonical program `A367028.P15673738647538374776` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A367028 has offset 0).

The definition of A367028 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A367028.P15673738647538374776

`∑{#}[floor(n/2), (-1)^#*C(n+#, #)*C(n, n-2*#)/(2*#+1)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A367028

/-- `∑{#}[floor(n/2), (-1)^#*C(n+#, #)*C(n, n-2*#)/(2*#+1)]` -/
def P15673738647538374776.Spec : Prop :=
  ∀ n, P15673738647538374776.a n = (A367028 n : ℚ)

end A367028

/-!
# A367030: G.f. satisfies A(x) = 1 + x*A(x) - x^2*A(x)^5.

The programs for A367030, there is no canonical definition to state claims against.
-/

/-! ## A367030.P1989741174728107382

`A010892(A371142(n))*A364588(n)`
-/

namespace A367030.P1989741174728107382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010892 (A371142 n).toNat * A364588 n

end

end A367030.P1989741174728107382

/-!
# A367031: G.f. satisfies A(x) = 1 + x*A(x)^2 - x^2*A(x)^4.

The programs for A367031, there is no canonical definition to state claims against.
-/

/-! ## A367031.P10494501205770383637

`A084610(A001107(n+1))/(2*n+1)`
-/

namespace A367031.P10494501205770383637
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A084610 (A001107 (n + 1)).toNat : ℚ) / (2 * n + 1 : ℚ)

end

end A367031.P10494501205770383637

/-!
# A367033: Von Neumann ordinals in bracket notation encoded by binary bits: '{' -> 0, '}'-> 1.

The programs for A367033, there is no canonical definition to state claims against.
-/

/-! ## A367033.P258403771831760766

`∏[A000215(n)]-A092124(n)`
-/

namespace A367033.P258403771831760766
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000215 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j - A092124 n

end

end A367033.P258403771831760766

/-! ## A367033.P9493305464283861298

`A126646(A126646(n))-A092124(n)`
-/

namespace A367033.P9493305464283861298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126646 (A126646 n).toNat - A092124 n

end

end A367033.P9493305464283861298

/-!
# A367034: a(n) is the smallest odd number k > 1 for which the Jacobi symbol (n / k) >= 0.

The programs for A367034, there is no canonical definition to state claims against.
-/

/-! ## A367034.P1321110867414821424

`A060775(9*A366973(n))`
-/

namespace A367034.P1321110867414821424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060775 (9 * A366973 n).toNat

end

end A367034.P1321110867414821424

/-!
# A367035: Numbers k such that the greatest prime less than 2*k is less than twice the greatest prime less than k.

The programs for A367035, there is no canonical definition to state claims against.
-/

/-! ## A367035.P18325149240629989835

`lt[1, A197943(A035032(2*n+1))]`
-/

namespace A367035.P18325149240629989835
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A197943 (A035032 (2 * n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A367035.P18325149240629989835

/-! ## A367035.P12891520099832384803

`lt[A144396(n+1), A000203(A035032(2*n+1))]`
-/

namespace A367035.P12891520099832384803
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144396 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A035032 (2 * n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A367035.P12891520099832384803

/-! ## A367035.P6818623012473270705

`lt[A212831(A035032(2*n+1)), A036537(n+1)]`
-/

namespace A367035.P6818623012473270705
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212831 (A035032 (2 * n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036537 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A367035.P6818623012473270705

/-! ## A367035.P13158216137712782002

`lt[A212831(A035032(2*n+1)), A052382(n+1)]`
-/

namespace A367035.P13158216137712782002
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212831 (A035032 (2 * n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052382 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A367035.P13158216137712782002

/-! ## A367035.P10597642210554741316

`lt[A141310(2*n), A000203(A035032(2*n+1))]`
-/

namespace A367035.P10597642210554741316
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141310 (2 * n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A035032 (2 * n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A367035.P10597642210554741316

/-! ## A367035.P6750957480158449505

`lt[A007456(n+4), A141310(A035032(2*n+1))]`
-/

namespace A367035.P6750957480158449505
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007456 (n + 4)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141310 (A035032 (2 * n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A367035.P6750957480158449505

/-! ## A367035.P7113360037900929619

`lt[A000720(3*n+5), A141310(A035032(2*n+1))]`
-/

namespace A367035.P7113360037900929619
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (3 * n + 5)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141310 (A035032 (2 * n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A367035.P7113360037900929619

/-! ## A367035.P15637767697667509138

`lt[A326062(A035031(2*n+1))²-n, A350074(n+1)]`
-/

namespace A367035.P15637767697667509138
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326062 (A035031 (2 * n + 1)).toNat ^ 2 - (n : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350074 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A367035.P15637767697667509138

/-!
# A367037: Numbers k such that k^3*2^k - 1 is a prime.

The programs for A367037, there is no canonical definition to state claims against.
-/

/-! ## A367037.P8723257302611065570

`A270929(A001333(n))+A078307(n+1)`
-/

namespace A367037.P8723257302611065570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270929 (A001333 n).toNat + A078307 (n + 1)

end

end A367037.P8723257302611065570

/-!
# A367039: a(1) = 0, a(2) = 1; thereafter a(n) is the largest index < n not equal to i +- a(i) for any i = 1..n-1.

The programs for A367039, there is no canonical definition to state claims against.
-/

/-! ## A367039.P8951897016818413070

`and(n, n-A123679(n+1))`
-/

namespace A367039.P8951897016818413070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n : ℤ) ((n : ℤ) - A123679 (n + 1))

end

end A367039.P8951897016818413070

/-! ## A367039.P16020035736276251720

`n-A123679(A028310(n)+1)`
-/

namespace A367039.P16020035736276251720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A123679 (A028310 n + 1).toNat

end

end A367039.P16020035736276251720

/-! ## A367039.P17303597704175498297

`xor(A028310(n), A123679(n+1))`
-/

namespace A367039.P17303597704175498297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A028310 n) (A123679 (n + 1))

end

end A367039.P17303597704175498297

/-! ## A367039.P13696245336860018938

`A000007(n)-A123679(n+1)+n`
-/

namespace A367039.P13696245336860018938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n - A123679 (n + 1) + (n : ℤ)

end

end A367039.P13696245336860018938

/-! ## A367039.P15904742728590534144

`(n-A123679(n+1))*A057427(n)`
-/

namespace A367039.P15904742728590534144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - A123679 (n + 1)) * A057427 n

end

end A367039.P15904742728590534144

/-! ## A367039.P11987393023575990073

`(n-A123679(n+1))%A160664(n)`
-/

namespace A367039.P11987393023575990073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((n : ℤ) - A123679 (n + 1)) (A160664 n)

end

end A367039.P11987393023575990073

/-! ## A367039.P5829685505381271330

`A063524(n+1)-A123679(n+1)+n`
-/

namespace A367039.P5829685505381271330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063524 (n + 1) - A123679 (n + 1) + (n : ℤ)

end

end A367039.P5829685505381271330

/-! ## A367039.P934079393049459958

`(A123088(n+1)-1)%(n+1)`
-/

namespace A367039.P934079393049459958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A123088 (n + 1) - 1) (n + 1 : ℤ)

end

end A367039.P934079393049459958

/-! ## A367039.P10530581534043034710

`A123088(n+1)-A065475(n+1)`
-/

namespace A367039.P10530581534043034710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123088 (n + 1) - A065475 (n + 1)

end

end A367039.P10530581534043034710

/-!
# A367040: G.f. satisfies A(x) = 1 + x^2 + x*A(x)^3.

The programs for A367040, there is no canonical definition to state claims against.
-/

/-! ## A367040.P12041213171920194995

`A251630(A007463(n))`
-/

namespace A367040.P12041213171920194995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A251630 (A007463 n).toNat

end

end A367040.P12041213171920194995

/-! ## A367040.P15737520229923032699

`A364385(A263779(n))`
-/

namespace A367040.P15737520229923032699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364385 (A263779 n).toNat

end

end A367040.P15737520229923032699

/-!
# A367041: G.f. satisfies A(x) = 1 + x^2 + x*A(x)^4.

The programs for A367041, there is no canonical definition to state claims against.
-/

/-! ## A367041.P18392896316853873383

`A127763(A304979(n)-n)`
-/

namespace A367041.P18392896316853873383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127763 (A304979 n - (n : ℤ)).toNat

end

end A367041.P18392896316853873383

/-! ## A367041.P2654382153592594719

`A215524(n)+A054899(A073513(n+1))`
-/

namespace A367041.P2654382153592594719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215524 n + A054899 (A073513 (n + 1)).toNat

end

end A367041.P2654382153592594719

/-!
# A367042: G.f. satisfies A(x) = 1 + x^3 + x*A(x)^2.

The programs for A367042, there is no canonical definition to state claims against.
-/

/-! ## A367042.P443109711233182129

`∑[A289494(A150084(n))]-n`
-/

namespace A367042.P443109711233182129
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289494 (A150084 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A367042.P443109711233182129

/-! ## A367042.P13786291133621175521

`A226190(A135336(n+1))-log2(A309861(n))`
-/

namespace A367042.P13786291133621175521
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A226190 (A135336 (n + 1)).toNat : ℝ) - Real.logb 2 (A309861 n : ℝ)

end

end A367042.P13786291133621175521

/-! ## A367042.P16429761030698228940

`A214843(n+1)-A000122(A128154(n+1))`
-/

namespace A367042.P16429761030698228940
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214843 (n + 1) - A000122 (A128154 (n + 1)).toNat

end

end A367042.P16429761030698228940

/-! ## A367042.P4355389867957209606

`A291189(n+1)-A219098(A082939(n+1))`
-/

namespace A367042.P4355389867957209606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291189 (n + 1) - A219098 (A082939 (n + 1)).toNat

end

end A367042.P4355389867957209606

/-!
# A367043: G.f. satisfies A(x) = 1 + x^3 + x*A(x)^4.

The programs for A367043, there is no canonical definition to state claims against.
-/

/-! ## A367043.P9419421434232199327

`A085268(lcm(2, A054993(n)))`
-/

namespace A367043.P9419421434232199327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085268 (Int.lcm 2 (A054993 n) + 32)

end

end A367043.P9419421434232199327

/-! ## A367043.P9385321278309693973

`A235919(A002110(n))+A002293(n)`
-/

namespace A367043.P9385321278309693973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235919 (A002110 n).toNat + A002293 n

end

end A367043.P9385321278309693973

/-!
# A367044: G.f. satisfies A(x) = 1 - x^2 + x*A(x)^3.

The programs for A367044, there is no canonical definition to state claims against.
-/

/-! ## A367044.P5789035833015553880

`A349456(A051223(n+4))+A268039(n+1)`
-/

namespace A367044.P5789035833015553880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349456 (A051223 (n + 4)).toNat + A268039 (n + 1)

end

end A367044.P5789035833015553880

/-!
# A367045: G.f. satisfies A(x) = 1 - x^2 + x*A(x)^4.

The programs for A367045, there is no canonical definition to state claims against.
-/

/-! ## A367045.P17667966329393348478

`A002264(A004187(n))+A000930(n)`
-/

namespace A367045.P17667966329393348478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002264 (A004187 n).toNat + A000930 n

end

end A367045.P17667966329393348478

/-!
# A367046: G.f. satisfies A(x) = 1 - x^3 + x*A(x)^3.

The programs for A367046, there is no canonical definition to state claims against.
-/

/-! ## A367046.P12679109195911002603

`A292927(n+1)+A054908(A000598(n))`
-/

namespace A367046.P12679109195911002603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292927 (n + 1) + A054908 (A000598 n).toNat

end

end A367046.P12679109195911002603

/-! ## A367046.P1526602293350756619

`A292927(n+1)+A165655(A000389(n))`
-/

namespace A367046.P1526602293350756619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292927 (n + 1) + A165655 (A000389 n).toNat

end

end A367046.P1526602293350756619

/-! ## A367046.P12931117808263143753

`A292927(n+1)+A083890(A400750(n))`
-/

namespace A367046.P12931117808263143753
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292927 (n + 1) + A083890 (A400750 n).toNat

end

end A367046.P12931117808263143753

/-!
# A367047: G.f. satisfies A(x) = 1 - x^3 + x*A(x)^4.

The programs for A367047, there is no canonical definition to state claims against.
-/

/-! ## A367047.P1420606623049171677

`A292928(n+1)+A037912(A007297(n+1))`
-/

namespace A367047.P1420606623049171677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292928 (n + 1) + A037912 (A007297 (n + 1)).toNat

end

end A367047.P1420606623049171677

/-!
# A367048: G.f. satisfies A(x) = 1 + x*A(x)^4 + x^2*A(x).

The programs for A367048, there is no canonical definition to state claims against.
-/

/-! ## A367048.P698762619843619922

`A330560(A141371(n+1))+A303925(n)`
-/

namespace A367048.P698762619843619922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330560 (A141371 (n + 1)).toNat + A303925 n

end

end A367048.P698762619843619922

/-! ## A367048.P8242176831386006845

`A020126(n+3)-A062756(A056756(2*(n+1)))`
-/

namespace A367048.P8242176831386006845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020126 (n + 3) - A062756 (A056756 (2 * (n + 1))).toNat

end

end A367048.P8242176831386006845

/-!
# A367049: G.f. satisfies A(x) = 1 + x*A(x)^4 + x^2*A(x)^2.

The programs for A367049, there is no canonical definition to state claims against.
-/

/-! ## A367049.P11385078055639539238

`A028310(round((∑[A369111(n+1)]+1)/17))`
-/

namespace A367049.P11385078055639539238
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369111 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (SequenceMachineLib.roundAway (((∑ j ∈ Finset.range (n + 1), f1 j + 1 : ℤ) : ℚ) / 17)).toNat

end

end A367049.P11385078055639539238

/-! ## A367049.P16385614660878571686

`A070321(A367240(n))-A139748(n)`
-/

namespace A367049.P16385614660878571686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070321 (A367240 n).toNat - A139748 n

end

end A367049.P16385614660878571686

/-!
# A367050: G.f. satisfies A(x) = 1 + x*A(x)^4 + x^2*A(x)^3.

The programs for A367050, there is no canonical definition to state claims against.
-/

/-! ## A367050.P13726283270768576939

`floor((row(A001399(A003287(n+1)))+1)/2)`
-/

namespace A367050.P13726283270768576939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(SequenceMachineLib.triRow (A001399 (A003287 (n + 1)).toNat).toNat + 1 : ℚ) / 2⌋

end

end A367050.P13726283270768576939

/-!
# A367054: Number of iterations until a repeating cycle begins in rule 161 cellular automaton in a cyclic universe of circumference n starting with one cell on.

The programs for A367054, there is no canonical definition to state claims against.
-/

/-! ## A367054.P14321426065866592853

`A052928(gcd(round(n/2)+1, A011782(n)))`
-/

namespace A367054.P14321426065866592853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052928 (Int.gcd (SequenceMachineLib.roundAway ((n : ℚ) / 2) + 1) (A011782 n))

end

end A367054.P14321426065866592853

/-! ## A367054.P14970952767984821487

`A065176(gcd(A000217(n+2), A011782(n)))`
-/

namespace A367054.P14970952767984821487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065176 (Int.gcd (A000217 (n + 2)) (A011782 n))

end

end A367054.P14970952767984821487

/-! ## A367054.P4787199744925140121

`A004524(gcd(A055112(n+2), A062383(n)))`
-/

namespace A367054.P4787199744925140121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004524 (Int.gcd (A055112 (n + 2)) (A062383 n))

end

end A367054.P4787199744925140121

/-! ## A367054.P11295746535638411246

`and(A104594(A010078(n+1)), A104594(n+4))`
-/

namespace A367054.P11295746535638411246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A104594 (A010078 (n + 1)).toNat) (A104594 (n + 4))

end

end A367054.P11295746535638411246

/-!
# A367055: Triangle read by rows: T(n, k) = A000120(n) + A000120(k), 0 <= k <= n.

The programs for A367055, the canonical program `A367055.P14392645356822177858` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A367055 has offset 0).

The definition of A367055 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000120(col(n))+A000120(row(n))` (program `A367055.P14392645356822177858`, by `A367055.P14392645356822177858.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A367055.P14392645356822177858

`A000120(col(n))+A000120(row(n))`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A367055

/-- `A000120(col(n))+A000120(row(n))` -/
def P14392645356822177858.Spec : Prop :=
  ∀ n, P14392645356822177858.a n = A367055 n

theorem P14392645356822177858.correct : P14392645356822177858.Spec := by
  intro n
  simp only [A367055]

end A367055

/-! ## A367055.P6589287398514763403

`A000120(row(n))+A000120(col(n))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A367055.P6589287398514763403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (SequenceMachineLib.triRow n) + A000120 (SequenceMachineLib.triCol n)

end

end A367055.P6589287398514763403

namespace A367055

/-- `A000120(row(n))+A000120(col(n))` -/
def P6589287398514763403.Spec : Prop :=
  ∀ n, P6589287398514763403.a n = A367055 n

/-- Found by the tactic `unfold_ring`. -/
theorem P6589287398514763403.correct : P6589287398514763403.Spec := by
  sequence_tactic Tactics.unfold_ring [A367055] [A367055.P6589287398514763403.a, A367055.P14392645356822177858.a] []

end A367055

/-! ## A367055.P714048659223113584

`A000120(A002262(n))+A000120(A003056(n))`
-/

namespace A367055.P714048659223113584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A002262 n).toNat + A000120 (A003056 n).toNat

end

end A367055.P714048659223113584

namespace A367055

/-- `A000120(A002262(n))+A000120(A003056(n))` -/
def P714048659223113584.Spec : Prop :=
  ∀ n, P714048659223113584.a n = A367055 n

end A367055

/-! ## A367055.P4346916224698658190

`A000120(A341521(n))`
-/

namespace A367055.P4346916224698658190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A341521 n).toNat

end

end A367055.P4346916224698658190

namespace A367055

/-- `A000120(A341521(n))` -/
def P4346916224698658190.Spec : Prop :=
  ∀ n, P4346916224698658190.a n = A367055 n

end A367055

/-! ## A367055.P188181308645728374

`A365618(A245300(n))`
-/

namespace A367055.P188181308645728374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365618 (A245300 n).toNat

end

end A367055.P188181308645728374

namespace A367055

/-- `A365618(A245300(n))` -/
def P188181308645728374.Spec : Prop :=
  ∀ n, P188181308645728374.a n = A367055 n

end A367055

/-!
# A367056: G.f. satisfies A(x) = 1 + x*A(x)^2 + x^3*A(x).

The programs for A367056, there is no canonical definition to state claims against.
-/

/-! ## A367056.P4371452703251485137

`A070564(A294822(n+1))`
-/

namespace A367056.P4371452703251485137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070564 (A294822 (n + 1)).toNat

end

end A367056.P4371452703251485137

/-! ## A367056.P14089601512894771677

`A226762(∑[4*a(n-1)-a(n-3)])` with `a(0)=2, a(1)=1, a(2)=4, a(3)=16`
-/

namespace A367056.P14089601512894771677
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, 1, 4, 16] fun n f1 =>
  4 * f1 (n - 1) - f1 (n - 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226762 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A367056.P14089601512894771677

/-! ## A367056.P1475957265465068764

`A001462(A162326(n))`
-/

namespace A367056.P1475957265465068764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001462 (A162326 n).toNat

end

end A367056.P1475957265465068764

/-!
# A367057: G.f. satisfies A(x) = 1 + x*A(x)^3 + x^3*A(x).

The programs for A367057, there is no canonical definition to state claims against.
-/

/-! ## A367057.P9733990191432403618

`A202592(n)+A085269(A006013(n))`
-/

namespace A367057.P9733990191432403618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202592 n + A085269 (A006013 n).toNat

end

end A367057.P9733990191432403618

/-! ## A367057.P18411462041355158672

`A379159(n)+A011731(A010036(n))`
-/

namespace A367057.P18411462041355158672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379159 n + A011731 (A010036 n).toNat

end

end A367057.P18411462041355158672

/-! ## A367057.P1731387690991036930

`A379159(n)+A044940(A007289(n))`
-/

namespace A367057.P1731387690991036930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379159 n + A044940 (A007289 n).toNat

end

end A367057.P1731387690991036930

/-!
# A367058: G.f. satisfies A(x) = 1 + x*A(x)^3 + x^3*A(x)^2.

The programs for A367058, there is no canonical definition to state claims against.
-/

/-! ## A367058.P9647933909704972488

`A357151(n)+A343956(A022097(n))`
-/

namespace A367058.P9647933909704972488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357151 n + A343956 (A022097 n).toNat

end

end A367058.P9647933909704972488

/-! ## A367058.P17387457734441764865

`A285879(A391123(n)-A352361(n))`
-/

namespace A367058.P17387457734441764865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285879 (A391123 n - A352361 n).toNat

end

end A367058.P17387457734441764865

/-!
# A367059: G.f. satisfies A(x) = 1 + x*A(x)^3 + x^3*A(x)^3.

The programs for A367059, there is no canonical definition to state claims against.
-/

/-! ## A367059.P9612187433929396356

`A398835(n!)`
-/

namespace A367059.P9612187433929396356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398835 (Nat.factorial n)

end

end A367059.P9612187433929396356

/-! ## A367059.P11043667307864426423

`A372313(A201970(n))`
-/

namespace A367059.P11043667307864426423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372313 (A201970 n).toNat

end

end A367059.P11043667307864426423

/-!
# A367060: G.f. satisfies A(x) = 1 + x*A(x)^3 + x^3*A(x)^4.

The programs for A367060, there is no canonical definition to state claims against.
-/

/-! ## A367060.P15827448311561005647

`A350478(n+1)-A363127(A129271(n))`
-/

namespace A367060.P15827448311561005647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350478 (n + 1) - A363127 (A129271 n).toNat

end

end A367060.P15827448311561005647

/-!
# A367061: G.f. satisfies A(x) = 1 + x*A(x)^3 + x^3*A(x)^5.

The programs for A367061, there is no canonical definition to state claims against.
-/

/-! ## A367061.P16883262331087443275

`A193112(n)+A083896(A000302(n))`
-/

namespace A367061.P16883262331087443275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193112 n + A083896 (A000302 n).toNat

end

end A367061.P16883262331087443275

/-! ## A367061.P4232674045987646564

`A193112(n)+A085604(A007840(n))`
-/

namespace A367061.P4232674045987646564
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193112 n + A085604 (A007840 n).toNat

end

end A367061.P4232674045987646564

/-!
# A367062: G.f. satisfies A(x) = 1 + x*A(x)^3 + x^3*A(x)^6.

The programs for A367062, there is no canonical definition to state claims against.
-/

/-! ## A367062.P12862953121420937963

`A181440(A364474(n))-a(n-1)` with `a(0)=1`
-/

namespace A367062.P12862953121420937963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A181440 (A364474 n).toNat - a (n - 1)

end

end A367062.P12862953121420937963

/-! ## A367062.P13728784892193595454

`A366701(A366732(n)+A303731(n))`
-/

namespace A367062.P13728784892193595454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366701 (A366732 n + A303731 n).toNat

end

end A367062.P13728784892193595454

/-!
# A367065: a(1)=2, thereafter a(n) is the least positive integer not yet in the sequence such that Sum_{i=1..n} a(i) == 2 (mod n+2).

The programs for A367065, the canonical program `A367065.P16982585446145883053` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A367065 has offset 1).

The definition of A367065 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3840 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A367065.P16982585446145883053

`A340510(2+n)-1`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A367065

/-- `A340510(2+n)-1` -/
def P16982585446145883053.Spec : Prop :=
  ∀ n, P16982585446145883053.a n = A367065 (n + 1)

theorem P16982585446145883053.correct : P16982585446145883053.Spec := by
  intro n
  simp only [A367065, Nat.add_sub_cancel]

end A367065

/-! ## A367065.P13551072944921721343

`A023443(A340510(n+2))`
-/

namespace A367065.P13551072944921721343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A340510 (n + 2)).toNat

end

end A367065.P13551072944921721343

namespace A367065

/-- `A023443(A340510(n+2))` -/
def P13551072944921721343.Spec : Prop :=
  ∀ n, P13551072944921721343.a n = A367065 (n + 1)

end A367065

/-!
# A367066: a(n) = ((Sum_{i=1..n} A367065(i))-2)/(n+2).

The programs for A367066, the canonical program `A367066.P2847103124025591710` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A367066 has offset 1).

The definition of A367066 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4323 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A367066.P5899464156533491894

`floor(cot(ϕ/(n+3)))-1`
-/

namespace A367066.P5899464156533491894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.cot (Real.goldenRatio / (n + 3 : ℝ))⌋ - 1

end

end A367066.P5899464156533491894

namespace A367066

/-- `floor(cot(ϕ/(n+3)))-1` -/
def P5899464156533491894.Spec : Prop :=
  ∀ n, P5899464156533491894.a n = A367066 (n + 1)

end A367066

/-! ## A367066.P12631404519443085397

`ceil(cot(ϕ/(n+3)))-2`
-/

namespace A367066.P12631404519443085397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.cot (Real.goldenRatio / (n + 3 : ℝ))⌉ - 2

end

end A367066.P12631404519443085397

namespace A367066

/-- `ceil(cot(ϕ/(n+3)))-2` -/
def P12631404519443085397.Spec : Prop :=
  ∀ n, P12631404519443085397.a n = A367066 (n + 1)

end A367066

/-! ## A367066.P17745840098410512714

`floor((n+2)/(acot(n)+ϕ))`
-/

namespace A367066.P17745840098410512714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 2 : ℝ) / (SequenceMachineLib.acot (n : ℝ) + Real.goldenRatio)⌋

end

end A367066.P17745840098410512714

namespace A367066

/-- `floor((n+2)/(acot(n)+ϕ))` -/
def P17745840098410512714.Spec : Prop :=
  ∀ n, P17745840098410512714.a n = A367066 (n + 1)

end A367066

/-! ## A367066.P2847103124025591710

`A005379(n+2)-1`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A367066

/-- `A005379(n+2)-1` -/
def P2847103124025591710.Spec : Prop :=
  ∀ n, P2847103124025591710.a n = A367066 (n + 1)

theorem P2847103124025591710.correct : P2847103124025591710.Spec := by
  intro n
  simp only [A367066, Nat.add_sub_cancel]

end A367066

/-! ## A367066.P10366112748541553931

`∑[A131309(n+1)]-1`
-/

namespace A367066.P10366112748541553931
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131309 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A367066.P10366112748541553931

namespace A367066

/-- `∑[A131309(n+1)]-1` -/
def P10366112748541553931.Spec : Prop :=
  ∀ n, P10366112748541553931.a n = A367066 (n + 1)

end A367066

/-! ## A367066.P13932800083188734837

`n+1-A005378(A005206(n+1))`
-/

namespace A367066.P13932800083188734837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A005378 (A005206 (n + 1)).toNat

end

end A367066.P13932800083188734837

namespace A367066

/-- `n+1-A005378(A005206(n+1))` -/
def P13932800083188734837.Spec : Prop :=
  ∀ n, P13932800083188734837.a n = A367066 (n + 1)

end A367066

/-! ## A367066.P10219177971384941108

`A005843(n+1)-A305847(n+2)`
-/

namespace A367066.P10219177971384941108
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (n + 1) - A305847 (n + 2)

end

end A367066.P10219177971384941108

namespace A367066

/-- `A005843(n+1)-A305847(n+2)` -/
def P10219177971384941108.Spec : Prop :=
  ∀ n, P10219177971384941108.a n = A367066 (n + 1)

end A367066

/-! ## A367066.P12376545808953739833

`A367065(n+1)%(n+2)`
-/

namespace A367066.P12376545808953739833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A367065 (n + 1)) (n + 2 : ℤ)

end

end A367066.P12376545808953739833

namespace A367066

/-- `A367065(n+1)%(n+2)` -/
def P12376545808953739833.Spec : Prop :=
  ∀ n, P12376545808953739833.a n = A367066 (n + 1)

end A367066

/-! ## A367066.P5206941189516104166

`A305849(n+2)%(n+3)`
-/

namespace A367066.P5206941189516104166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A305849 (n + 2)) (n + 3 : ℤ)

end

end A367066.P5206941189516104166

namespace A367066

/-- `A305849(n+2)%(n+3)` -/
def P5206941189516104166.Spec : Prop :=
  ∀ n, P5206941189516104166.a n = A367066 (n + 1)

end A367066

/-! ## A367066.P8764904292715133461

`A339765(A305849(n+2))`
-/

namespace A367066.P8764904292715133461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339765 (A305849 (n + 2)).toNat

end

end A367066.P8764904292715133461

namespace A367066

/-- `A339765(A305849(n+2))` -/
def P8764904292715133461.Spec : Prop :=
  ∀ n, P8764904292715133461.a n = A367066 (n + 1)

end A367066

/-!
# A367067: a(1)=3, thereafter a(n) is the least positive integer not yet in the sequence such that Sum_{i=1..n} a(i) == 3 (mod n+3).

The programs for A367067, the canonical program `A367067.P7368180572135089265` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A367067 has offset 1).

The definition of A367067 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3919 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A367067.P7368180572135089265

`Δ[(n+3)*(floor((n+3)/ϕ)-2)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A367067

/-- `Δ[(n+3)*(floor((n+3)/ϕ)-2)]` -/
def P7368180572135089265.Spec : Prop :=
  ∀ n, P7368180572135089265.a n = A367067 (n + 1)

theorem P7368180572135089265.correct : P7368180572135089265.Spec := by
  intro n
  simp only [A367067, Nat.add_sub_cancel]

end A367067

/-! ## A367067.P17121680491831644531

`A002251(3+n)-2`
-/

namespace A367067.P17121680491831644531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002251 (3 + n) - 2

end

end A367067.P17121680491831644531

namespace A367067

/-- `A002251(3+n)-2` -/
def P17121680491831644531.Spec : Prop :=
  ∀ n, P17121680491831644531.a n = A367067 (n + 1)

end A367067

/-! ## A367067.P15601057699005332648

`A073929(n+3)-2`
-/

namespace A367067.P15601057699005332648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073929 (n + 3) - 2

end

end A367067.P15601057699005332648

namespace A367067

/-- `A073929(n+3)-2` -/
def P15601057699005332648.Spec : Prop :=
  ∀ n, P15601057699005332648.a n = A367067 (n + 1)

end A367067

/-! ## A367067.P15492621274995164655

`A019444(n+4)-3`
-/

namespace A367067.P15492621274995164655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019444 (n + 4) - 3

end

end A367067.P15492621274995164655

namespace A367067

/-- `A019444(n+4)-3` -/
def P15492621274995164655.Spec : Prop :=
  ∀ n, P15492621274995164655.a n = A367067 (n + 1)

end A367067

/-! ## A367067.P17806828558835295601

`Δ[A293688(n+2)]-2`
-/

namespace A367067.P17806828558835295601
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293688 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 2

end

end A367067.P17806828558835295601

namespace A367067

/-- `Δ[A293688(n+2)]-2` -/
def P17806828558835295601.Spec : Prop :=
  ∀ n, P17806828558835295601.a n = A367067 (n + 1)

end A367067

/-! ## A367067.P3493783198539566522

`A026352(A026273(A026272(n+1)))-n`
-/

namespace A367067.P3493783198539566522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026352 (A026273 (A026272 (n + 1)).toNat).toNat - (n : ℤ)

end

end A367067.P3493783198539566522

namespace A367067

/-- `A026352(A026273(A026272(n+1)))-n` -/
def P3493783198539566522.Spec : Prop :=
  ∀ n, P3493783198539566522.a n = A367067 (n + 1)

end A367067

/-! ## A367067.P6469815686285843772

`A054081(∑[n+2]+4)`
-/

namespace A367067.P6469815686285843772
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054081 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A367067.P6469815686285843772

namespace A367067

/-- `A054081(∑[n+2]+4)` -/
def P6469815686285843772.Spec : Prop :=
  ∀ n, P6469815686285843772.a n = A367067 (n + 1)

end A367067

/-! ## A367067.P5281207094360905725

`A130526(n+3)+n+1`
-/

namespace A367067.P5281207094360905725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130526 (n + 3) + (n + 1 : ℤ)

end

end A367067.P5281207094360905725

namespace A367067

/-- `A130526(n+3)+n+1` -/
def P5281207094360905725.Spec : Prop :=
  ∀ n, P5281207094360905725.a n = A367067 (n + 1)

end A367067

/-!
# A367068: a(n) = ((Sum_{i=1..n} A340510(i))-1)/(n+1).

The programs for A367068, there is no canonical definition to state claims against.
-/

/-! ## A367068.P14805324258911925469

`floor(cot(ϕ/(n+2)))`
-/

namespace A367068.P14805324258911925469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.cot (Real.goldenRatio / (n + 2 : ℝ))⌋

end

end A367068.P14805324258911925469

/-! ## A367068.P17198341985848206917

`floor(tan(acos(ϕ/(n+2))))`
-/

namespace A367068.P17198341985848206917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.tan (Real.arccos (Real.goldenRatio / (n + 2 : ℝ)))⌋

end

end A367068.P17198341985848206917

/-! ## A367068.P37103398570908638

`floor(1/tan(ϕ/(n+2)))`
-/

namespace A367068.P37103398570908638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊1 / Real.tan (Real.goldenRatio / (n + 2 : ℝ))⌋

end

end A367068.P37103398570908638

/-! ## A367068.P5473263742574053383

`ceil(cot(ϕ/(n+2)))-1`
-/

namespace A367068.P5473263742574053383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.cot (Real.goldenRatio / (n + 2 : ℝ))⌉ - 1

end

end A367068.P5473263742574053383

/-! ## A367068.P11899650519301146810

`floor((n+2-acot(n))/ϕ)`
-/

namespace A367068.P11899650519301146810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((n + 2 : ℝ) - SequenceMachineLib.acot (n : ℝ)) / Real.goldenRatio⌋

end

end A367068.P11899650519301146810

/-! ## A367068.P14809557319562117187

`-ceil(cot(-(ϕ/(n+2))))`
-/

namespace A367068.P14809557319562117187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -⌈Real.cot (-(Real.goldenRatio / (n + 2 : ℝ)))⌉

end

end A367068.P14809557319562117187

/-! ## A367068.P11575896726584905991

`floor(sqrt(((n+2)/ϕ)²-1))`
-/

namespace A367068.P11575896726584905991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sqrt (((n + 2 : ℝ) / Real.goldenRatio) ^ 2 - 1)⌋

end

end A367068.P11575896726584905991

/-! ## A367068.P6549595600307982693

`floor(a(n-1)/(n+2)+(n+1)/ϕ)` with `a(0)=0`
-/

namespace A367068.P6549595600307982693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  ⌊((a (n - 1) : ℚ) / (n + 2 : ℚ) : ℝ) + (n + 1 : ℝ) / Real.goldenRatio⌋

end

end A367068.P6549595600307982693

/-! ## A367068.P16095451227882677168

`fp[ϕ*(n+1)-(2*n+1)/(n+1)]`
-/

namespace A367068.P16095451227882677168
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.goldenRatio * (n + 1 : ℝ) - ((2 * n + 1 : ℚ) / (n + 1 : ℚ) : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A367068.P16095451227882677168

/-!
# A367069: a(n) = ((Sum_{i=1..n} A367067(i))-3)/(n+3).

The programs for A367069, the canonical program `A367069.P2962279018562145666` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A367069 has offset 1).

The definition of A367069 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4412 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A367069.P2962279018562145666

`n-(a(a(n-1)-1)+1)` with `a(0)=0, a(1)=1`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A367069

/-- `n-(a(a(n-1)-1)+1)` -/
def P2962279018562145666.Spec : Prop :=
  ∀ n, P2962279018562145666.a n = A367069 (n + 1)

theorem P2962279018562145666.correct : P2962279018562145666.Spec := by
  intro n
  simp only [A367069, Nat.add_sub_cancel]

end A367069

/-! ## A367069.P18174192009759151408

`n-1-a(a(n-1)-1)` with `a(0)=0, a(1)=1`
-/

namespace A367069.P18174192009759151408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  (n : ℤ) - 1 - a (a (n - 1) - 1).toNat

end

end A367069.P18174192009759151408

namespace A367069

/-- `n-1-a(a(n-1)-1)` -/
def P18174192009759151408.Spec : Prop :=
  ∀ n, P18174192009759151408.a n = A367069 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P18174192009759151408.correct : P18174192009759151408.Spec := by
  sequence_tactic Tactics.unfold_ring [A367069] [A367069.P18174192009759151408.a, A367069.P2962279018562145666.a] []

end A367069

/-! ## A367069.P17979734716323844258

`fp[∑[A059426(n)]]`
-/

namespace A367069.P17979734716323844258
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059426 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A367069.P17979734716323844258

namespace A367069

/-- `fp[∑[A059426(n)]]` -/
def P17979734716323844258.Spec : Prop :=
  ∀ n, (P17979734716323844258.a n : ℤ) = A367069 (n + 1)

end A367069

/-! ## A367069.P2242986232231016403

`fp[A058065(n+1)]`
-/

namespace A367069.P2242986232231016403
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058065 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A367069.P2242986232231016403

namespace A367069

/-- `fp[A058065(n+1)]` -/
def P2242986232231016403.Spec : Prop :=
  ∀ n, (P2242986232231016403.a n : ℤ) = A367069 (n + 1)

end A367069

/-! ## A367069.P12741266530211083074

`fp[A058065(n)]-1`
-/

namespace A367069.P12741266530211083074
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058065 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 : ℤ) - 1

end

end A367069.P12741266530211083074

namespace A367069

/-- `fp[A058065(n)]-1` -/
def P12741266530211083074.Spec : Prop :=
  ∀ n, P12741266530211083074.a n = A367069 (n + 1)

end A367069

/-! ## A367069.P13502669069679526516

`A319433(n+2)-1`
-/

namespace A367069.P13502669069679526516
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319433 (n + 2) - 1

end

end A367069.P13502669069679526516

namespace A367069

/-- `A319433(n+2)-1` -/
def P13502669069679526516.Spec : Prop :=
  ∀ n, P13502669069679526516.a n = A367069 (n + 1)

end A367069

/-! ## A367069.P15497965770590507377

`A005206(n+3)-2`
-/

namespace A367069.P15497965770590507377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005206 (n + 3) - 2

end

end A367069.P15497965770590507377

namespace A367069

/-- `A005206(n+3)-2` -/
def P15497965770590507377.Spec : Prop :=
  ∀ n, P15497965770590507377.a n = A367069 (n + 1)

end A367069

/-! ## A367069.P17775306050011365341

`fp[∑[A014675(n+1)]]`
-/

namespace A367069.P17775306050011365341
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014675 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A367069.P17775306050011365341

namespace A367069

/-- `fp[∑[A014675(n+1)]]` -/
def P17775306050011365341.Spec : Prop :=
  ∀ n, (P17775306050011365341.a n : ℤ) = A367069 (n + 1)

end A367069

/-! ## A367069.P656958196683517362

`fp[∑[A001468(n+2)]]`
-/

namespace A367069.P656958196683517362
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001468 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A367069.P656958196683517362

namespace A367069

/-- `fp[∑[A001468(n+2)]]` -/
def P656958196683517362.Spec : Prop :=
  ∀ n, (P656958196683517362.a n : ℤ) = A367069 (n + 1)

end A367069

/-! ## A367069.P3584218177920622140

`∑[A296135(n+1)]-1`
-/

namespace A367069.P3584218177920622140
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296135 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A367069.P3584218177920622140

namespace A367069

/-- `∑[A296135(n+1)]-1` -/
def P3584218177920622140.Spec : Prop :=
  ∀ n, P3584218177920622140.a n = A367069 (n + 1)

end A367069

/-! ## A367069.P8000609390069611075

`A058065(n+2)-(n+3)`
-/

namespace A367069.P8000609390069611075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058065 (n + 2) - (n + 3 : ℤ)

end

end A367069.P8000609390069611075

namespace A367069

/-- `A058065(n+2)-(n+3)` -/
def P8000609390069611075.Spec : Prop :=
  ∀ n, P8000609390069611075.a n = A367069 (n + 1)

end A367069

/-! ## A367069.P6430104883089443639

`fp[A026273(n+1)-1]-1`
-/

namespace A367069.P6430104883089443639
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026273 (n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 : ℤ) - 1

end

end A367069.P6430104883089443639

namespace A367069

/-- `fp[A026273(n+1)-1]-1` -/
def P6430104883089443639.Spec : Prop :=
  ∀ n, P6430104883089443639.a n = A367069 (n + 1)

end A367069

/-! ## A367069.P8571610752955750233

`A261093(A219641(n+2)-1)`
-/

namespace A367069.P8571610752955750233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261093 (A219641 (n + 2) - 1).toNat

end

end A367069.P8571610752955750233

namespace A367069

/-- `A261093(A219641(n+2)-1)` -/
def P8571610752955750233.Spec : Prop :=
  ∀ n, P8571610752955750233.a n = A367069 (n + 1)

end A367069

/-! ## A367069.P1981481623532222644

`A060143(A005614(n+2)+n)`
-/

namespace A367069.P1981481623532222644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060143 (A005614 (n + 2) + (n : ℤ)).toNat

end

end A367069.P1981481623532222644

namespace A367069

/-- `A060143(A005614(n+2)+n)` -/
def P1981481623532222644.Spec : Prop :=
  ∀ n, P1981481623532222644.a n = A367069 (n + 1)

end A367069

/-! ## A367069.P3314307437517475245

`A319433(A005614(n+2)+n)`
-/

namespace A367069.P3314307437517475245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319433 (A005614 (n + 2) + (n : ℤ)).toNat

end

end A367069.P3314307437517475245

namespace A367069

/-- `A319433(A005614(n+2)+n)` -/
def P3314307437517475245.Spec : Prop :=
  ∀ n, P3314307437517475245.a n = A367069 (n + 1)

end A367069

/-! ## A367069.P17220029241936105315

`A060144(A319433(n+2)+n)`
-/

namespace A367069.P17220029241936105315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060144 (A319433 (n + 2) + (n : ℤ)).toNat

end

end A367069.P17220029241936105315

namespace A367069

/-- `A060144(A319433(n+2)+n)` -/
def P17220029241936105315.Spec : Prop :=
  ∀ n, P17220029241936105315.a n = A367069 (n + 1)

end A367069

/-! ## A367069.P5518957147247758835

`A101803(n-A003849(n+2))`
-/

namespace A367069.P5518957147247758835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101803 ((n : ℤ) - A003849 (n + 2)).toNat

end

end A367069.P5518957147247758835

namespace A367069

/-- `A101803(n-A003849(n+2))` -/
def P5518957147247758835.Spec : Prop :=
  ∀ n, P5518957147247758835.a n = A367069 (n + 1)

end A367069

/-! ## A367069.P7721206660606647751

`A060143(n+2)-A005713(n+1)`
-/

namespace A367069.P7721206660606647751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060143 (n + 2) - A005713 (n + 1)

end

end A367069.P7721206660606647751

namespace A367069

/-- `A060143(n+2)-A005713(n+1)` -/
def P7721206660606647751.Spec : Prop :=
  ∀ n, P7721206660606647751.a n = A367069 (n + 1)

end A367069

/-! ## A367069.P3912581856110042006

`A163801(2*n+1)-A135414(n+1)`
-/

namespace A367069.P3912581856110042006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163801 (2 * n + 1) - A135414 (n + 1)

end

end A367069.P3912581856110042006

namespace A367069

/-- `A163801(2*n+1)-A135414(n+1)` -/
def P3912581856110042006.Spec : Prop :=
  ∀ n, P3912581856110042006.a n = A367069 (n + 1)

end A367069

/-! ## A367069.P5747779625243268853

`A080746(n+2)+A000201(n+1)-A022413(n+1)`
-/

namespace A367069.P5747779625243268853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080746 (n + 2) + A000201 (n + 1) - A022413 (n + 1)

end

end A367069.P5747779625243268853

namespace A367069

/-- `A080746(n+2)+A000201(n+1)-A022413(n+1)` -/
def P5747779625243268853.Spec : Prop :=
  ∀ n, P5747779625243268853.a n = A367069 (n + 1)

end A367069

/-!
# A367070: Numbers k such that k = (product of nonzero digits) * (sum of digits) for the digits of k in base 7.

The programs for A367070, there is no canonical definition to state claims against.
-/

/-! ## A367070.P8973508725523391469

`∩[A114061(n+1), A196730(n+1)]`
-/

namespace A367070.P8973508725523391469
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114061 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196730 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A367070.P8973508725523391469

/-!
# A367071: G.f. satisfies A(x) = 1 + 2*x + 2*x^2*A(x)^2.

The programs for A367071, the canonical program `A367071.P77903649332136508` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A367071 has offset 0).

The definition of A367071 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A367071.P77903649332136508

`∑{#}[floor(n/2), 2^(n-#)*C(#+1, n-2*#)*A000108(#)]`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A367071

/-- `∑{#}[floor(n/2), 2^(n-#)*C(#+1, n-2*#)*A000108(#)]` -/
def P77903649332136508.Spec : Prop :=
  ∀ n, P77903649332136508.a n = (A367071 n : ℚ)

end A367071

/-! ## A367071.P10691917366769458964

`A263433(abs(A025174(n)-n-n))`
-/

namespace A367071.P10691917366769458964
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263433 |A025174 n - (n : ℤ) - (n : ℤ)|.toNat

end

end A367071.P10691917366769458964

namespace A367071

/-- `A263433(abs(A025174(n)-n-n))` -/
def P10691917366769458964.Spec : Prop :=
  ∀ n, P10691917366769458964.a n = A367071 n

end A367071

/-!
# A367072: G.f. satisfies A(x) = 1 + x + 2*x^3*A(x)^3.

The programs for A367072, the canonical program `A367072.P1756756985601742213` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A367072 has offset 0).

The definition of A367072 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A367072.P1756756985601742213

`∑{#}[floor(n/3), 2^#*C(2*#+1, n-3*#)*A001764(#)]`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A367072

/-- `∑{#}[floor(n/3), 2^#*C(2*#+1, n-3*#)*A001764(#)]` -/
def P1756756985601742213.Spec : Prop :=
  ∀ n, P1756756985601742213.a n = A367072 n

theorem P1756756985601742213.correct : P1756756985601742213.Spec := by
  intro n
  simp only [A367072]

end A367072

/-!
# A367073: G.f. satisfies A(x) = 1 + 2*x + x^3*A(x)^3.

The programs for A367073, the canonical program `A367073.P5727734609837356639` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A367073 has offset 0).

The definition of A367073 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A367073.P5727734609837356639

`∑{#}[floor(n/3), 2^(n-3*#)*C(2*#+1, n-3*#)*A001764(#)]`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A367073

/-- `∑{#}[floor(n/3), 2^(n-3*#)*C(2*#+1, n-3*#)*A001764(#)]` -/
def P5727734609837356639.Spec : Prop :=
  ∀ n, P5727734609837356639.a n = (A367073 n : ℚ)

end A367073

/-!
# A367074: G.f. satisfies A(x) = 1 + 2*x + 2*x^3*A(x)^3.

The programs for A367074, the canonical program `A367074.P37370606878959510` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A367074 has offset 0).

The definition of A367074 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A367074.P37370606878959510

`∑{#}[floor(n/3), 2^(n-2*#)*C(2*#+1, n-3*#)*A001764(#)]`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A367074

/-- `∑{#}[floor(n/3), 2^(n-2*#)*C(2*#+1, n-3*#)*A001764(#)]` -/
def P37370606878959510.Spec : Prop :=
  ∀ n, P37370606878959510.a n = (A367074 n : ℚ)

end A367074

/-!
# A367076: Irregular triangle read by rows: T(n,k) (0 <= n, 0 <= k < 2^n). T(n,k) = -Sum_{i=0..k} A365968(n,i).

The programs for A367076, the canonical program `A367076.P8374161418526432458` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A367076 has offset 0).

The definition of A367076 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8191 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A367076.P8374161418526432458

`abs(∑[A365968(n)])`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A367076

/-- `abs(∑[A365968(n)])` -/
def P8374161418526432458.Spec : Prop :=
  ∀ n, P8374161418526432458.a n = A367076 n

theorem P8374161418526432458.correct : P8374161418526432458.Spec := by
  intro n
  simp only [A367076]

end A367076

/-! ## A367076.P2061755657435080178

`∑[A359400(1+n)-A124757(n+1)]`
-/

namespace A367076.P2061755657435080178
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359400 (1 + n) - A124757 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A367076.P2061755657435080178

namespace A367076

/-- `∑[A359400(1+n)-A124757(n+1)]` -/
def P2061755657435080178.Spec : Prop :=
  ∀ n, P2061755657435080178.a n = A367076 n

end A367076

/-! ## A367076.P6235916995774697053

`A365968(1+n)-∑[A365968(n+1)]`
-/

namespace A367076.P6235916995774697053
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365968 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365968 (1 + n) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A367076.P6235916995774697053

namespace A367076

/-- `A365968(1+n)-∑[A365968(n+1)]` -/
def P6235916995774697053.Spec : Prop :=
  ∀ n, P6235916995774697053.a n = A367076 n

end A367076

/-! ## A367076.P2056217953992197493

`-∑[A029931(n+1)-A029931(A054429(n+1))]`
-/

namespace A367076.P2056217953992197493
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029931 (n + 1) - A029931 (A054429 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(∑ j ∈ Finset.range (n + 1), f1 j)

end

end A367076.P2056217953992197493

namespace A367076

/-- `-∑[A029931(n+1)-A029931(A054429(n+1))]` -/
def P2056217953992197493.Spec : Prop :=
  ∀ n, P2056217953992197493.a n = A367076 n

end A367076

/-! ## A367076.P1713878183026614520

`∑[-A365968(A004525(2*n))]`
-/

namespace A367076.P1713878183026614520
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A365968 (A004525 (2 * n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A367076.P1713878183026614520

namespace A367076

/-- `∑[-A365968(A004525(2*n))]` -/
def P1713878183026614520.Spec : Prop :=
  ∀ n, P1713878183026614520.a n = A367076 n

end A367076

/-! ## A367076.P8456573024518905177

`∑[A070939(n+1)-A309983(2*(n+1))]`
-/

namespace A367076.P8456573024518905177
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070939 (n + 1) - A309983 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A367076.P8456573024518905177

namespace A367076

/-- `∑[A070939(n+1)-A309983(2*(n+1))]` -/
def P8456573024518905177.Spec : Prop :=
  ∀ n, P8456573024518905177.a n = A367076 n

end A367076

/-! ## A367076.P14078579340912139742

`∑[A000523(2*(n+1))-A309983(2*(n+1))]`
-/

namespace A367076.P14078579340912139742
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000523 (2 * (n + 1)) - A309983 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A367076.P14078579340912139742

namespace A367076

/-- `∑[A000523(2*(n+1))-A309983(2*(n+1))]` -/
def P14078579340912139742.Spec : Prop :=
  ∀ n, P14078579340912139742.a n = A367076 n

end A367076

/-!
# A367078: E.g.f. satisfies A(x) = 1 + log(1 + x*A(x)^2).

The programs for A367078, there is no canonical definition to state claims against.
-/

/-! ## A367078.P591491710122551791

`A233296(A357153(n))+A054726(n)`
-/

namespace A367078.P591491710122551791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233296 (A357153 n).toNat + A054726 n

end

end A367078.P591491710122551791

/-! ## A367078.P12821549755789572590

`A168503(n)-A107457(A080938(n))`
-/

namespace A367078.P12821549755789572590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168503 n - A107457 ((A080938 n).toNat + 18)

end

end A367078.P12821549755789572590

/-!
# A367079: E.g.f. satisfies A(x) = 1 + log(1 + x*A(x)^3).

The programs for A367079, there is no canonical definition to state claims against.
-/

/-! ## A367079.P11515284499336832207

`A310041(n*a(n-1))` with `a(0)=1, a(1)=1`
-/

namespace A367079.P11515284499336832207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A310041 ((n : ℤ) * a (n - 1)).toNat

end

end A367079.P11515284499336832207

/-!
# A367080: E.g.f. satisfies A(x) = 1 - log(1 - x*A(x)^2).

The programs for A367080, there is no canonical definition to state claims against.
-/

/-! ## A367080.P4566037628635002033

`A313724((n-1)*a(n-1))` with `a(0)=1`
-/

namespace A367080.P4566037628635002033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A313724 (((n : ℤ) - 1) * a (n - 1)).toNat

end

end A367080.P4566037628635002033

/-!
# A367083: List of powers of 3 and powers of 4, in increasing order, starting with a(0) = 3^0 = 4^0 = 1.

The programs for A367083, the canonical program `A367083.P9141986991811569115` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A367083 has offset 0).

The definition of A367083 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 375 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A367083.P9141986991811569115

`∪[3^n, 4^n]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A367083

/-- `∪[3^n, 4^n]` -/
def P9141986991811569115.Spec : Prop :=
  ∀ n, (P9141986991811569115.a n : ℤ) = A367083 n

theorem P9141986991811569115.correct : P9141986991811569115.Spec := by
  intro n
  simp only [A367083]

end A367083

/-! ## A367083.P12237497082435281940

`∩[A006899(n+1), A025613(n+1)]`
-/

namespace A367083.P12237497082435281940
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006899 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025613 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A367083.P12237497082435281940

namespace A367083

/-- `∩[A006899(n+1), A025613(n+1)]` -/
def P12237497082435281940.Spec : Prop :=
  ∀ n, (P12237497082435281940.a n : ℤ) = A367083 n

end A367083

/-! ## A367083.P10297086466836160849

`∩[A025613(n+1), A306044(n+1)]`
-/

namespace A367083.P10297086466836160849
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025613 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306044 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A367083.P10297086466836160849

namespace A367083

/-- `∩[A025613(n+1), A306044(n+1)]` -/
def P10297086466836160849.Spec : Prop :=
  ∀ n, (P10297086466836160849.a n : ℤ) = A367083 n

end A367083

/-! ## A367083.P4731719750020692126

`∩[A025613(n+1), A337801(n+1)]`
-/

namespace A367083.P4731719750020692126
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025613 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337801 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A367083.P4731719750020692126

namespace A367083

/-- `∩[A025613(n+1), A337801(n+1)]` -/
def P4731719750020692126.Spec : Prop :=
  ∀ n, (P4731719750020692126.a n : ℤ) = A367083 n

end A367083

/-! ## A367083.P5937974781490116957

`∩[A025613(n+1), A325662(n+1)]`
-/

namespace A367083.P5937974781490116957
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025613 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325662 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A367083.P5937974781490116957

namespace A367083

/-- `∩[A025613(n+1), A325662(n+1)]` -/
def P5937974781490116957.Spec : Prop :=
  ∀ n, (P5937974781490116957.a n : ℤ) = A367083 n

end A367083

/-!
# A367084: Indices k such that A367083(k) and A367083(k+1) are both odd.

The programs for A367084, there is no canonical definition to state claims against.
-/

/-! ## A367084.P872836510118740188

`A237514(1+2*n)+n-1`
-/

namespace A367084.P872836510118740188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237514 (1 + 2 * n) + ((n : ℤ) - 1)

end

end A367084.P872836510118740188

/-! ## A367084.P17033440063545361908

`A004273(A367085(n))-(1+n)`
-/

namespace A367084.P17033440063545361908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 (A367085 n).toNat - (1 + n : ℤ)

end

end A367084.P17033440063545361908

/-! ## A367084.P13299426879831690653

`A310371(3*n+2)-(A016897(n+1)+1)`
-/

namespace A367084.P13299426879831690653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A310371 (3 * n + 2) - (A016897 (n + 1) + 1)

end

end A367084.P13299426879831690653

/-! ## A367084.P12087849849345065157

`A311471(2*n)-A093578(A319759(n))`
-/

namespace A367084.P12087849849345065157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A311471 (2 * n) - A093578 (A319759 n).toNat

end

end A367084.P12087849849345065157

/-! ## A367084.P5676216025820497859

`A250120(2*n)-A000120(A082449(n))`
-/

namespace A367084.P5676216025820497859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250120 (2 * n) - A000120 (A082449 n).toNat

end

end A367084.P5676216025820497859

/-!
# A367085: 3-valuation r(n) of the terms A367083(A367084(n)+1) = 3^r(n) which are the odd terms preceded by another odd term.

The programs for A367085, there is no canonical definition to state claims against.
-/

/-! ## A367085.P17191202989628721631

`floor(53*n/11)+1`
-/

namespace A367085.P17191202989628721631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(53 * n : ℚ) / 11⌋ + 1

end

end A367085.P17191202989628721631

/-! ## A367085.P12732813034585899935

`comp[ceil(lcm(2, n)/log2(3))]`
-/

namespace A367085.P12732813034585899935
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Nat.lcm 2 n : ℝ) / Real.logb 2 (3 : ℝ)⌉

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A367085.P12732813034585899935

/-! ## A367085.P17555826164570711043

`comp[ceil((n-n%2)/log2(3))]`
-/

namespace A367085.P17555826164570711043
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((n : ℤ) - ((n % 2 : ℕ) : ℤ) : ℝ) / Real.logb 2 (3 : ℝ)⌉

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A367085.P17555826164570711043

/-! ## A367085.P7304752131112793824

`comp[A156301(2*n)]`
-/

namespace A367085.P7304752131112793824
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156301 (2 * n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A367085.P7304752131112793824

/-! ## A367085.P16964042353207196951

`comp[A022930(n)+n]`
-/

namespace A367085.P16964042353207196951
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022930 n + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A367085.P16964042353207196951

/-! ## A367085.P13858804868012875194

`comp[A020915(2*n+3)-12]`
-/

namespace A367085.P13858804868012875194
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020915 (2 * n + 3) - 12

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A367085.P13858804868012875194

/-!
# A367086: Exponents k > 0 such that the interval [4^(k-1), 4^k] contains two powers of 3.

The programs for A367086, the canonical program `A367086.P9020581196641125476` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A367086 has offset 0).

The definition of A367086 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A367086.P9020581196641125476

`comp[ceil(2*n/log2(3))]-n`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A367086

/-- `comp[ceil(2*n/log2(3))]-n` -/
def P9020581196641125476.Spec : Prop :=
  ∀ n, P9020581196641125476.a n = A367086 n

theorem P9020581196641125476.correct : P9020581196641125476.Spec := by
  intro n
  simp only [A367086]

end A367086

/-! ## A367086.P16833694139272508125

`(A237514(2*n+1)+1)/2`
-/

namespace A367086.P16833694139272508125
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A237514 (2 * n + 1) + 1 : ℚ) / 2

end

end A367086.P16833694139272508125

namespace A367086

/-- `(A237514(2*n+1)+1)/2` -/
def P16833694139272508125.Spec : Prop :=
  ∀ n, P16833694139272508125.a n = (A367086 n : ℚ)

end A367086

/-! ## A367086.P1939953595880083008

`A138467(A367085(n))`
-/

namespace A367086.P1939953595880083008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138467 (A367085 n).toNat

end

end A367086.P1939953595880083008

namespace A367086

/-- `A138467(A367085(n))` -/
def P1939953595880083008.Spec : Prop :=
  ∀ n, P1939953595880083008.a n = A367086 n

end A367086

/-! ## A367086.P17133107998512770027

`A052938(A367084(n)-n)`
-/

namespace A367086.P17133107998512770027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052938 (A367084 n - (n : ℤ)).toNat

end

end A367086.P17133107998512770027

namespace A367086

/-- `A052938(A367084(n)-n)` -/
def P17133107998512770027.Spec : Prop :=
  ∀ n, P17133107998512770027.a n = A367086 n

end A367086

/-! ## A367086.P7348410971229731907

`A088141(A381109(n))`
-/

namespace A367086.P7348410971229731907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088141 (A381109 n).toNat

end

end A367086.P7348410971229731907

namespace A367086

/-- `A088141(A381109(n))` -/
def P7348410971229731907.Spec : Prop :=
  ∀ n, P7348410971229731907.a n = A367086 n

end A367086

/-!
# A367091: Length of runs of consecutive numbers in A367090, i.e., size of gaps in the set of sums of distinct powers of 3 and distinct powers of 4.

The programs for A367091, there is no canonical definition to state claims against.
-/

/-! ## A367091.P3200550647560756994

`runs[A367090(n+1)-n]`
-/

namespace A367091.P3200550647560756994
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367090 (n + 1) - (n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A367091.P3200550647560756994

/-!
# A367095: Number of distinct sums of pairs (repeats allowed) of prime indices of n.

The programs for A367095, there is no canonical definition to state claims against.
-/

/-! ## A367095.P3255669287444821760

`A366739((1+n)²)`
-/

namespace A367095.P3255669287444821760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366739 ((1 + n) ^ 2)

end

end A367095.P3255669287444821760

/-! ## A367095.P9620270045764503142

`A001221(A343035(n+1))`
-/

namespace A367095.P9620270045764503142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A343035 (n + 1)).toNat

end

end A367095.P9620270045764503142

/-! ## A367095.P6601148210480725991

`A256993(A034380(record[2-xor(1, -n)]²))`
-/

namespace A367095.P6601148210480725991
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - Int.xor 1 (-(n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256993 (A034380 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) ^ 2).toNat).toNat

end

end A367095.P6601148210480725991

/-! ## A367095.P4593712244804587011

`A367482(A385560(n+1))`
-/

namespace A367095.P4593712244804587011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367482 (A385560 (n + 1)).toNat

end

end A367095.P4593712244804587011

/-! ## A367095.P8271040696058324778

`gcd(A309278(n), A367482(n+1))`
-/

namespace A367095.P8271040696058324778
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A309278 n) (A367482 (n + 1))

end

end A367095.P8271040696058324778

/-!
# A367096: Irregular triangle read by rows where row n lists the semiprime divisors of n. Alternatively, row n lists the semiprime divisors of A002808(n).

The programs for A367096, there is no canonical definition to state claims against.
-/

/-! ## A367096.P2084697284645837334

`filter[A027749(n+1), A064911(#)]`
-/

namespace A367096.P2084697284645837334
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027749 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A064911 (f1 j).toNat = 1) n)

end

end A367096.P2084697284645837334

/-! ## A367096.P16389799811416642064

`filter[A027750(1+n), A064911(#)]`
-/

namespace A367096.P16389799811416642064
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027750 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A064911 (f1 j).toNat = 1) n)

end

end A367096.P16389799811416642064

/-! ## A367096.P9788586688704181032

`filter[A275055(1+n), A064911(#)]`
-/

namespace A367096.P9788586688704181032
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275055 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A064911 (f1 j).toNat = 1) n)

end

end A367096.P9788586688704181032

/-! ## A367096.P4445654548989750478

`filter[A307662(n+1), A064911(#)]`
-/

namespace A367096.P4445654548989750478
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307662 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A064911 (f1 j).toNat = 1) n)

end

end A367096.P4445654548989750478

/-! ## A367096.P18377693500638315414

`filter[A263730(n+2)+1, A064911(#)]`
-/

namespace A367096.P18377693500638315414
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263730 (n + 2) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A064911 (f1 j).toNat = 1) n)

end

end A367096.P18377693500638315414

/-!
# A367097: Least positive integer whose multiset of prime indices has exactly n distinct semi-sums.

The programs for A367097, there is no canonical definition to state claims against.
-/

/-! ## A367097.P8535393602388730196

`A339810(A059304(n))`
-/

namespace A367097.P8535393602388730196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339810 (A059304 n).toNat

end

end A367097.P8535393602388730196

/-! ## A367097.P6387009207980602194

`A178862(A301114(n))`
-/

namespace A367097.P6387009207980602194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178862 (A301114 n).toNat

end

end A367097.P6387009207980602194

/-!
# A367098: Number of divisors of n with exactly two distinct prime factors.

The programs for A367098, the canonical program `A367098.P9964343177810395654` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A367098 has offset 1).

The definition of A367098 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A090885, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A367098.P9964343177810395654

`(A001222(n+1)²-A090885(n+1))/2`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A367098

/-- `(A001222(n+1)²-A090885(n+1))/2` -/
def P9964343177810395654.Spec : Prop :=
  ∀ n, P9964343177810395654.a n = (A367098 (n + 1) : ℚ)

end A367098

/-! ## A367098.P15011789399243048287

`∑{d}[1+n, A215480(#)]`
-/

namespace A367098.P15011789399243048287
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A215480 d

end

end A367098.P15011789399243048287

namespace A367098

/-- `∑{d}[1+n, A215480(#)]` -/
def P15011789399243048287.Spec : Prop :=
  ∀ n, P15011789399243048287.a n = A367098 (n + 1)

end A367098

/-! ## A367098.P2417129094651821563

`A325770(n+1)-∑{e}[n+1, #]`
-/

namespace A367098.P2417129094651821563
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325770 (n + 1) - ((∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p : ℕ) : ℤ)

end

end A367098.P2417129094651821563

namespace A367098

/-- `A325770(n+1)-∑{e}[n+1, #]` -/
def P2417129094651821563.Spec : Prop :=
  ∀ n, P2417129094651821563.a n = A367098 (n + 1)

end A367098

/-! ## A367098.P15952448024868951720

`A325770(n+1)-A001222(n+1)`
-/

namespace A367098.P15952448024868951720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325770 (n + 1) - A001222 (n + 1)

end

end A367098.P15952448024868951720

namespace A367098

/-- `A325770(n+1)-A001222(n+1)` -/
def P15952448024868951720.Spec : Prop :=
  ∀ n, P15952448024868951720.a n = A367098 (n + 1)

end A367098

/-! ## A367098.P74186079558025350

`A335519(n+1)-A073093(n+1)`
-/

namespace A367098.P74186079558025350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335519 (n + 1) - A073093 (n + 1)

end

end A367098.P74186079558025350

namespace A367098

/-- `A335519(n+1)-A073093(n+1)` -/
def P74186079558025350.Spec : Prop :=
  ∀ n, P74186079558025350.a n = A367098 (n + 1)

end A367098

/-! ## A367098.P2550311448802686745

`A351397(2^∑{e}[n+1, #])-A351397(n+1)`
-/

namespace A367098.P2550311448802686745
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351397 (2 ^ (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p)) - A351397 (n + 1)

end

end A367098.P2550311448802686745

namespace A367098

/-- `A351397(2^∑{e}[n+1, #])-A351397(n+1)` -/
def P2550311448802686745.Spec : Prop :=
  ∀ n, P2550311448802686745.a n = A367098 (n + 1)

end A367098

/-! ## A367098.P9966657665627954973

`A343660(n+1)-A335520(n+1)`
-/

namespace A367098.P9966657665627954973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343660 (n + 1) - A335520 (n + 1)

end

end A367098.P9966657665627954973

namespace A367098

/-- `A343660(n+1)-A335520(n+1)` -/
def P9966657665627954973.Spec : Prop :=
  ∀ n, P9966657665627954973.a n = A367098 (n + 1)

end A367098

/-!
# A367099: Least positive integer such that the number of divisors having two distinct prime factors is n.

The programs for A367099, there is no canonical definition to state claims against.
-/

/-! ## A367099.P9291095969096685284

`fo[A367098(n+1)]+1`
-/

namespace A367099.P9291095969096685284
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367098 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A367099.P9291095969096685284

/-! ## A367099.P7710503734102817212

`A250270(2*n+2)-A000007(A000583(n))`
-/

namespace A367099.P7710503734102817212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250270 (2 * n + 2) - A000007 (A000583 n).toNat

end

end A367099.P7710503734102817212

/-! ## A367099.P18230592875580060797

`A250270(2*n+2)+A240354(A000085(n+1))`
-/

namespace A367099.P18230592875580060797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250270 (2 * n + 2) + A240354 (A000085 (n + 1)).toNat

end

end A367099.P18230592875580060797

/-! ## A367099.P13714403817656036713

`A250270(2*(n+1))-A088917(A282056(3*n+2))`
-/

namespace A367099.P13714403817656036713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250270 (2 * (n + 1)) - A088917 (A282056 (3 * n + 2)).toNat

end

end A367099.P13714403817656036713

/-! ## A367099.P1719607794540005587

`A025487(lt[1, A160474(n+2)])`
-/

namespace A367099.P1719607794540005587
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160474 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025487 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A367099.P1719607794540005587

