import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
import Seq.B000.C005
import Seq.B000.C006
import Seq.B000.C007
import Seq.B000.C008
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C014
import Seq.B000.C016
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C047
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C012
import Seq.B001.C013
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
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
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C000
import Seq.B006.C001
import Seq.B007.C000
import Seq.B007.C001
import Seq.B008.C000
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
import Tactics.unfold_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A331600: a(n) = A002487(A331595(n)).

The programs for A331600, there is no canonical definition to state claims against.
-/

/-! ## A331600.P2097267464279948957

`A002487(A331731(n+1))`
-/

namespace A331600.P2097267464279948957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002487 (A331731 (n + 1)).toNat

end

end A331600.P2097267464279948957

/-! ## A331600.P11343570505743661001

`A002487(A331595(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A331600.P11343570505743661001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002487 (A331595 (n + 1)).toNat

end

end A331600.P11343570505743661001

/-! ## A331600.P17024917787513344330

`A002487(gcd(A122111(n+1), A241909(n+1)))`
-/

namespace A331600.P17024917787513344330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002487 (Int.gcd (A122111 (n + 1)) (A241909 (n + 1)))

end

end A331600.P17024917787513344330

/-! ## A331600.P6879327523927072819

`A323365(4*A331731(n+1))`
-/

namespace A331600.P6879327523927072819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323365 (4 * A331731 (n + 1)).toNat

end

end A331600.P6879327523927072819

/-!
# A331601: a(n) = A002487(A241909(n)).

The programs for A331601, the canonical program `A331601.P6234947903555112306` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A331601 has offset 1).

The definition of A331601 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 105 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A331601.P8375688425251248537

`A002487(A331732(n+1))`
-/

namespace A331601.P8375688425251248537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002487 (A331732 (n + 1)).toNat

end

end A331601.P8375688425251248537

namespace A331601

/-- `A002487(A331732(n+1))` -/
def P8375688425251248537.Spec : Prop :=
  ∀ n, P8375688425251248537.a n = A331601 (n + 1)

end A331601

/-! ## A331601.P14488715737456390649

`A002487(A241909(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A331601.P14488715737456390649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002487 (A241909 (n + 1)).toNat

end

end A331601.P14488715737456390649

namespace A331601

/-- `A002487(A241909(n+1))` -/
def P14488715737456390649.Spec : Prop :=
  ∀ n, P14488715737456390649.a n = A331601 (n + 1)

end A331601

/-! ## A331601.P6234947903555112306

`xor(A323902(n+1), A331748(A322993(n+1)))`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A331601

/-- `xor(A323902(n+1), A331748(A322993(n+1)))` -/
def P6234947903555112306.Spec : Prop :=
  ∀ n, P6234947903555112306.a n = A331601 (n + 1)

theorem P6234947903555112306.correct : P6234947903555112306.Spec := by
  intro n
  simp only [A331601, Nat.add_sub_cancel]

end A331601

/-! ## A331601.P3871440415508715786

`A323903(A241916(n+1))`
-/

namespace A331601.P3871440415508715786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323903 (A241916 (n + 1)).toNat

end

end A331601.P3871440415508715786

namespace A331601

/-- `A323903(A241916(n+1))` -/
def P3871440415508715786.Spec : Prop :=
  ∀ n, P3871440415508715786.a n = A331601 (n + 1)

end A331601

/-! ## A331601.P8236898624038690936

`A323901(A322993(n+1))`
-/

namespace A331601.P8236898624038690936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323901 (A322993 (n + 1)).toNat

end

end A331601.P8236898624038690936

namespace A331601

/-- `A323901(A322993(n+1))` -/
def P8236898624038690936.Spec : Prop :=
  ∀ n, P8236898624038690936.a n = A331601 (n + 1)

end A331601

/-! ## A331601.P11251042592939655445

`A323901(A156552(n+1))`
-/

namespace A331601.P11251042592939655445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323901 (A156552 (n + 1)).toNat

end

end A331601.P11251042592939655445

namespace A331601

/-- `A323901(A156552(n+1))` -/
def P11251042592939655445.Spec : Prop :=
  ∀ n, P11251042592939655445.a n = A331601 (n + 1)

end A331601

/-!
# A331602: a(1) = 0; for n > 1, a(n) = A007947(A156552(n)).

The programs for A331602, the canonical program `A331602.P2130528119706008297` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A331602 has offset 1).

The definition of A331602 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 141 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A331602.P2130528119706008297

`∏{p}[A322993(n+1), #]*A134451(n)`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A331602

/-- `∏{p}[A322993(n+1), #]*A134451(n)` -/
def P2130528119706008297.Spec : Prop :=
  ∀ n, P2130528119706008297.a n = A331602 (n + 1)

theorem P2130528119706008297.correct : P2130528119706008297.Spec := by
  intro n
  simp only [A331602, Nat.add_sub_cancel]

end A331602

/-! ## A331602.P2685232720708191568

`∏{p}[A156552(n+1), #]-floor(acot(n))`
-/

namespace A331602.P2685232720708191568
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156552 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ p ∈ Nat.primeFactors (f1 n).natAbs, p : ℕ) : ℤ) - ⌊SequenceMachineLib.acot (n : ℝ)⌋

end

end A331602.P2685232720708191568

namespace A331602

/-- `∏{p}[A156552(n+1), #]-floor(acot(n))` -/
def P2685232720708191568.Spec : Prop :=
  ∀ n, P2685232720708191568.a n = A331602 (n + 1)

end A331602

/-! ## A331602.P13895242373505058683

`∏{p}[A156552(1+n), #]%(n+1)²`
-/

namespace A331602.P13895242373505058683
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156552 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∏ p ∈ Nat.primeFactors (f1 n).natAbs, p) % (n + 1) ^ 2

end

end A331602.P13895242373505058683

namespace A331602

/-- `∏{p}[A156552(1+n), #]%(n+1)²` -/
def P13895242373505058683.Spec : Prop :=
  ∀ n, (P13895242373505058683.a n : ℤ) = A331602 (n + 1)

end A331602

/-! ## A331602.P16291091296560317387

`∏{p}[A156552(1+n), #]-A000007(n)`
-/

namespace A331602.P16291091296560317387
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156552 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ p ∈ Nat.primeFactors (f1 n).natAbs, p : ℕ) : ℤ) - A000007 n

end

end A331602.P16291091296560317387

namespace A331602

/-- `∏{p}[A156552(1+n), #]-A000007(n)` -/
def P16291091296560317387.Spec : Prop :=
  ∀ n, P16291091296560317387.a n = A331602 (n + 1)

end A331602

/-! ## A331602.P556291237247343685

`xor(∏{p}[A156552(n+1), #], A000007(n))`
-/

namespace A331602.P556291237247343685
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156552 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor ((∏ p ∈ Nat.primeFactors (f1 n).natAbs, p : ℕ) : ℤ) (A000007 n)

end

end A331602.P556291237247343685

namespace A331602

/-- `xor(∏{p}[A156552(n+1), #], A000007(n))` -/
def P556291237247343685.Spec : Prop :=
  ∀ n, P556291237247343685.a n = A331602 (n + 1)

end A331602

/-! ## A331602.P18189610272781934588

`char[A052938(n)]*∏{p}[A156552(n+1), #]`
-/

namespace A331602.P18189610272781934588
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052938 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156552 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f1 j = (n : ℤ) then 1 else 0) * (∏ p ∈ Nat.primeFactors (f2 n).natAbs, p)

end

end A331602.P18189610272781934588

namespace A331602

/-- `char[A052938(n)]*∏{p}[A156552(n+1), #]` -/
def P18189610272781934588.Spec : Prop :=
  ∀ n, (P18189610272781934588.a n : ℤ) = A331602 (n + 1)

end A331602

/-! ## A331602.P15809516815016681042

`char[A133310(n)]*∏{p}[A156552(n+1), #]`
-/

namespace A331602.P15809516815016681042
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133310 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156552 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f1 j = (n : ℤ) then 1 else 0) * (∏ p ∈ Nat.primeFactors (f2 n).natAbs, p)

end

end A331602.P15809516815016681042

namespace A331602

/-- `char[A133310(n)]*∏{p}[A156552(n+1), #]` -/
def P15809516815016681042.Spec : Prop :=
  ∀ n, (P15809516815016681042.a n : ℤ) = A331602 (n + 1)

end A331602

/-! ## A331602.P9910844822959772513

`A000040(n+1)%2*∏{p}[A156552(n+1), #]`
-/

namespace A331602.P9910844822959772513
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156552 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000040 (n + 1)) 2 * ((∏ p ∈ Nat.primeFactors (f1 n).natAbs, p : ℕ) : ℤ)

end

end A331602.P9910844822959772513

namespace A331602

/-- `A000040(n+1)%2*∏{p}[A156552(n+1), #]` -/
def P9910844822959772513.Spec : Prop :=
  ∀ n, P9910844822959772513.a n = A331602 (n + 1)

end A331602

/-!
# A331603: a(1) = 1; for n > 1, if a(n-1) is composite then a(n) is the concatenation of all the prime factors in order of a(n-1), otherwise a(n) is the smallest number not yet appearing in the sequence.

The programs for A331603, there is no canonical definition to state claims against.
-/

/-! ## A331603.P13937704497709014895

`∑[A238900(n^n+2)]`
-/

namespace A331603.P13937704497709014895
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238900 (n ^ n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A331603.P13937704497709014895

/-! ## A331603.P18251464866841301064

`∑[A360688(∏[∏{p}[n+1, #-1]])]`
-/

namespace A331603.P18251464866841301064
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f3 n), ((p : ℤ) - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360688 (∏ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A331603.P18251464866841301064

/-!
# A331605: Positive integers k such that k = (a^2 + b^2 + c^2)/(a*b + b*c + c*a) for some integers a, b and c.

The programs for A331605, there is no canonical definition to state claims against.
-/

/-! ## A331605.P9199044586762197208

`A392201(n+1)-1`
-/

namespace A331605.P9199044586762197208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392201 (n + 1) - 1

end

end A331605.P9199044586762197208

/-! ## A331605.P5924295413409616545

`∩[A003136(n+1)+1, A003136(n+1)-2]`
-/

namespace A331605.P5924295413409616545
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003136 (n + 1) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003136 (n + 1) - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A331605.P5924295413409616545

/-! ## A331605.P13788533318272950100

`A023443(A392201(1+n))`
-/

namespace A331605.P13788533318272950100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A392201 (1 + n)).toNat

end

end A331605.P13788533318272950100

/-! ## A331605.P4288294493784956780

`lt[and(2, n), A119395(n*(n+3))]+1`
-/

namespace A331605.P4288294493784956780
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 2 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119395 (n * (n + 3))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A331605.P4288294493784956780

/-! ## A331605.P85606155750510178

`lt[1, A033716(A289207(n)+n²)]`
-/

namespace A331605.P85606155750510178
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033716 (A289207 n + (n ^ 2 : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A331605.P85606155750510178

/-!
# A331606: Number of compositions of n with the multiplicity of the first part odd.

The programs for A331606, there is no canonical definition to state claims against.
-/

/-! ## A331606.P4081489349527948049

`A011782(n+1)-A331609(n+1)`
-/

namespace A331606.P4081489349527948049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 (n + 1) - A331609 (n + 1)

end

end A331606.P4081489349527948049

/-! ## A331606.P5074856137086603933

`2^n-A331609(n+1)`
-/

namespace A331606.P5074856137086603933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - A331609 (n + 1)

end

end A331606.P5074856137086603933

/-! ## A331606.P2402258852244923787

`abs(A331609(n+1)-A000079(n))`
-/

namespace A331606.P2402258852244923787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A331609 (n + 1) - A000079 n|

end

end A331606.P2402258852244923787

/-! ## A331606.P17360647869494338728

`char[A038651(n+1)]-(A331609(n+1)-A000079(n))`
-/

namespace A331606.P17360647869494338728
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038651 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) - (A331609 (n + 1) - A000079 n)

end

end A331606.P17360647869494338728

/-!
# A331607: E.g.f.: exp(1 / (1 - sin(x)) - 1).

The programs for A331607, there is no canonical definition to state claims against.
-/

/-! ## A331607.P17438032586666615392

`A028310(A058798(n+1)-A000142(n))`
-/

namespace A331607.P17438032586666615392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (A058798 (n + 1) - A000142 n).toNat

end

end A331607.P17438032586666615392

/-! ## A331607.P9851193492064430047

`A306012(a(n-1))+n*a(n-1)` with `a(0)=1, a(1)=1`
-/

namespace A331607.P9851193492064430047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A306012 (a (n - 1)).toNat + (n : ℤ) * a (n - 1)

end

end A331607.P9851193492064430047

/-!
# A331608: E.g.f.: exp(1 / (1 - sinh(x)) - 1).

The programs for A331608, there is no canonical definition to state claims against.
-/

/-! ## A331608.P9272908022919684967

`∑{d}[n!, A256133(#)]`
-/

namespace A331608.P9272908022919684967
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A256133 d

end

end A331608.P9272908022919684967

/-! ## A331608.P13388021369158805664

`A053403(a(n-1))-(n+2)` with `a(0)=1, a(1)=1`
-/

namespace A331608.P13388021369158805664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A053403 (a (n - 1)).toNat - (n + 2 : ℤ)

end

end A331608.P13388021369158805664

/-!
# A331609: Number of compositions of n with the multiplicity of the first part even.

The programs for A331609, there is no canonical definition to state claims against.
-/

/-! ## A331609.P1230059666010598851

`A011782(n+1)-A331606(n+1)`
-/

namespace A331609.P1230059666010598851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 (n + 1) - A331606 (n + 1)

end

end A331609.P1230059666010598851

/-! ## A331609.P7045386416855266654

`2^n-A331606(n+1)`
-/

namespace A331609.P7045386416855266654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - A331606 (n + 1)

end

end A331609.P7045386416855266654

/-! ## A331609.P10647565903734693354

`abs(A331606(n+1)-A000079(n))`
-/

namespace A331609.P10647565903734693354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A331606 (n + 1) - A000079 n|

end

end A331609.P10647565903734693354

/-! ## A331609.P7748845690277733312

`and(-A331606(n+1), A000225(n))`
-/

namespace A331609.P7748845690277733312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-A331606 (n + 1)) (A000225 n)

end

end A331609.P7748845690277733312

/-! ## A331609.P16014824052995735173

`A000051(n)-(A331606(n+1)+1)`
-/

namespace A331609.P16014824052995735173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000051 n - (A331606 (n + 1) + 1)

end

end A331609.P16014824052995735173

/-!
# A331610: Expansion of e.g.f.: exp(1 / (1 - tan(x)) - 1).

The programs for A331610, there is no canonical definition to state claims against.
-/

/-! ## A331610.P18039879765601119492

`A130497(2*2*n*a(n-1))` with `a(0)=1`
-/

namespace A331610.P18039879765601119492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A130497 (2 * (2 * ((n : ℤ) * a (n - 1)))).toNat

end

end A331610.P18039879765601119492

/-! ## A331610.P17639701075335305333

`A323646(A001519(n))`
-/

namespace A331610.P17639701075335305333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323646 (A001519 n).toNat

end

end A331610.P17639701075335305333

/-!
# A331613: Odd exceptional numbers: odd k such that A005179(k) < A037019(k).

The programs for A331613, there is no canonical definition to state claims against.
-/

/-! ## A331613.P9444381887155265425

`filter[A014876(n+1), A323510(#)]`
-/

namespace A331613.P9444381887155265425
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014876 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323510 (f1 j).toNat = 1) n)

end

end A331613.P9444381887155265425

/-! ## A331613.P13322228455132498619

`filter[A014957(n+1), A323510(#)]`
-/

namespace A331613.P13322228455132498619
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014957 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323510 (f1 j).toNat = 1) n)

end

end A331613.P13322228455132498619

/-! ## A331613.P14637987866006452812

`filter[A045602(n+1), A323510(#)]`
-/

namespace A331613.P14637987866006452812
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045602 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323510 (f1 j).toNat = 1) n)

end

end A331613.P14637987866006452812

/-! ## A331613.P5087982388848385866

`filter[A046350(n+1), A323510(#)]`
-/

namespace A331613.P5087982388848385866
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046350 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323510 (f1 j).toNat = 1) n)

end

end A331613.P5087982388848385866

/-! ## A331613.P10757461843287580652

`filter[A053850(n+1), A323510(#)]`
-/

namespace A331613.P10757461843287580652
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053850 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323510 (f1 j).toNat = 1) n)

end

end A331613.P10757461843287580652

/-!
# A331614: a(n+1) is the number of times a(n) is the sum of one or more consecutive terms in this sequence so far with a(1) = 1.

The programs for A331614, there is no canonical definition to state claims against.
-/

/-! ## A331614.P3232968323283451245

`A079085(or(A000213(n), A200370(n+1)))`
-/

namespace A331614.P3232968323283451245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079085 (Int.lor (A000213 n) (A200370 (n + 1))).toNat

end

end A331614.P3232968323283451245

/-! ## A331614.P839053781378574593

`A109082(A238424(3*(n+1))-2*n)`
-/

namespace A331614.P839053781378574593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109082 (A238424 (3 * (n + 1)) - (2 * n : ℤ)).toNat

end

end A331614.P839053781378574593

/-! ## A331614.P3988104071998064742

`A066241(record[A101296(A005555(n))])`
-/

namespace A331614.P3988104071998064742
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101296 (A005555 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066241 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A331614.P3988104071998064742

/-! ## A331614.P17223887793286627284

`A246359(A069891(3*n+4)*A259974(n+1))`
-/

namespace A331614.P17223887793286627284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246359 (A069891 (3 * n + 4) * A259974 (n + 1)).toNat

end

end A331614.P17223887793286627284

/-!
# A331615: E.g.f.: exp(1 / (1 - arcsin(x)) - 1).

The programs for A331615, there is no canonical definition to state claims against.
-/

/-! ## A331615.P17912469073183755992

`A014132(A307440(n))-A155888(n)`
-/

namespace A331615.P17912469073183755992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014132 (A307440 n).toNat - A155888 n

end

end A331615.P17912469073183755992

/-! ## A331615.P16240828169128036098

`A008619(Δ[A014623(n)])`
-/

namespace A331615.P16240828169128036098
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014623 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (f1 (n + 1) - f1 n).toNat

end

end A331615.P16240828169128036098

/-!
# A331616: E.g.f.: exp(1 / (1 - arcsinh(x)) - 1).

The programs for A331616, there is no canonical definition to state claims against.
-/

/-! ## A331616.P3413690582272092893

`A008619(A209673(n)+A000212(n))`
-/

namespace A331616.P3413690582272092893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A209673 n + A000212 n).toNat

end

end A331616.P3413690582272092893

/-!
# A331617: E.g.f.: exp(1 / (1 - arctan(x)) - 1).

The programs for A331617, there is no canonical definition to state claims against.
-/

/-! ## A331617.P14223869187728457928

`A100682(A101053(n))`
-/

namespace A331617.P14223869187728457928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100682 (A101053 n).toNat

end

end A331617.P14223869187728457928

/-! ## A331617.P4639299726940235109

`A129657(A240172(n)+A002266(n))`
-/

namespace A331617.P4639299726940235109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129657 (A240172 n + A002266 n).toNat

end

end A331617.P4639299726940235109

/-! ## A331617.P18434003246387610743

`A081157(n)+A026741(A335788(n))`
-/

namespace A331617.P18434003246387610743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081157 n + A026741 (A335788 n).toNat

end

end A331617.P18434003246387610743

/-!
# A331618: Expansion of e.g.f. exp(1 / (1 - arctanh(x)) - 1).

The programs for A331618, there is no canonical definition to state claims against.
-/

/-! ## A331618.P9854287194677453078

`A050741(A192936(n))+1`
-/

namespace A331618.P9854287194677453078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050741 (A192936 n).toNat + 1

end

end A331618.P9854287194677453078

/-! ## A331618.P12609264611183893609

`A005599(A303927(n))`
-/

namespace A331618.P12609264611183893609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005599 (A303927 n).toNat

end

end A331618.P12609264611183893609

/-!
# A331620: Records of A058249: (Smallest prime >= 2^n) - (largest prime <= 2^n).

The programs for A331620, there is no canonical definition to state claims against.
-/

/-! ## A331620.P13792605320794159320

`record[A058249(n+2)]`
-/

namespace A331620.P13792605320794159320
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058249 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A331620.P13792605320794159320

/-! ## A331620.P7604213716685339799

`record[A013603(n+2)+A013597(n+2)]`
-/

namespace A331620.P7604213716685339799
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013603 (n + 2) + A013597 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A331620.P7604213716685339799

/-! ## A331620.P17123472166978485726

`record[A092131(n+2)+A013603(n+2)]`
-/

namespace A331620.P17123472166978485726
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092131 (n + 2) + A013603 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A331620.P17123472166978485726

/-! ## A331620.P17736043737280512970

`record[A092507(n)%A014234(A233583(n+1))]`
-/

namespace A331620.P17736043737280512970
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A092507 n) (A014234 (A233583 (n + 1)).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A331620.P17736043737280512970

/-! ## A331620.P5600921987397827793

`record[A104080(n)%A014234(A233583(n+1))]`
-/

namespace A331620.P5600921987397827793
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A104080 n) (A014234 (A233583 (n + 1)).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A331620.P5600921987397827793

/-!
# A331621: Number of distinct structures that can be made from n cubes without overhangs.

The programs for A331621, there is no canonical definition to state claims against.
-/

/-! ## A331621.P1415869320652270378

`n*a(A349329(A351616(n)))` with `a(0)=1, a(1)=1, a(2)=2, a(3)=4, a(4)=12, a(5)=35, a(6)=129, a(7)=495`
-/

namespace A331621.P1415869320652270378
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 2, 4, 12, 35, 129, 495] fun n a =>
  n * a (A349329 (A351616 n).toNat).toNat

end

end A331621.P1415869320652270378

/-! ## A331621.P12784869998405306467

`or(A165655(n), A227590(A104880(n)))`
-/

namespace A331621.P12784869998405306467
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A165655 n) (A227590 (A104880 n).toNat)

end

end A331621.P12784869998405306467

/-! ## A331621.P13696328273540966096

`or(A211540(n), A227590(A104880(n)))`
-/

namespace A331621.P13696328273540966096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A211540 n) (A227590 (A104880 n).toNat)

end

end A331621.P13696328273540966096

/-!
# A331622: a(n) is the number of k such that k and n-k are both composite.

The programs for A331622, there is no canonical definition to state claims against.
-/

/-! ## A331622.P17822894091343561124

`A302643(lt[A172528(n), A002183(n+1)])`
-/

namespace A331622.P17822894091343561124
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172528 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002183 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302643 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A331622.P17822894091343561124

/-! ## A331622.P1648025064362637295

`A143619(n)-A010051(A332563(3*n+5))`
-/

namespace A331622.P1648025064362637295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143619 n - A010051 (A332563 (3 * n + 5)).toNat

end

end A331622.P1648025064362637295

/-! ## A331622.P3033668718134220441

`A256012(2*n+3)%A205558(A045690(n+1))`
-/

namespace A331622.P3033668718134220441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A256012 (2 * n + 3)) (A205558 (A045690 (n + 1)).toNat)

end

end A331622.P3033668718134220441

/-!
# A331623: Number of sequences with n copies each of 1,2,...,n avoiding absolute differences between adjacent elements larger than one.

The programs for A331623, there is no canonical definition to state claims against.
-/

/-! ## A331623.P4055193120163978511

`A331562(C(n+n+1, 2)+n)`
-/

namespace A331623.P4055193120163978511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331562 (Nat.choose (n + n + 1) 2 + n)

end

end A331623.P4055193120163978511

/-! ## A331623.P16129149608078285458

`A331562(∑[4*n])`
-/

namespace A331623.P16129149608078285458
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331562 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A331623.P16129149608078285458

/-!
# A331627: Integers that are (exactly) k-deficient-perfect numbers.

The programs for A331627, there is no canonical definition to state claims against.
-/

/-! ## A331627.P233021717762499968

`A004977(n+2)-A123477(A101785(n))`
-/

namespace A331627.P233021717762499968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004977 (n + 2) - A123477 (A101785 n).toNat

end

end A331627.P233021717762499968

/-! ## A331627.P5418690234835728990

`∑[A329288(n²+1)]`
-/

namespace A331627.P5418690234835728990
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329288 (n ^ 2 + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A331627.P5418690234835728990

/-! ## A331627.P17713980096759674100

`record[A199883(n+1)%A002328(n+1)]`
-/

namespace A331627.P17713980096759674100
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A199883 (n + 1)) (A002328 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A331627.P17713980096759674100

/-! ## A331627.P17112422672223161742

`record[gcd(A111791(n+1), A209762(n+1))]`
-/

namespace A331627.P17112422672223161742
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A111791 (n + 1)) (A209762 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A331627.P17112422672223161742

/-! ## A331627.P15336291797721980473

`record[and(A004001(2*(n+1)), A134141(n+1))]`
-/

namespace A331627.P15336291797721980473
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A004001 (2 * (n + 1))) (A134141 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A331627.P15336291797721980473

/-!
# A331630: Numbers M such that 23 * M = 1M1, where 1M1 denotes the concatenation of 1, M and 1.

The programs for A331630, there is no canonical definition to state claims against.
-/

/-! ## A331630.P10384053550639520158

`7*A351239(n+1)`
-/

namespace A331630.P10384053550639520158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  7 * A351239 (n + 1)

end

end A331630.P10384053550639520158

/-!
# A331631: Let S = smallest missing positive number, adjoin S, 3*S, 9*S, 27*S, 81*S, ... to the sequence until reaching a term that has S as a substring; reset S to the smallest missing positive number, repeat.

The programs for A331631, there is no canonical definition to state claims against.
-/

/-! ## A331631.P11997748570236707036

`A064614(A101943(n)%A309671(n+1))`
-/

namespace A331631.P11997748570236707036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064614 (Int.tmod (A101943 n) (A309671 (n + 1))).toNat

end

end A331631.P11997748570236707036

/-! ## A331631.P6231173171491833882

`A003961(A000079(n))%241`
-/

namespace A331631.P6231173171491833882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A003961 (A000079 n).toNat) 241

end

end A331631.P6231173171491833882

/-! ## A331631.P2065994914284020173

`A360648(A101943(n))`
-/

namespace A331631.P2065994914284020173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360648 (A101943 n).toNat

end

end A331631.P2065994914284020173

/-! ## A331631.P9282591426227383969

`A000027(A000244(n))%241`
-/

namespace A331631.P9282591426227383969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000027 (A000244 n).toNat) 241

end

end A331631.P9282591426227383969

/-! ## A331631.P14618590913341249412

`A294370(A331440(n+1))`
-/

namespace A331631.P14618590913341249412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294370 (A331440 (n + 1)).toNat

end

end A331631.P14618590913341249412

/-!
# A331633: Distinct values of A055944 in order of their appearance as n grows.

The programs for A331633, there is no canonical definition to state claims against.
-/

/-! ## A331633.P1730506550099534841

`A055944(lt[0, char[A330340(n)]])`
-/

namespace A331633.P1730506550099534841
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330340 n

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055944 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A331633.P1730506550099534841

/-! ## A331633.P10702939370470998409

`A055944(lt[3, A306498(n)])`
-/

namespace A331633.P10702939370470998409
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306498 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055944 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A331633.P10702939370470998409

/-!
# A331634: a(n) is the greatest possible least part of any prime partition of n.

The programs for A331634, there is no canonical definition to state claims against.
-/

/-! ## A331634.P2727087627022477797

`A333238(record[n*(3-A333238(n+3))]+2)`
-/

namespace A331634.P2727087627022477797
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (3 - A333238 (n + 3))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333238 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + 2).toNat

end

end A331634.P2727087627022477797

/-! ## A331634.P5411268302674406990

`A082061(A343323(n+2))`
-/

namespace A331634.P5411268302674406990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082061 (A343323 (n + 2)).toNat

end

end A331634.P5411268302674406990

/-! ## A331634.P15818977599461059824

`A081812(A088599(n+2))`
-/

namespace A331634.P15818977599461059824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081812 (A088599 (n + 2)).toNat

end

end A331634.P15818977599461059824

/-! ## A331634.P18352481847749798992

`A189172(A356868(n+2))`
-/

namespace A331634.P18352481847749798992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189172 (A356868 (n + 2)).toNat

end

end A331634.P18352481847749798992

/-! ## A331634.P6044283908756774521

`A006530((n+2)*A076929(n+1))`
-/

namespace A331634.P6044283908756774521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 ((n + 2 : ℤ) * A076929 (n + 1)).toNat

end

end A331634.P6044283908756774521

/-!
# A331635: Numbers m such that -m^2 == m (mod sigma(m)) where sigma = A000203.

The programs for A331635, the canonical program `A331635.P6175707136444989633` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A331635 has offset 1).

The definition of A331635 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1259 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A331635.P6175707136444989633

`lt[(n+1)%A339965(n+1), 1]+1`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A331635

/-- `lt[(n+1)%A339965(n+1), 1]+1` -/
def P6175707136444989633.Spec : Prop :=
  ∀ n, (P6175707136444989633.a n : ℤ) = A331635 (n + 1)

theorem P6175707136444989633.correct : P6175707136444989633.Spec := by
  intro n
  simp only [A331635, Nat.add_sub_cancel]

end A331635

/-! ## A331635.P10373865152503820355

`eq[gcd(n²+n, A306682(n+1)), A339965(n+1)]+1`
-/

namespace A331635.P10373865152503820355
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n ^ 2 + n : ℤ) (A306682 (n + 1))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339965 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A331635.P10373865152503820355

namespace A331635

/-- `eq[gcd(n²+n, A306682(n+1)), A339965(n+1)]+1` -/
def P10373865152503820355.Spec : Prop :=
  ∀ n, (P10373865152503820355.a n : ℤ) = A331635 (n + 1)

end A331635

/-! ## A331635.P2038045503753449135

`eq[A009194(n+1), A339965(n+1)]+1`
-/

namespace A331635.P2038045503753449135
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009194 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339965 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A331635.P2038045503753449135

namespace A331635

/-- `eq[A009194(n+1), A339965(n+1)]+1` -/
def P2038045503753449135.Spec : Prop :=
  ∀ n, (P2038045503753449135.a n : ℤ) = A331635 (n + 1)

end A331635

/-! ## A331635.P16988741257556141354

`eq[A017665(n+1), A339964(n+1)]+1`
-/

namespace A331635.P16988741257556141354
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017665 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339964 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A331635.P16988741257556141354

namespace A331635

/-- `eq[A017665(n+1), A339964(n+1)]+1` -/
def P16988741257556141354.Spec : Prop :=
  ∀ n, (P16988741257556141354.a n : ℤ) = A331635 (n + 1)

end A331635

/-! ## A331635.P4149263167428607935

`eq[A000203(n+1)/A017665(n+1), A339965(n+1)]+1`
-/

namespace A331635.P4149263167428607935
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000203 (n + 1) : ℚ) / (A017665 (n + 1) : ℚ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339965 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (f2 j : ℚ)) n + 1

end

end A331635.P4149263167428607935

namespace A331635

/-- `eq[A000203(n+1)/A017665(n+1), A339965(n+1)]+1` -/
def P4149263167428607935.Spec : Prop :=
  ∀ n, (P4149263167428607935.a n : ℤ) = A331635 (n + 1)

end A331635

/-! ## A331635.P2266931634600457376

`eq[A324544(A250245(n+1)), A339965(n+1)]+1`
-/

namespace A331635.P2266931634600457376
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324544 (A250245 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339965 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A331635.P2266931634600457376

namespace A331635

/-- `eq[A324544(A250245(n+1)), A339965(n+1)]+1` -/
def P2266931634600457376.Spec : Prop :=
  ∀ n, (P2266931634600457376.a n : ℤ) = A331635 (n + 1)

end A331635

/-!
# A331636: Number of nonnegative integer matrices with nonzero rows, total sum n and columns with equal sums.

The programs for A331636, there is no canonical definition to state claims against.
-/

/-! ## A331636.P12471799045395736899

`∑{d}[n+1, A316674(C((n+1)/#+#+1, 2)+#)]`
-/

namespace A331636.P12471799045395736899
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A316674 (Nat.choose (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ) + (d : ℚ) + 1)).toNat 2 + d)

end

end A331636.P12471799045395736899

/-!
# A331637: Number of binary matrices with nonzero rows, a total of n ones and each column with the same number of ones.

The programs for A331637, there is no canonical definition to state claims against.
-/

/-! ## A331637.P15710272106905965577

`∑{d}[n+1, A262809(C((n+1)/#+#+1, 2)+#)]`
-/

namespace A331637.P15710272106905965577
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A262809 (Nat.choose (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ) + (d : ℚ) + 1)).toNat 2 + d)

end

end A331637.P15710272106905965577

/-!
# A331638: Number of binary matrices with nonzero rows, a total of n ones and each column with the same number of ones and columns in nonincreasing lexicographic order.

The programs for A331638, there is no canonical definition to state claims against.
-/

/-! ## A331638.P17016957042875075146

`∑{d}[n+1, A330942(C((n+1)/#+#+1, 2)+#)]`
-/

namespace A331638.P17016957042875075146
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A330942 (Nat.choose (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ) + (d : ℚ) + 1)).toNat 2 + d)

end

end A331638.P17016957042875075146

/-! ## A331638.P6934783802346604384

`A333483(A189832(n+1))`
-/

namespace A331638.P6934783802346604384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333483 (A189832 (n + 1)).toNat

end

end A331638.P6934783802346604384

/-!
# A331639: Number of binary matrices with nonzero rows, a total of n ones and distinct columns each with the same number of ones and columns in decreasing lexicographic order.

The programs for A331639, there is no canonical definition to state claims against.
-/

/-! ## A331639.P9476939378540702104

`∑{d}[n+1, A331277(C((n+1)/#+#+1, 2)+#)]`
-/

namespace A331639.P9476939378540702104
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A331277 (Nat.choose (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ) + (d : ℚ) + 1)).toNat 2 + d)

end

end A331639.P9476939378540702104

/-!
# A331640: Number of binary matrices with n columns and any number of distinct nonzero rows with 2 ones in every column.

The programs for A331640, there is no canonical definition to state claims against.
-/

/-! ## A331640.P5713902897258238265

`A331567(∑[n+2]+3)`
-/

namespace A331640.P5713902897258238265
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331567 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A331640.P5713902897258238265

/-!
# A331641: Number of binary matrices with n columns and any number of distinct nonzero rows with 3 ones in every column.

The programs for A331641, there is no canonical definition to state claims against.
-/

/-! ## A331641.P480330606572721973

`A331567(A167614(n+2))`
-/

namespace A331641.P480330606572721973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331567 (A167614 (n + 2)).toNat

end

end A331641.P480330606572721973

/-!
# A331642: Number of binary matrices with 5 columns and any number of distinct nonzero rows with n ones in every column.

The programs for A331642, there is no canonical definition to state claims against.
-/

/-! ## A331642.P5023054601559342966

`A331567(A000217(n+6)-6)`
-/

namespace A331642.P5023054601559342966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331567 (A000217 (n + 6) - 6).toNat

end

end A331642.P5023054601559342966

/-!
# A331643: Number of binary matrices with distinct nonzero rows, a total of n ones and each column with the same number of ones.

The programs for A331643, there is no canonical definition to state claims against.
-/

/-! ## A331643.P16191328872170462171

`∑{d}[n+1, A331567(C((n+1)/#+#+1, 2)+#)]`
-/

namespace A331643.P16191328872170462171
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A331567 (Nat.choose (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ) + (d : ℚ) + 1)).toNat 2 + d)

end

end A331643.P16191328872170462171

/-!
# A331644: Number of nonnegative integer matrices with n columns and any number of distinct nonzero rows with column sums 2.

The programs for A331644, there is no canonical definition to state claims against.
-/

/-! ## A331644.P13380543020469867405

`A331568(∑[n+2]+3)`
-/

namespace A331644.P13380543020469867405
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331568 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A331644.P13380543020469867405

/-!
# A331645: Number of nonnegative integer matrices with n columns and any number of distinct nonzero rows with column sums 3.

The programs for A331645, there is no canonical definition to state claims against.
-/

/-! ## A331645.P16750223234908321

`A331568(eq[3, col(n)])`
-/

namespace A331645.P16750223234908321
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331568 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A331645.P16750223234908321

/-!
# A331646: Number of nonnegative integer matrices with 2 columns and any number of distinct nonzero rows with column sums n.

The programs for A331646, there is no canonical definition to state claims against.
-/

/-! ## A331646.P11796356539424640032

`A331711(n)+A331706(n)`
-/

namespace A331646.P11796356539424640032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331711 n + A331706 n

end

end A331646.P11796356539424640032

/-! ## A331646.P4708875644022090690

`A032020(n)+2*A331706(n)`
-/

namespace A331646.P4708875644022090690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032020 n + 2 * A331706 n

end

end A331646.P4708875644022090690

/-! ## A331646.P425515106475748041

`2*A331711(n)-A032020(n)`
-/

namespace A331646.P425515106475748041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A331711 n - A032020 n

end

end A331646.P425515106475748041

/-! ## A331646.P9739909149224227315

`A331706(n)+A011782(n)+A331706(n)-A261982(n)`
-/

namespace A331646.P9739909149224227315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331706 n + (A011782 n + (A331706 n - A261982 n))

end

end A331646.P9739909149224227315

/-! ## A331646.P3602582538783709124

`A004273(A032058(n))+2*A331706(n)`
-/

namespace A331646.P3602582538783709124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 (A032058 n).toNat + 2 * A331706 n

end

end A331646.P3602582538783709124

/-!
# A331647: Number of nonnegative integer matrices with 3 columns and any number of distinct nonzero rows with column sums n.

The programs for A331647, there is no canonical definition to state claims against.
-/

/-! ## A331647.P14494044655257144602

`A331568(∑[n+3]+n+3)`
-/

namespace A331647.P14494044655257144602
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331568 (∑ j ∈ Finset.range (n + 1), f1 j + (n + 3))

end

end A331647.P14494044655257144602

/-! ## A331647.P17616568652071661796

`record[gcd(A331161(n+4), A331568(n))]`
-/

namespace A331647.P17616568652071661796
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A331161 (n + 4)) (A331568 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A331647.P17616568652071661796

/-!
# A331648: Number of nonnegative integer matrices with distinct nonzero rows, total sum n and columns with equal sums.

The programs for A331648, there is no canonical definition to state claims against.
-/

/-! ## A331648.P16646057632745290078

`A030352(∏[∏[∏{e}[n+1, #+1]]])`
-/

namespace A331648.P16646057632745290078
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f3 n), (Nat.factorization (f3 n) p + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030352 (∏ j ∈ Finset.range (n + 1), f1 j)

end

end A331648.P16646057632745290078

/-!
# A331649: Number of binary matrices with n distinct columns and any number of distinct nonzero rows with 2 ones in every column and columns in decreasing lexicographic order.

The programs for A331649, there is no canonical definition to state claims against.
-/

/-! ## A331649.P12384870763787611937

`A331569(∑[n+2]+3)`
-/

namespace A331649.P12384870763787611937
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331569 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A331649.P12384870763787611937

/-!
# A331650: Number of binary matrices with n distinct columns and any number of distinct nonzero rows with 4 ones in every column and columns in decreasing lexicographic order.

The programs for A331650, there is no canonical definition to state claims against.
-/

/-! ## A331650.P8678210628229404203

`A331569(eq[4, col(n)])`
-/

namespace A331650.P8678210628229404203
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331569 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A331650.P8678210628229404203

/-!
# A331651: Number of binary matrices with distinct nonzero rows, a total of n ones and distinct columns each with the same number of ones and columns in decreasing lexicographic order.

The programs for A331651, there is no canonical definition to state claims against.
-/

/-! ## A331651.P6624830169189910126

`∑{d}[n+1, A331569(C((n+1)/#+#+1, 2)+#)]`
-/

namespace A331651.P6624830169189910126
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A331569 (Nat.choose (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ) + (d : ℚ) + 1)).toNat 2 + d)

end

end A331651.P6624830169189910126

/-! ## A331651.P14714375274084657783

`A128520(A035522(n))`
-/

namespace A331651.P14714375274084657783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128520 (A035522 n).toNat

end

end A331651.P14714375274084657783

/-!
# A331652: Number of binary matrices with n columns and any number of distinct nonzero rows with 4 ones in every column and columns in nonincreasing lexicographic order.

The programs for A331652, there is no canonical definition to state claims against.
-/

/-! ## A331652.P10166704190436248028

`A331571(A155212(n)+12)`
-/

namespace A331652.P10166704190436248028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331571 (A155212 n + 12).toNat

end

end A331652.P10166704190436248028

/-!
# A331653: Number of binary matrices with distinct nonzero rows, a total of n ones and each column with the same number of ones and columns in nonincreasing lexicographic order.

The programs for A331653, there is no canonical definition to state claims against.
-/

/-! ## A331653.P17029475729459795103

`∑{d}[n+1, A331571(C((n+1)/#+#+1, 2)+#)]`
-/

namespace A331653.P17029475729459795103
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A331571 (Nat.choose (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ) + (d : ℚ) + 1)).toNat 2 + d)

end

end A331653.P17029475729459795103

/-!
# A331655: Number of binary matrices with n distinct columns and any number of distinct nonzero rows with 4 ones in every column and rows in decreasing lexicographic order.

The programs for A331655, there is no canonical definition to state claims against.
-/

/-! ## A331655.P16172920508995783192

`A331039(eq[4, A002262(n)])`
-/

namespace A331655.P16172920508995783192
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331039 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A331655.P16172920508995783192

/-!
# A331656: a(n) = Sum_{k=0..n} binomial(n,k) * binomial(n+k,k) * n^k.

The programs for A331656, the canonical program `A331656.P15555317250991655641` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A331656 has offset 0).

The definition of A331656 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, C(n, #)*C(n+#, #)*n^#]` (program `A331656.P15555317250991655641`, by `A331656.P15555317250991655641.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A331656.P15555317250991655641

`∑{#}[n, C(n, #)*C(n+#, #)*n^#]`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A331656

/-- `∑{#}[n, C(n, #)*C(n+#, #)*n^#]` -/
def P15555317250991655641.Spec : Prop :=
  ∀ n, (P15555317250991655641.a n : ℤ) = A331656 n

theorem P15555317250991655641.correct : P15555317250991655641.Spec := by
  intro n
  simp only [A331656]

end A331656

/-! ## A331656.P12303467557006367172

`A335333(∑[4*n])`
-/

namespace A331656.P12303467557006367172
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335333 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A331656.P12303467557006367172

namespace A331656

/-- `A335333(∑[4*n])` -/
def P12303467557006367172.Spec : Prop :=
  ∀ n, P12303467557006367172.a n = A331656 n

end A331656

/-! ## A331656.P15754133528328336728

`record[A003982(n)*A335333(n)]`
-/

namespace A331656.P15754133528328336728
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A335333 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A331656.P15754133528328336728

namespace A331656

/-- `record[A003982(n)*A335333(n)]` -/
def P15754133528328336728.Spec : Prop :=
  ∀ n, P15754133528328336728.a n = A331656 n

end A331656

/-! ## A331656.P14261778842025739635

`record[A335333(gcd(n, A114327(n)))]`
-/

namespace A331656.P14261778842025739635
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335333 (Int.gcd (n : ℤ) (A114327 n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A331656.P14261778842025739635

namespace A331656

/-- `record[A335333(gcd(n, A114327(n)))]` -/
def P14261778842025739635.Spec : Prop :=
  ∀ n, P14261778842025739635.a n = A331656 n

end A331656

/-!
# A331657: a(n) = Sum_{k=0..n} (-1)^(n - k) * binomial(n,k) * binomial(n+k,k) * n^k.

The programs for A331657, the canonical program `A331657.P8954085100358490844` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A331657 has offset 0).

The definition of A331657 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A331657.anchor (n : ℕ) : (A331657 n : ℚ) = ∑ k ∈ Finset.range (n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (Nat.choose (n + k) k : ℚ) * (n ^ k : ℚ)` in `Proof.A331.A331657`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A331657.P15305535906126400916

`∑{#}[n, C(n, #)²*n^#*(n-1)^(n-#)]`
-/

namespace A331657.P15305535906126400916
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k ^ 2 * n ^ k : ℚ) * ((n : ℤ) - 1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ)

end

end A331657.P15305535906126400916

namespace A331657

/-- `∑{#}[n, C(n, #)²*n^#*(n-1)^(n-#)]` -/
def P15305535906126400916.Spec : Prop :=
  ∀ n, P15305535906126400916.a n = (A331657 n : ℚ)

end A331657

/-! ## A331657.P8954085100358490844

`∑{#}[n, (-1)^(n-#)*C(n, #)*C(n+#, #)*n^#]`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A331657

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*C(n+#, #)*n^#]` -/
def P8954085100358490844.Spec : Prop :=
  ∀ n, P8954085100358490844.a n = (A331657 n : ℚ)

end A331657

/-! ## A331657.P8562418002700648440

`A335333(2*n²)`
-/

namespace A331657.P8562418002700648440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335333 (2 * n ^ 2)

end

end A331657.P8562418002700648440

namespace A331657

/-- `A335333(2*n²)` -/
def P8562418002700648440.Spec : Prop :=
  ∀ n, P8562418002700648440.a n = A331657 n

end A331657

/-!
# A331658: E.g.f.: exp(x/(1 - 2*x)) / (1 - x).

The programs for A331658, the canonical program `A331658.P15877539873757592962` is in `Seq.B001.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A331658 has offset 0).

The definition of A331658 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A331658.P15877539873757592962

`∑{#}[n, C(n, #)*#!*A025168(n-#)]`

The canonical program, it is in `Seq.B001.C013`.
-/

namespace A331658

/-- `∑{#}[n, C(n, #)*#!*A025168(n-#)]` -/
def P15877539873757592962.Spec : Prop :=
  ∀ n, P15877539873757592962.a n = A331658 n

theorem P15877539873757592962.correct : P15877539873757592962.Spec := by
  intro n
  simp only [A331658]

end A331658

/-! ## A331658.P13474969808784442771

`∑{#}[n, C(n, #)²*#!*A000262(n-#)]`
-/

namespace A331658.P13474969808784442771
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k ^ 2 * Nat.factorial k : ℤ) * A000262 (n - k)

end

end A331658.P13474969808784442771

namespace A331658

/-- `∑{#}[n, C(n, #)²*#!*A000262(n-#)]` -/
def P13474969808784442771.Spec : Prop :=
  ∀ n, P13474969808784442771.a n = A331658 n

end A331658

/-! ## A331658.P10160808280854664236

`A025168(n)+a(n-1)*n` with `a(0)=1`
-/

namespace A331658.P10160808280854664236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A025168 n + a (n - 1) * (n : ℤ)

end

end A331658.P10160808280854664236

namespace A331658

/-- `A025168(n)+a(n-1)*n` -/
def P10160808280854664236.Spec : Prop :=
  ∀ n, P10160808280854664236.a n = A331658 n

end A331658

/-! ## A331658.P2967568761806467813

`A341033(A055998(n+1))+n*a(n-1)` with `a(0)=1`
-/

namespace A331658.P2967568761806467813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A341033 (A055998 (n + 1)).toNat + (n : ℤ) * a (n - 1)

end

end A331658.P2967568761806467813

namespace A331658

/-- `A341033(A055998(n+1))+n*a(n-1)` -/
def P2967568761806467813.Spec : Prop :=
  ∀ n, P2967568761806467813.a n = A331658 n

end A331658

/-!
# A331660: E.g.f. A(x) satisfies: d/dx A(x) = 1 + (1/(1 - x)) * A(x/(1 - x)).

The programs for A331660, there is no canonical definition to state claims against.
-/

/-! ## A331660.P10362137735056502511

`A235027(A120733(n)-A054861(n))`
-/

namespace A331660.P10362137735056502511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235027 (A120733 n - A054861 n).toNat

end

end A331660.P10362137735056502511

/-! ## A331660.P6728375278071915363

`A034448(or(A351053(n), A357204(n)))`
-/

namespace A331660.P6728375278071915363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034448 (Int.lor (A351053 n) (A357204 n)).toNat

end

end A331660.P6728375278071915363

/-!
# A331661: E.g.f. A(x) satisfies: d/dx A(x) = 1 + (1/(1 + x)) * A(x/(1 + x)).

The programs for A331661, there is no canonical definition to state claims against.
-/

/-! ## A331661.P16446745902715699208

`A109506(A327071(n)+A213074(n+2))`
-/

namespace A331661.P16446745902715699208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109506 (A327071 n + A213074 (n + 2)).toNat

end

end A331661.P16446745902715699208

/-!
# A331662: Odd composite numbers k such that the divisors of the binary reversal of k (A030101) are the binary reversals of the divisors of k.

The programs for A331662, there is no canonical definition to state claims against.
-/

/-! ## A331662.P2984132818155631649

`∩[A161957(n+1), A177713(n+1)]`
-/

namespace A331662.P2984132818155631649
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161957 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177713 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A331662.P2984132818155631649

/-! ## A331662.P9831403766072032542

`∩[A161957(n+1), A180366(n+1)]`
-/

namespace A331662.P9831403766072032542
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161957 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180366 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A331662.P9831403766072032542

/-! ## A331662.P4282224025116199050

`∩[A161957(n+1), A261614(n+1)]`
-/

namespace A331662.P4282224025116199050
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161957 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261614 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A331662.P4282224025116199050

/-! ## A331662.P3690624946042796532

`∩[A161957(n+1), A327907(n+1)]`
-/

namespace A331662.P3690624946042796532
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161957 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327907 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A331662.P3690624946042796532

/-! ## A331662.P15417048342466524301

`∩[A161957(n+1), A392500(n+1)]`
-/

namespace A331662.P15417048342466524301
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161957 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392500 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A331662.P15417048342466524301

/-!
# A331663: Odd composite numbers k with at least one divisor that is not a binary palindrome (A006995) such that the divisors of the binary reversal of k (A030101) are the binary reversals of the divisors of k.

The programs for A331663, there is no canonical definition to state claims against.
-/

/-! ## A331663.P13673747581887091665

`filter[A331662(1+n), A178226(#)]`
-/

namespace A331663.P13673747581887091665
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331662 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A178226 (f1 j).toNat = 1) n)

end

end A331663.P13673747581887091665

/-! ## A331663.P14092523182307840660

`∩[A164861(n+1), A331662(n+1)]`
-/

namespace A331663.P14092523182307840660
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164861 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331662 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A331663.P14092523182307840660

/-! ## A331663.P18233467820695404863

`∩[A057891(n+1), A331662(n+1)]`
-/

namespace A331663.P18233467820695404863
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057891 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331662 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A331663.P18233467820695404863

/-! ## A331663.P7531193597393399372

`∩[A154809(n+1), A331662(n+1)]`
-/

namespace A331663.P7531193597393399372
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154809 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331662 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A331663.P7531193597393399372

/-!
# A331665: Numbers k with a record number of divisors d < sqrt(k) such that d + k/d is prime.

The programs for A331665, there is no canonical definition to state claims against.
-/

/-! ## A331665.P16129289358022456196

`record[∏{p}[A202727(n+1), #]]`
-/

namespace A331665.P16129289358022456196
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202727 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n).natAbs, p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A331665.P16129289358022456196

/-! ## A331665.P4689074286283502115

`record[A007947(A202727(n+1))]`
-/

namespace A331665.P4689074286283502115
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (A202727 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A331665.P4689074286283502115

/-! ## A331665.P11943607276325856625

`record[∏{p}[A067846(A202728(n+1)), #]]`
-/

namespace A331665.P11943607276325856625
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067846 (A202728 (n + 1)).toNat

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n).natAbs, p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A331665.P11943607276325856625

/-!
# A331667: Numbers m with a divisor d such that tau(d)^d = m.

The programs for A331667, there is no canonical definition to state claims against.
-/

/-! ## A331667.P9785418901002989809

`A236284(A162954(n+1))`
-/

namespace A331667.P9785418901002989809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236284 (A162954 (n + 1)).toNat

end

end A331667.P9785418901002989809

/-! ## A331667.P46877135594452037

`A162953(A162953(n+1))^A162954(n+1)`
-/

namespace A331667.P46877135594452037
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A162953 (A162953 (n + 1)).toNat : ℚ) ^ (A162954 (n + 1) : ℤ)

end

end A331667.P46877135594452037

/-!
# A331668: Numbers m with a divisor d such that tau(d) * sigma(d) = m.

The programs for A331668, there is no canonical definition to state claims against.
-/

/-! ## A331668.P5327154586617435950

`A064840(eq[A008611(n), A325799(n+1)])`
-/

namespace A331668.P5327154586617435950
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008611 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325799 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064840 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A331668.P5327154586617435950

/-!
# A331669: List of distinct numbers that occur in A318366 (the Dirichlet convolution square of bigomega).

The programs for A331669, there is no canonical definition to state claims against.
-/

/-! ## A331669.P8748319136005908498

`lt[0, char[A322375(n+1)]]`
-/

namespace A331669.P8748319136005908498
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322375 (n + 1)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A331669.P8748319136005908498

/-! ## A331669.P6676077276945105318

`record[floor(A000203(n+1)-A036469(n)^(1/2))]`
-/

namespace A331669.P6676077276945105318
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A000203 (n + 1) : ℝ) - (A036469 n : ℝ) ^ ((1 : ℚ) / 2 : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A331669.P6676077276945105318

/-! ## A331669.P2450222008742775938

`record[A318366(2*n+3)]%A147557(3*n+5)`
-/

namespace A331669.P2450222008742775938
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318366 (2 * n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) (A147557 (3 * n + 5))

end

end A331669.P2450222008742775938

/-!
# A331670: First step in Recamán's sequence (A005132) at which there are n consecutive addition steps in a row.

The programs for A331670, there is no canonical definition to state claims against.
-/

/-! ## A331670.P14966452739445932939

`A390717(n+1)-n`
-/

namespace A331670.P14966452739445932939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390717 (n + 1) - (n : ℤ)

end

end A331670.P14966452739445932939

/-! ## A331670.P7910670158480038003

`A390768(A000079(n))+A390717(n+1)`
-/

namespace A331670.P7910670158480038003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390768 (A000079 n).toNat + A390717 (n + 1)

end

end A331670.P7910670158480038003

/-!
# A331671: Number of Pythagorean triangles with sum of legs n.

The programs for A331671, the canonical program `A331671.P18037085691263201688` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A331671 has offset 1).

The definition of A331671 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A331671.P18037085691263201688

`∑{d}[1+n, A330174(#)]`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A331671

/-- `∑{d}[1+n, A330174(#)]` -/
def P18037085691263201688.Spec : Prop :=
  ∀ n, P18037085691263201688.a n = A331671 (n + 1)

theorem P18037085691263201688.correct : P18037085691263201688.Spec := by
  intro n
  simp only [A331671, Nat.add_sub_cancel]

end A331671

/-! ## A331671.P16789536318398183308

`Δ[fp[A198390(n+1)]]`
-/

namespace A331671.P16789536318398183308
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198390 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A331671.P16789536318398183308

namespace A331671

/-- `Δ[fp[A198390(n+1)]]` -/
def P16789536318398183308.Spec : Prop :=
  ∀ n, P16789536318398183308.a n = A331671 (n + 1)

end A331671

/-! ## A331671.P17315036520543371750

`A082523(2*(1+n))/2`
-/

namespace A331671.P17315036520543371750
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A082523 (2 * (1 + n)) : ℚ) / 2

end

end A331671.P17315036520543371750

namespace A331671

/-- `A082523(2*(1+n))/2` -/
def P17315036520543371750.Spec : Prop :=
  ∀ n, P17315036520543371750.a n = (A331671 (n + 1) : ℚ)

end A331671

/-! ## A331671.P7064177614580791118

`(A082523(2*(n+1))*(n+1))%(2*n+1)`
-/

namespace A331671.P7064177614580791118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A082523 (2 * (n + 1)) * (n + 1 : ℤ)) (2 * n + 1 : ℤ)

end

end A331671.P7064177614580791118

namespace A331671

/-- `(A082523(2*(n+1))*(n+1))%(2*n+1)` -/
def P7064177614580791118.Spec : Prop :=
  ∀ n, P7064177614580791118.a n = A331671 (n + 1)

end A331671

/-! ## A331671.P9957935206671382406

`A004526(A082523(2*(n+1)))`
-/

namespace A331671.P9957935206671382406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A082523 (2 * (n + 1))).toNat

end

end A331671.P9957935206671382406

namespace A331671

/-- `A004526(A082523(2*(n+1)))` -/
def P9957935206671382406.Spec : Prop :=
  ∀ n, P9957935206671382406.a n = A331671 (n + 1)

end A331671

/-! ## A331671.P12772435409880202571

`A001221(A082523(2*(n+1))!)`
-/

namespace A331671.P12772435409880202571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (Nat.factorial (A082523 (2 * (n + 1))).toNat)

end

end A331671.P12772435409880202571

namespace A331671

/-- `A001221(A082523(2*(n+1))!)` -/
def P12772435409880202571.Spec : Prop :=
  ∀ n, P12772435409880202571.a n = A331671 (n + 1)

end A331671

/-! ## A331671.P15833546902388570713

`A374061(A140215(n+1))`
-/

namespace A331671.P15833546902388570713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374061 (A140215 (n + 1)).toNat

end

end A331671.P15833546902388570713

namespace A331671

/-- `A374061(A140215(n+1))` -/
def P15833546902388570713.Spec : Prop :=
  ∀ n, P15833546902388570713.a n = A331671 (n + 1)

end A331671

/-! ## A331671.P13057631139051664165

`A374061((n+1)²)`
-/

namespace A331671.P13057631139051664165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374061 ((n + 1) ^ 2)

end

end A331671.P13057631139051664165

namespace A331671

/-- `A374061((n+1)²)` -/
def P13057631139051664165.Spec : Prop :=
  ∀ n, P13057631139051664165.a n = A331671 (n + 1)

end A331671

/-! ## A331671.P11657778093576684513

`floor(A259829((n+1)²)/2)`
-/

namespace A331671.P11657778093576684513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A259829 ((n + 1) ^ 2) : ℚ) / 2⌋

end

end A331671.P11657778093576684513

namespace A331671

/-- `floor(A259829((n+1)²)/2)` -/
def P11657778093576684513.Spec : Prop :=
  ∀ n, P11657778093576684513.a n = A331671 (n + 1)

end A331671

/-! ## A331671.P2701230975128236522

`A180192(A259829(n*(n+2)+1))`
-/

namespace A331671.P2701230975128236522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180192 (A259829 (n * (n + 2) + 1)).toNat

end

end A331671.P2701230975128236522

namespace A331671

/-- `A180192(A259829(n*(n+2)+1))` -/
def P2701230975128236522.Spec : Prop :=
  ∀ n, P2701230975128236522.a n = A331671 (n + 1)

end A331671

/-!
# A331672: Sum of all base-n numbers with digit sum n and length at most n.

The programs for A331672, the canonical program `A331672.P5528915552568433842` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A331672 has offset 2).

The definition of A331672 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A331672.P17526502844988434402

`A048775(n+1)*A023037(n+2)`
-/

namespace A331672.P17526502844988434402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048775 (n + 1) * A023037 (n + 2)

end

end A331672.P17526502844988434402

namespace A331672

/-- `A048775(n+1)*A023037(n+2)` -/
def P17526502844988434402.Spec : Prop :=
  ∀ n, P17526502844988434402.a n = A331672 (n + 2)

end A331672

/-! ## A331672.P5528915552568433842

`(C(2*(n+2)-1, n+2)-(n+2))*((n+2)^(n+2)-1)/(n+1)`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A331672

/-- `(C(2*(n+2)-1, n+2)-(n+2))*((n+2)^(n+2)-1)/(n+1)` -/
def P5528915552568433842.Spec : Prop :=
  ∀ n, P5528915552568433842.a n = (A331672 (n + 2) : ℚ)

end A331672

/-! ## A331672.P8544711312475567937

`A144657(n+1)/2*A023037(n+2)`
-/

namespace A331672.P8544711312475567937
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A144657 (n + 1) : ℚ) / 2 * (A023037 (n + 2) : ℚ)

end

end A331672.P8544711312475567937

namespace A331672

/-- `A144657(n+1)/2*A023037(n+2)` -/
def P8544711312475567937.Spec : Prop :=
  ∀ n, P8544711312475567937.a n = (A331672 (n + 2) : ℚ)

end A331672

/-! ## A331672.P16850032660718523253

`∑[∑[A225015(n+2)]]*A023037(n+2)`
-/

namespace A331672.P16850032660718523253
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225015 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A023037 (n + 2)

end

end A331672.P16850032660718523253

namespace A331672

/-- `∑[∑[A225015(n+2)]]*A023037(n+2)` -/
def P16850032660718523253.Spec : Prop :=
  ∀ n, P16850032660718523253.a n = A331672 (n + 2)

end A331672

/-! ## A331672.P16024347230268181292

`∑[Δ[A010763(n)]-1]*A023037(n+2)`
-/

namespace A331672.P16024347230268181292
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010763 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A023037 (n + 2)

end

end A331672.P16024347230268181292

namespace A331672

/-- `∑[Δ[A010763(n)]-1]*A023037(n+2)` -/
def P16024347230268181292.Spec : Prop :=
  ∀ n, P16024347230268181292.a n = A331672 (n + 2)

end A331672

/-!
# A331677: a(n) is the difference between the number of primes smaller than prime(n) (i.e., n-1) and greater than prime(n) but less than 2*prime(n).

The programs for A331677, the canonical program `A331677.P6402599086706022467` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A331677 has offset 1).

The definition of A331677 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A331677.P9702342137378153656

`A334051(n+1)-1`
-/

namespace A331677.P9702342137378153656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334051 (n + 1) - 1

end

end A331677.P9702342137378153656

namespace A331677

/-- `A334051(n+1)-1` -/
def P9702342137378153656.Spec : Prop :=
  ∀ n, P9702342137378153656.a n = A331677 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9702342137378153656.correct : P9702342137378153656.Spec := by
  sequence_tactic Tactics.unfold_references [A331677] [A331677.P9702342137378153656.a, A331677.P6402599086706022467.a] [A020900, A020900.P12967914466540950521.a, A334051, A334051.P2829152517033935229.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A100484, A100484.P9678625670825099636.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a] {features := ["choose"]}

end A331677

/-! ## A331677.P8782749264935814350

`n-A070046(n+1)`
-/

namespace A331677.P8782749264935814350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A070046 (n + 1)

end

end A331677.P8782749264935814350

namespace A331677

/-- `n-A070046(n+1)` -/
def P8782749264935814350.Spec : Prop :=
  ∀ n, P8782749264935814350.a n = A331677 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8782749264935814350.correct : P8782749264935814350.Spec := by
  sequence_tactic Tactics.unfold_references [A331677] [A331677.P8782749264935814350.a, A331677.P6402599086706022467.a] [A020900, A020900.P12967914466540950521.a, A070046, A070046.P5794988103684771228.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A063124, A063124.P9970457058300728251.a, A100484, A100484.P9678625670825099636.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a] {features := ["choose"]}

end A331677

/-! ## A331677.P6402599086706022467

`2*(n+1)-1-A020900(n+1)`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A331677

/-- `2*(n+1)-1-A020900(n+1)` -/
def P6402599086706022467.Spec : Prop :=
  ∀ n, P6402599086706022467.a n = A331677 (n + 1)

theorem P6402599086706022467.correct : P6402599086706022467.Spec := by
  intro n
  simp only [A331677, Nat.add_sub_cancel]

end A331677

/-! ## A331677.P4333908051949429105

`2*(n+1)-1-A000720(2*A000040(n+1))`
-/

namespace A331677.P4333908051949429105
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * (n + 1) : ℤ) - 1 - A000720 (2 * A000040 (n + 1)).toNat

end

end A331677.P4333908051949429105

namespace A331677

/-- `2*(n+1)-1-A000720(2*A000040(n+1))` -/
def P4333908051949429105.Spec : Prop :=
  ∀ n, P4333908051949429105.a n = A331677 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4333908051949429105.correct : P4333908051949429105.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A331677] [A331677.P4333908051949429105.a, A331677.P6402599086706022467.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A020900, A020900.P12967914466540950521.a, A100484, A100484.P9678625670825099636.a]

end A331677

/-! ## A331677.P9734910374318404658

`1-A063124(n+1)+n`
-/

namespace A331677.P9734910374318404658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A063124 (n + 1) + (n : ℤ)

end

end A331677.P9734910374318404658

namespace A331677

/-- `1-A063124(n+1)+n` -/
def P9734910374318404658.Spec : Prop :=
  ∀ n, P9734910374318404658.a n = A331677 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9734910374318404658.correct : P9734910374318404658.Spec := by
  sequence_tactic Tactics.unfold_references [A331677] [A331677.P9734910374318404658.a, A331677.P6402599086706022467.a] [A020900, A020900.P12967914466540950521.a, A063124, A063124.P9970457058300728251.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A100484, A100484.P9678625670825099636.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a] {features := ["choose"]}

end A331677

/-! ## A331677.P12435786122215040105

`A023443(A334051(n+1))`
-/

namespace A331677.P12435786122215040105
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A334051 (n + 1)).toNat

end

end A331677.P12435786122215040105

namespace A331677

/-- `A023443(A334051(n+1))` -/
def P12435786122215040105.Spec : Prop :=
  ∀ n, P12435786122215040105.a n = A331677 (n + 1)

end A331677

/-! ## A331677.P11929005240922055018

`A016789(n)-A298862(n+1)`
-/

namespace A331677.P11929005240922055018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016789 n - A298862 (n + 1)

end

end A331677.P11929005240922055018

namespace A331677

/-- `A016789(n)-A298862(n+1)` -/
def P11929005240922055018.Spec : Prop :=
  ∀ n, P11929005240922055018.a n = A331677 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11929005240922055018.correct : P11929005240922055018.Spec := by
  sequence_tactic Tactics.unfold_references [A331677] [A331677.P11929005240922055018.a, A331677.P6402599086706022467.a] [A016789, A016789.P8277564872725303677.a, A020900, A020900.P12967914466540950521.a, A298862, A298862.P14753104302812009481.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A100484, A100484.P9678625670825099636.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a] {features := ["choose"]}

end A331677

/-! ## A331677.P3387086567187399795

`A246514(n+1)-A014689(n+1)`
-/

namespace A331677.P3387086567187399795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246514 (n + 1) - A014689 (n + 1)

end

end A331677.P3387086567187399795

namespace A331677

/-- `A246514(n+1)-A014689(n+1)` -/
def P3387086567187399795.Spec : Prop :=
  ∀ n, P3387086567187399795.a n = A331677 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3387086567187399795.correct : P3387086567187399795.Spec := by
  sequence_tactic Tactics.unfold_references [A331677] [A331677.P3387086567187399795.a, A331677.P6402599086706022467.a] [A014689, A014689.P6286543075765329050.a, A020900, A020900.P12967914466540950521.a, A246514, A246514.P626080667968607195.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A100484, A100484.P9678625670825099636.a] {features := ["choose"]}

end A331677

/-! ## A331677.P10855499044288520974

`A246514(n+1)-(A065890(n+1)+1)`
-/

namespace A331677.P10855499044288520974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246514 (n + 1) - (A065890 (n + 1) + 1)

end

end A331677.P10855499044288520974

namespace A331677

/-- `A246514(n+1)-(A065890(n+1)+1)` -/
def P10855499044288520974.Spec : Prop :=
  ∀ n, P10855499044288520974.a n = A331677 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10855499044288520974.correct : P10855499044288520974.Spec := by
  sequence_tactic Tactics.unfold_references [A331677] [A331677.P10855499044288520974.a, A331677.P6402599086706022467.a] [A020900, A020900.P12967914466540950521.a, A065890, A065890.P15936493256530540462.a, A246514, A246514.P626080667968607195.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A014689, A014689.P6286543075765329050.a, A100484, A100484.P9678625670825099636.a] {features := ["choose"]}

end A331677

/-! ## A331677.P10501082548039101972

`A317440(n+1)-(A020900(n+1)+1)`
-/

namespace A331677.P10501082548039101972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317440 (n + 1) - (A020900 (n + 1) + 1)

end

end A331677.P10501082548039101972

namespace A331677

/-- `A317440(n+1)-(A020900(n+1)+1)` -/
def P10501082548039101972.Spec : Prop :=
  ∀ n, P10501082548039101972.a n = A331677 (n + 1)

end A331677

/-! ## A331677.P14207330483148066244

`A065897(n+1)-2*A014689(n+1)`
-/

namespace A331677.P14207330483148066244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065897 (n + 1) - 2 * A014689 (n + 1)

end

end A331677.P14207330483148066244

namespace A331677

/-- `A065897(n+1)-2*A014689(n+1)` -/
def P14207330483148066244.Spec : Prop :=
  ∀ n, P14207330483148066244.a n = A331677 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14207330483148066244.correct : P14207330483148066244.Spec := by
  sequence_tactic Tactics.unfold_references [A331677] [A331677.P14207330483148066244.a, A331677.P6402599086706022467.a] [A014689, A014689.P6286543075765329050.a, A020900, A020900.P12967914466540950521.a, A065897, A065897.P7299211329886055703.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A100484, A100484.P9678625670825099636.a] {features := ["choose"]}

end A331677

/-! ## A331677.P7053931185543648366

`n-(A020900(n+1)+A001478(n+1))`
-/

namespace A331677.P7053931185543648366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (A020900 (n + 1) + A001478 (n + 1))

end

end A331677.P7053931185543648366

namespace A331677

/-- `n-(A020900(n+1)+A001478(n+1))` -/
def P7053931185543648366.Spec : Prop :=
  ∀ n, P7053931185543648366.a n = A331677 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7053931185543648366.correct : P7053931185543648366.Spec := by
  sequence_tactic Tactics.unfold_references [A331677] [A331677.P7053931185543648366.a, A331677.P6402599086706022467.a] [A001478, A001478.P11279598861711037921.a, A020900, A020900.P12967914466540950521.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A100484, A100484.P9678625670825099636.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a] {features := ["choose"]}

end A331677

/-! ## A331677.P11409764659958047899

`A246514(n+1)-A006093(n+1)+n`
-/

namespace A331677.P11409764659958047899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246514 (n + 1) - A006093 (n + 1) + (n : ℤ)

end

end A331677.P11409764659958047899

namespace A331677

/-- `A246514(n+1)-A006093(n+1)+n` -/
def P11409764659958047899.Spec : Prop :=
  ∀ n, P11409764659958047899.a n = A331677 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11409764659958047899.correct : P11409764659958047899.Spec := by
  sequence_tactic Tactics.unfold_references [A331677] [A331677.P11409764659958047899.a, A331677.P6402599086706022467.a] [A006093, A006093.P2906174024863549003.a, A020900, A020900.P12967914466540950521.a, A246514, A246514.P626080667968607195.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A100484, A100484.P9678625670825099636.a] {features := ["choose"]}

end A331677

/-! ## A331677.P1246760348627927586

`A001478(A020900(n+1)+A001478(n+1))+n`
-/

namespace A331677.P1246760348627927586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001478 (A020900 (n + 1) + A001478 (n + 1)).toNat + (n : ℤ)

end

end A331677.P1246760348627927586

namespace A331677

/-- `A001478(A020900(n+1)+A001478(n+1))+n` -/
def P1246760348627927586.Spec : Prop :=
  ∀ n, P1246760348627927586.a n = A331677 (n + 1)

end A331677

/-! ## A331677.P3228165451246718164

`n-A056171(A100484(n+1))`
-/

namespace A331677.P3228165451246718164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A056171 (A100484 (n + 1)).toNat

end

end A331677.P3228165451246718164

namespace A331677

/-- `n-A056171(A100484(n+1))` -/
def P3228165451246718164.Spec : Prop :=
  ∀ n, P3228165451246718164.a n = A331677 (n + 1)

end A331677

/-! ## A331677.P11077452139716026023

`n-A056171(A001747(n+2))`
-/

namespace A331677.P11077452139716026023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A056171 (A001747 (n + 2)).toNat

end

end A331677.P11077452139716026023

namespace A331677

/-- `n-A056171(A001747(n+2))` -/
def P11077452139716026023.Spec : Prop :=
  ∀ n, P11077452139716026023.a n = A331677 (n + 1)

end A331677

/-! ## A331677.P17861005992824803142

`n-A056171(A077017(n+2))`
-/

namespace A331677.P17861005992824803142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A056171 (A077017 (n + 2)).toNat

end

end A331677.P17861005992824803142

namespace A331677

/-- `n-A056171(A077017(n+2))` -/
def P17861005992824803142.Spec : Prop :=
  ∀ n, P17861005992824803142.a n = A331677 (n + 1)

end A331677

/-! ## A331677.P12404288317994430789

`n-A056171(2*A000040(n+1))`
-/

namespace A331677.P12404288317994430789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A056171 (2 * A000040 (n + 1)).toNat

end

end A331677.P12404288317994430789

namespace A331677

/-- `n-A056171(2*A000040(n+1))` -/
def P12404288317994430789.Spec : Prop :=
  ∀ n, P12404288317994430789.a n = A331677 (n + 1)

end A331677

/-! ## A331677.P17151772830323823850

`Δ[n²]-A000720(A059788(n+1))`
-/

namespace A331677.P17151772830323823850
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - A000720 (A059788 (n + 1)).toNat

end

end A331677.P17151772830323823850

namespace A331677

/-- `Δ[n²]-A000720(A059788(n+1))` -/
def P17151772830323823850.Spec : Prop :=
  ∀ n, P17151772830323823850.a n = A331677 (n + 1)

end A331677

/-! ## A331677.P8384850902929501722

`Δ[n²]-A099801(A006093(n+1))`
-/

namespace A331677.P8384850902929501722
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - A099801 (A006093 (n + 1)).toNat

end

end A331677.P8384850902929501722

namespace A331677

/-- `Δ[n²]-A099801(A006093(n+1))` -/
def P8384850902929501722.Spec : Prop :=
  ∀ n, P8384850902929501722.a n = A331677 (n + 1)

end A331677

/-!
# A331678: Number of lone-child-avoiding locally disjoint rooted trees whose leaves are integer partitions whose multiset union is an integer partition of n.

The programs for A331678, there is no canonical definition to state claims against.
-/

/-! ## A331678.P17073849328325372643

`∑[record[A001055(A193711(n+1))]]`
-/

namespace A331678.P17073849328325372643
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001055 (A193711 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A331678.P17073849328325372643

/-!
# A331679: Number of lone-child-avoiding locally disjoint rooted trees whose leaves are positive integers summing to n, with no two distinct leaves directly under the same vertex.

The programs for A331679, there is no canonical definition to state claims against.
-/

/-! ## A331679.P15709308797829352802

`A329396(A108742(n))`
-/

namespace A331679.P15709308797829352802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329396 (A108742 n).toNat

end

end A331679.P15709308797829352802

/-! ## A331679.P12881073567137246683

`A356137(A052817(n+1))`
-/

namespace A331679.P12881073567137246683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356137 (A052817 (n + 1)).toNat

end

end A331679.P12881073567137246683

/-!
# A331680: Number of lone-child-avoiding locally disjoint unlabeled rooted trees with n vertices.

The programs for A331680, there is no canonical definition to state claims against.
-/

/-! ## A331680.P11732112088819197542

`A137734(A001006(n))-A127682(n+1)`
-/

namespace A331680.P11732112088819197542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137734 (A001006 n).toNat - A127682 (n + 1)

end

end A331680.P11732112088819197542

/-! ## A331680.P10749298458082458076

`Δ[A000621(3^C(a(n-1), 68)+n)]` with `a(0)=0, a(1)=1`
-/

namespace A331680.P10749298458082458076
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  A000621 (3 ^ Nat.choose (f1 (n - 1)).toNat 68 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A331680.P10749298458082458076

/-! ## A331680.P1434114031231037371

`A319769(n)-∑[A174618(n+1)]`
-/

namespace A331680.P1434114031231037371
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174618 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319769 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A331680.P1434114031231037371

/-! ## A331680.P14089327100556743789

`or(A010054(A371513(n)), A320268(n+1))`
-/

namespace A331680.P14089327100556743789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A010054 (A371513 n).toNat) (A320268 (n + 1))

end

end A331680.P14089327100556743789

/-! ## A331680.P4920002540274651605

`A000007(A364467(3*n+2))+Δ[A000621(n+1)]`
-/

namespace A331680.P4920002540274651605
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000621 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 (A364467 (3 * n + 2)).toNat + (f1 (n + 1) - f1 n)

end

end A331680.P4920002540274651605

/-!
# A331681: One, two, and all numbers of the form 2^k * prime(j) where k > 0 and j already belongs to the sequence.

The programs for A331681, there is no canonical definition to state claims against.
-/

/-! ## A331681.P9399256817621342395

`∩[A320230(n+1), A331994(n+1)]`
-/

namespace A331681.P9399256817621342395
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320230 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331994 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A331681.P9399256817621342395

/-! ## A331681.P16841548600102780977

`∩[A331873(n+1), A331994(n+1)]`
-/

namespace A331681.P16841548600102780977
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331873 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331994 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A331681.P16841548600102780977

/-! ## A331681.P8706085059707552366

`∩[A331936(n+1), A331994(n+1)]`
-/

namespace A331681.P8706085059707552366
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331936 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331994 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A331681.P8706085059707552366

/-! ## A331681.P7567275012182963179

`∩[A324935(n+1), A331873(n+1)]`
-/

namespace A331681.P7567275012182963179
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324935 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331873 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A331681.P7567275012182963179

/-! ## A331681.P6604068883468181176

`∩[A324935(n+1), A331936(n+1)]`
-/

namespace A331681.P6604068883468181176
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324935 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331936 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A331681.P6604068883468181176

/-! ## A331681.P7788763681839311926

`∩[A316470(n+1), A331682(n+1)]`
-/

namespace A331681.P7788763681839311926
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316470 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331682 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A331681.P7788763681839311926

/-! ## A331681.P4976870573682898751

`∩[A331682(n+1), A331873(n+1)]`
-/

namespace A331681.P4976870573682898751
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331682 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331873 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A331681.P4976870573682898751

/-! ## A331681.P17458036832349672422

`∩[A331682(n+1), A331935(n+1)]`
-/

namespace A331681.P17458036832349672422
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331682 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331935 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A331681.P17458036832349672422

/-! ## A331681.P7158087666603466019

`∩[A331682(n+1), A331936(n+1)]`
-/

namespace A331681.P7158087666603466019
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331682 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331936 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A331681.P7158087666603466019

/-! ## A331681.P8611241561734632177

`∩[A331682(n+1), A331994(n+1)]`
-/

namespace A331681.P8611241561734632177
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331682 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331994 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A331681.P8611241561734632177

/-! ## A331681.P12743098754924444444

`∩[A250251(n+1), A331994(n+1)]`
-/

namespace A331681.P12743098754924444444
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250251 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331994 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A331681.P12743098754924444444

/-! ## A331681.P3909377174611578261

`∩[A306202(n+1), A331873(n+1)]`
-/

namespace A331681.P3909377174611578261
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306202 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331873 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A331681.P3909377174611578261

/-! ## A331681.P464723731830126631

`∩[A306202(n+1), A331936(n+1)]`
-/

namespace A331681.P464723731830126631
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306202 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331936 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A331681.P464723731830126631

/-!
# A331682: One and all numbers whose prime indices are pairwise coprime and already belong to the sequence, where a singleton is always considered to be coprime.

The programs for A331682, there is no canonical definition to state claims against.
-/

/-! ## A331682.P9541882440456221900

`∩[A306202(1+n), A316495(n+1)]`
-/

namespace A331682.P9541882440456221900
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306202 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316495 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A331682.P9541882440456221900

/-! ## A331682.P12487930705293249330

`record[A327389(A112689(A179772(n+1)))]`
-/

namespace A331682.P12487930705293249330
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327389 (A112689 (A179772 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A331682.P12487930705293249330

/-! ## A331682.P10185792608026614786

`lt[A127731(2*(n+1)), A128858(n+2)]+1`
-/

namespace A331682.P10185792608026614786
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127731 (2 * (n + 1))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128858 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A331682.P10185792608026614786

/-! ## A331682.P1363750060652355645

`lt[A128859(A128914(n+4)), A128858(n+1)]`
-/

namespace A331682.P1363750060652355645
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128859 (A128914 (n + 4)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128858 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A331682.P1363750060652355645

/-!
# A331683: One and all numbers of the form 2^k * prime(j) for k > 0 and j already in the sequence.

The programs for A331683, there is no canonical definition to state claims against.
-/

/-! ## A331683.P4844989215103075862

`∩[A320269(n+1), A331681(n+1)]`
-/

namespace A331683.P4844989215103075862
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320269 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331681 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A331683.P4844989215103075862

/-! ## A331683.P9591319213002708367

`∩[A331681(n+1), A331871(n+1)]`
-/

namespace A331683.P9591319213002708367
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331681 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331871 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A331683.P9591319213002708367

/-! ## A331683.P409006704241478308

`∩[A320269(n+1), A331965(n+1)]`
-/

namespace A331683.P409006704241478308
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320269 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331965 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A331683.P409006704241478308

/-! ## A331683.P7127937792851079017

`∩[A331681(n+1), A331965(n+1)]`
-/

namespace A331683.P7127937792851079017
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331681 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331965 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A331683.P7127937792851079017

/-! ## A331683.P12835111395675560224

`∩[A331871(n+1), A331965(n+1)]`
-/

namespace A331683.P12835111395675560224
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331871 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331965 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A331683.P12835111395675560224

/-! ## A331683.P6992151056198031336

`∩[A331936(n+1), A331965(n+1)]`
-/

namespace A331683.P6992151056198031336
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331936 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331965 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A331683.P6992151056198031336

/-! ## A331683.P16605815949848749577

`∩[A291636(n+1), A331681(n+1)]`
-/

namespace A331683.P16605815949848749577
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291636 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331681 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A331683.P16605815949848749577

/-! ## A331683.P18042083878132078735

`∩[A331873(n+1), A331965(n+1)]`
-/

namespace A331683.P18042083878132078735
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331873 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331965 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A331683.P18042083878132078735

/-! ## A331683.P7732502973871536977

`∩[A320230(n+1), A331965(n+1)]`
-/

namespace A331683.P7732502973871536977
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320230 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331965 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A331683.P7732502973871536977

/-! ## A331683.P7688422585895741762

`∩[A324854(n+1), A331681(n+1)]`
-/

namespace A331683.P7688422585895741762
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324854 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331681 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A331683.P7688422585895741762

/-! ## A331683.P16243376914207019072

`∩[A320269(n+1), A331994(n+1)]`
-/

namespace A331683.P16243376914207019072
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320269 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331994 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A331683.P16243376914207019072

/-! ## A331683.P13267904555741428043

`∩[A331871(n+1), A331994(n+1)]`
-/

namespace A331683.P13267904555741428043
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331871 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331994 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A331683.P13267904555741428043

/-! ## A331683.P15451180681438007982

`∩[A320269(n+1), A324935(n+1)]`
-/

namespace A331683.P15451180681438007982
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320269 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324935 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A331683.P15451180681438007982

/-! ## A331683.P11606195439389939198

`∩[A324935(n+1), A331871(n+1)]`
-/

namespace A331683.P11606195439389939198
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324935 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331871 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A331683.P11606195439389939198

/-! ## A331683.P12817535194483818804

`∩[A291636(n+1), A331682(n+1)]`
-/

namespace A331683.P12817535194483818804
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291636 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331682 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A331683.P12817535194483818804

/-! ## A331683.P7537228190927136637

`∩[A320269(n+1), A331682(n+1)]`
-/

namespace A331683.P7537228190927136637
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320269 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331682 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A331683.P7537228190927136637

/-! ## A331683.P6185108267692205756

`∩[A331682(n+1), A331871(n+1)]`
-/

namespace A331683.P6185108267692205756
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331682 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331871 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A331683.P6185108267692205756

/-! ## A331683.P6907677724182326220

`∩[A331682(n+1), A331965(n+1)]`
-/

namespace A331683.P6907677724182326220
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331682 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331965 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A331683.P6907677724182326220

/-! ## A331683.P97832073211850484

`∩[A250251(n+1), A331965(n+1)]`
-/

namespace A331683.P97832073211850484
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250251 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331965 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A331683.P97832073211850484

/-! ## A331683.P8459441072051048470

`∩[A306202(n+1), A320269(n+1)]`
-/

namespace A331683.P8459441072051048470
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306202 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320269 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A331683.P8459441072051048470

/-!
# A331684: Number of locally disjoint enriched identity p-trees of weight n.

The programs for A331684, there is no canonical definition to state claims against.
-/

/-! ## A331684.P3956692575617836694

`A112325(A118311(n+1))`
-/

namespace A331684.P3956692575617836694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112325 (A118311 (n + 1)).toNat

end

end A331684.P3956692575617836694

/-! ## A331684.P1597825771626374199

`A023193(A293644(Δ[n²]))`
-/

namespace A331684.P1597825771626374199
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023193 (A293644 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat).toNat

end

end A331684.P1597825771626374199

/-! ## A331684.P3125324831119509802

`row(A002808(A279571(n)))-1`
-/

namespace A331684.P3125324831119509802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triRow (A002808 (A279571 n).toNat).toNat : ℤ) - 1

end

end A331684.P3125324831119509802

/-! ## A331684.P7074448194046000342

`A261104(A118870(n)*A152718(n))`
-/

namespace A331684.P7074448194046000342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261104 (A118870 n * A152718 n).toNat

end

end A331684.P7074448194046000342

/-!
# A331685: Number of tree-factorizations of Heinz numbers of integer partitions of n.

The programs for A331685, there is no canonical definition to state claims against.
-/

/-! ## A331685.P6667096082114567430

`A122620(n*(round(∑[n/ϕ])+1)+1)`
-/

namespace A331685.P6667096082114567430
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n : ℝ) / Real.goldenRatio

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122620 ((n : ℤ) * (SequenceMachineLib.roundAway (∑ j ∈ Finset.range (n + 1), f1 j) + 1) + 1).toNat

end

end A331685.P6667096082114567430

/-! ## A331685.P12488146264678396440

`or(n, A289494(A397147(n+3)))`
-/

namespace A331685.P12488146264678396440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (n : ℤ) (A289494 (A397147 (n + 3)).toNat)

end

end A331685.P12488146264678396440

/-!
# A331686: Number of lone-child-avoiding locally disjoint rooted identity trees whose leaves are integer partitions whose multiset union is an integer partition of n.

The programs for A331686, there is no canonical definition to state claims against.
-/

/-! ## A331686.P4746895491222700793

`A265359(A177534(n)+n)`
-/

namespace A331686.P4746895491222700793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265359 (A177534 n + (n : ℤ)).toNat

end

end A331686.P4746895491222700793

/-! ## A331686.P4960974264016081998

`A024417(∑[∑[A148687(n)]])`
-/

namespace A331686.P4960974264016081998
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A148687 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024417 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A331686.P4960974264016081998

/-! ## A331686.P2383456320588861321

`A243283(3*A005193(n+1))`
-/

namespace A331686.P2383456320588861321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243283 (3 * A005193 (n + 1)).toNat

end

end A331686.P2383456320588861321

/-! ## A331686.P5268781171077263682

`∑[A245898(n+1)-A240122(n+1)]`
-/

namespace A331686.P5268781171077263682
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245898 (n + 1) - A240122 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A331686.P5268781171077263682

/-!
# A331687: Number of locally disjoint enriched p-trees of weight n.

The programs for A331687, there is no canonical definition to state claims against.
-/

/-! ## A331687.P17229852046001427969

`A110266(A167040(n)+A017930(n))`
-/

namespace A331687.P17229852046001427969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110266 (A167040 n + A017930 n).toNat

end

end A331687.P17229852046001427969

/-! ## A331687.P14904003324464880253

`A026819(A362819(n+1)+A333105(n))`
-/

namespace A331687.P14904003324464880253
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026819 (A362819 (n + 1) + A333105 n).toNat

end

end A331687.P14904003324464880253

/-!
# A331688: E.g.f.: exp(-x/(1 - x)) / (1 - 2*x).

The programs for A331688, the canonical program `A331688.P3679381692603470982` is in `Seq.B001.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A331688 has offset 0).

The definition of A331688 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A331688.P3679381692603470982

`∑{#}[n, C(n, #)²*#!*A000166(n-#)]`

The canonical program, it is in `Seq.B001.C013`.
-/

namespace A331688

/-- `∑{#}[n, C(n, #)²*#!*A000166(n-#)]` -/
def P3679381692603470982.Spec : Prop :=
  ∀ n, P3679381692603470982.a n = A331688 n

theorem P3679381692603470982.correct : P3679381692603470982.Spec := by
  intro n
  simp only [A331688]

end A331688

/-! ## A331688.P9616975786390349735

`∑{#}[n, C(n, #)*#!*2^#*A293116(n-#)]`
-/

namespace A331688.P9616975786390349735
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k * Nat.factorial k * 2 ^ k : ℤ) * A293116 (n - k)

end

end A331688.P9616975786390349735

namespace A331688

/-- `∑{#}[n, C(n, #)*#!*2^#*A293116(n-#)]` -/
def P9616975786390349735.Spec : Prop :=
  ∀ n, P9616975786390349735.a n = A331688 n

end A331688

/-! ## A331688.P12290499371023653465

`A317096(n)+n*a(n-1)` with `a(0)=1`
-/

namespace A331688.P12290499371023653465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A317096 n + (n : ℤ) * a (n - 1)

end

end A331688.P12290499371023653465

namespace A331688

/-- `A317096(n)+n*a(n-1)` -/
def P12290499371023653465.Spec : Prop :=
  ∀ n, P12290499371023653465.a n = A331688 n

end A331688

/-! ## A331688.P9233255820831850297

`A293116(n)+2*n*a(n-1)` with `a(0)=1`
-/

namespace A331688.P9233255820831850297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A293116 n + 2 * ((n : ℤ) * a (n - 1))

end

end A331688.P9233255820831850297

namespace A331688

/-- `A293116(n)+2*n*a(n-1)` -/
def P9233255820831850297.Spec : Prop :=
  ∀ n, P9233255820831850297.a n = A331688 n

end A331688

/-! ## A331688.P3836080270252901530

`A293119(∑[n]+n)+2*n*a(n-1)` with `a(0)=1`
-/

namespace A331688.P3836080270252901530
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A293119 (∑ j ∈ Finset.range (n + 1), f1 j + n) + 2 * ((n : ℤ) * a (n - 1))

end

end A331688.P3836080270252901530

namespace A331688

/-- `A293119(∑[n]+n)+2*n*a(n-1)` -/
def P3836080270252901530.Spec : Prop :=
  ∀ n, P3836080270252901530.a n = A331688 n

end A331688

/-! ## A331688.P10374335173643355577

`2*n*a(n-1)+A033999(n)*A111884(n)` with `a(0)=1`
-/

namespace A331688.P10374335173643355577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * ((n : ℤ) * a (n - 1)) + A033999 n * A111884 n

end

end A331688.P10374335173643355577

namespace A331688

/-- `2*n*a(n-1)+A033999(n)*A111884(n)` -/
def P10374335173643355577.Spec : Prop :=
  ∀ n, P10374335173643355577.a n = A331688 n

end A331688

/-! ## A331688.P624770156231380362

`2*n*a(n-1)+A000262(n)-2*A088313(n)` with `a(0)=1`
-/

namespace A331688.P624770156231380362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * ((n : ℤ) * a (n - 1)) + (A000262 n - 2 * A088313 n)

end

end A331688.P624770156231380362

namespace A331688

/-- `2*n*a(n-1)+A000262(n)-2*A088313(n)` -/
def P624770156231380362.Spec : Prop :=
  ∀ n, P624770156231380362.a n = A331688 n

end A331688

/-!
# A331689: E.g.f.: exp(x/(1 - x)) / (1 - 2*x).

The programs for A331689, the canonical program `A331689.P5214547119193057298` is in `Seq.B001.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A331689 has offset 0).

The definition of A331689 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A331689.P5214547119193057298

`∑{#}[n, C(n, #)²*#!*A000522(n-#)]`

The canonical program, it is in `Seq.B001.C013`.
-/

namespace A331689

/-- `∑{#}[n, C(n, #)²*#!*A000522(n-#)]` -/
def P5214547119193057298.Spec : Prop :=
  ∀ n, P5214547119193057298.a n = A331689 n

theorem P5214547119193057298.correct : P5214547119193057298.Spec := by
  intro n
  simp only [A331689]

end A331689

/-! ## A331689.P11719543610256529492

`∑{#}[n, C(n, #)*#!*2^#*A000262(n-#)]`
-/

namespace A331689.P11719543610256529492
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k * Nat.factorial k * 2 ^ k : ℤ) * A000262 (n - k)

end

end A331689.P11719543610256529492

namespace A331689

/-- `∑{#}[n, C(n, #)*#!*2^#*A000262(n-#)]` -/
def P11719543610256529492.Spec : Prop :=
  ∀ n, P11719543610256529492.a n = A331689 n

end A331689

/-! ## A331689.P13703941899566218119

`A059115(n)+n*a(n-1)` with `a(0)=1`
-/

namespace A331689.P13703941899566218119
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A059115 n + (n : ℤ) * a (n - 1)

end

end A331689.P13703941899566218119

namespace A331689

/-- `A059115(n)+n*a(n-1)` -/
def P13703941899566218119.Spec : Prop :=
  ∀ n, P13703941899566218119.a n = A331689 n

end A331689

/-! ## A331689.P11183038567459391738

`A000262(n)+2*n*a(n-1)` with `a(0)=1`
-/

namespace A331689.P11183038567459391738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A000262 n + 2 * ((n : ℤ) * a (n - 1))

end

end A331689.P11183038567459391738

namespace A331689

/-- `A000262(n)+2*n*a(n-1)` -/
def P11183038567459391738.Spec : Prop :=
  ∀ n, P11183038567459391738.a n = A331689 n

end A331689

/-! ## A331689.P9362172284604155508

`a(n-1)/n^-1+abs(A293125(n))+n*a(n-1)` with `a(0)=1`
-/

namespace A331689.P9362172284604155508
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) / (n : ℚ) ^ (-1 : ℤ) + ((|A293125 n| : ℚ) + (n : ℚ) * a (n - 1))

end

end A331689.P9362172284604155508

namespace A331689

/-- `a(n-1)/n^-1+abs(A293125(n))+n*a(n-1)` -/
def P9362172284604155508.Spec : Prop :=
  ∀ n, P9362172284604155508.a n = (A331689 n : ℚ)

end A331689

/-! ## A331689.P17562909993298594928

`a(n-1)/n^-1+A129652(∑[n])+n*a(n-1)` with `a(0)=1`
-/

namespace A331689.P17562909993298594928
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) / (n : ℚ) ^ (-1 : ℤ) + ((A129652 (∑ j ∈ Finset.range (n + 1), f1 j) : ℚ) + (n : ℚ) * a (n - 1))

end

end A331689.P17562909993298594928

namespace A331689

/-- `a(n-1)/n^-1+A129652(∑[n])+n*a(n-1)` -/
def P17562909993298594928.Spec : Prop :=
  ∀ n, P17562909993298594928.a n = (A331689 n : ℚ)

end A331689

/-! ## A331689.P13084707775570657531

`2*A059115(n)-A000262(n)`
-/

namespace A331689.P13084707775570657531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A059115 n - A000262 n

end

end A331689.P13084707775570657531

namespace A331689

/-- `2*A059115(n)-A000262(n)` -/
def P13084707775570657531.Spec : Prop :=
  ∀ n, P13084707775570657531.a n = A331689 n

end A331689

/-!
# A331690: a(n) = Sum_{k=0..n} Stirling2(n,k) * k! * n^(n - k).

The programs for A331690, there is no canonical definition to state claims against.
-/

/-! ## A331690.P9393322088856698022

`A326323(2*(n+1)²-1)`
-/

namespace A331690.P9393322088856698022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326323 (2 * (n + 1) ^ 2 - 1)

end

end A331690.P9393322088856698022

/-! ## A331690.P5754129241259646885

`A332700(2*(n+1)²)`
-/

namespace A331690.P5754129241259646885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332700 (2 * (n + 1) ^ 2)

end

end A331690.P5754129241259646885

/-!
# A331691: Resultant of the Shapiro polynomials P_n(x) and Q_n(x).

The programs for A331691, there is no canonical definition to state claims against.
-/

/-! ## A331691.P603175422626175057

`∏[-(2*a(n-1)²)]` with `a(0)=1, a(1)=2`
-/

namespace A331691.P603175422626175057
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  -(2 * f1 (n - 1) ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A331691.P603175422626175057

/-! ## A331691.P154427596320575829

`a(n-1)²/2*(-2)^(n+1)` with `a(0)=1`
-/

namespace A331691.P154427596320575829
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) ^ 2 / 2 * ((-2) ^ (n + 1) : ℚ)

end

end A331691.P154427596320575829

/-! ## A331691.P3487127984205344448

`(-2)^(2^n-1)*a(n-1)` with `a(0)=1, a(1)=2`
-/

namespace A331691.P3487127984205344448
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 2] fun n a =>
  (-2 : ℚ) ^ ((2 ^ n : ℤ) - 1 : ℤ) * a (n - 1)

end

end A331691.P3487127984205344448

/-! ## A331691.P10766864230164383083

`∏[A009545(∑[2^n])]`
-/

namespace A331691.P10766864230164383083
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009545 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A331691.P10766864230164383083

/-!
# A331693: Number of Tom graphs with n vertices.

The programs for A331693, there is no canonical definition to state claims against.
-/

/-! ## A331693.P13309152812460443691

`xor(A005195(n), A108611(A338708(n+1)))`
-/

namespace A331693.P13309152812460443691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A005195 n) (A108611 (A338708 (n + 1)).toNat)

end

end A331693.P13309152812460443691

/-! ## A331693.P9935248273649046649

`A294218(A002620(n)+1)-char[10]`
-/

namespace A331693.P9935248273649046649
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294218 (A002620 n + 1).toNat - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A331693.P9935248273649046649

/-! ## A331693.P5172963352126597440

`A057078(A106337(n))+A005195(n)`
-/

namespace A331693.P5172963352126597440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057078 (A106337 n).toNat + A005195 n

end

end A331693.P5172963352126597440

/-! ## A331693.P8030963957265900893

`A036647(n)+A003214(A351870(n))`
-/

namespace A331693.P8030963957265900893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036647 n + A003214 (A351870 n).toNat

end

end A331693.P8030963957265900893

/-! ## A331693.P5074586865685703007

`A178780(A276086(n))+A005195(n)`
-/

namespace A331693.P5074586865685703007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178780 (A276086 n).toNat + A005195 n

end

end A331693.P5074586865685703007

/-!
# A331694: For any n > 0, let d_1, ..., d_k be the divisors of n, in ascending order; set e_0 = 0 and for i = 1..k, if e_{i-1} >= d_i then set e_i = e_{i-1} - d_i else set e_i = e_{i-1} + d_i; a(n) = e_k.

The programs for A331694, there is no canonical definition to state claims against.
-/

/-! ## A331694.P10843420347789839092

`A000203(n+1)-A187794(A004928(n+1))`
-/

namespace A331694.P10843420347789839092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1) - A187794 (A004928 (n + 1)).toNat

end

end A331694.P10843420347789839092

/-! ## A331694.P5396564315868445586

`A187795(n+1)+A284326(n+1)%A109860(A109860(n))`
-/

namespace A331694.P5396564315868445586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187795 (n + 1) + Int.tmod (A284326 (n + 1)) (A109860 (A109860 n).toNat)

end

end A331694.P5396564315868445586

/-! ## A331694.P5552322086272468878

`A088580(n+1)-A325470(A295334(n))`
-/

namespace A331694.P5552322086272468878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088580 (n + 1) - A325470 (A295334 n).toNat

end

end A331694.P5552322086272468878

/-!
# A331698: a(n) = (1/2) * ((greatest prime < (n+1)^2) - (least prime > n^2)) for n >= 2.

The programs for A331698, the canonical program `A331698.P4122289337441276779` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A331698 has offset 2).

The definition of A331698 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A331698.P4122289337441276779

`A056930(n+2)-A007491(n+2)`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A331698

/-- `A056930(n+2)-A007491(n+2)` -/
def P4122289337441276779.Spec : Prop :=
  ∀ n, P4122289337441276779.a n = A331698 (n + 2)

theorem P4122289337441276779.correct : P4122289337441276779.Spec := by
  intro n
  simp only [A331698, Nat.add_sub_cancel]

end A331698

/-! ## A331698.P1908380325097799669

`A053001(n+3)-A056930(n+2)`
-/

namespace A331698.P1908380325097799669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053001 (n + 3) - A056930 (n + 2)

end

end A331698.P1908380325097799669

namespace A331698

/-- `A053001(n+3)-A056930(n+2)` -/
def P1908380325097799669.Spec : Prop :=
  ∀ n, P1908380325097799669.a n = A331698 (n + 2)

end A331698

/-! ## A331698.P11234532325914135595

`(A053001(n+3)-A007491(n+2))/2`
-/

namespace A331698.P11234532325914135595
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A053001 (n + 3) - A007491 (n + 2) : ℚ) / 2

end

end A331698.P11234532325914135595

namespace A331698

/-- `(A053001(n+3)-A007491(n+2))/2` -/
def P11234532325914135595.Spec : Prop :=
  ∀ n, P11234532325914135595.a n = (A331698 (n + 2) : ℚ)

end A331698

/-! ## A331698.P11910170009442644735

`A053001(A028310(n)+3)%A056930(n+2)`
-/

namespace A331698.P11910170009442644735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A053001 (A028310 n + 3).toNat) (A056930 (n + 2))

end

end A331698.P11910170009442644735

namespace A331698

/-- `A053001(A028310(n)+3)%A056930(n+2)` -/
def P11910170009442644735.Spec : Prop :=
  ∀ n, P11910170009442644735.a n = A331698 (n + 2)

end A331698

/-! ## A331698.P578135708548617647

`(A056930(n+2)+A053001(n+2))%A056928(n+2)`
-/

namespace A331698.P578135708548617647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A056930 (n + 2) + A053001 (n + 2)) (A056928 (n + 2))

end

end A331698.P578135708548617647

namespace A331698

/-- `(A056930(n+2)+A053001(n+2))%A056928(n+2)` -/
def P578135708548617647.Spec : Prop :=
  ∀ n, P578135708548617647.a n = A331698 (n + 2)

end A331698

/-! ## A331698.P13645555506084531107

`A056930(n+2)-A151800((n+2)²)`
-/

namespace A331698.P13645555506084531107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056930 (n + 2) - A151800 ((n + 2) ^ 2)

end

end A331698.P13645555506084531107

namespace A331698

/-- `A056930(n+2)-A151800((n+2)²)` -/
def P13645555506084531107.Spec : Prop :=
  ∀ n, P13645555506084531107.a n = A331698 (n + 2)

end A331698

/-!
# A331699: Sum of ceiling(n/per(w)) over all binary words of length n.

The programs for A331699, there is no canonical definition to state claims against.
-/

/-! ## A331699.P18022757121339485573

`2*A123578(floor(4^n/(2-sqrt(2))))`
-/

namespace A331699.P18022757121339485573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A123578 ⌊(4 ^ n : ℝ) / (2 - Real.sqrt (2 : ℝ))⌋.toNat

end

end A331699.P18022757121339485573

/-! ## A331699.P3878436483362039012

`A111650(A037604(n+1))`
-/

namespace A331699.P3878436483362039012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111650 (A037604 (n + 1)).toNat

end

end A331699.P3878436483362039012

