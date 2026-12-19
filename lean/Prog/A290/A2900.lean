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
import Seq.B000.C027
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C043
import Seq.B000.C046
import Seq.B000.C048
import Seq.B000.C049
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C007
import Seq.B001.C009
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
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B003.C006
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
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A290000: a(n) = Product_{k=1..n-1} (3^k + 1).

The programs for A290000, there is no canonical definition to state claims against.
-/

/-! ## A290000.P15046758997984858809

`∏[3*a(n-1)-2]` with `a(0)=1, a(1)=1, a(2)=4`
-/

namespace A290000.P15046758997984858809
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 4] fun n f1 =>
  3 * f1 (n - 1) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A290000.P15046758997984858809

/-! ## A290000.P14504853292123592493

`∏[floor(3^(n-1))+1-char[1]]`
-/

namespace A290000.P14504853292123592493
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(3 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋ + (1 - ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A290000.P14504853292123592493

/-! ## A290000.P13556931629741194145

`(1+3^(n-1))*a(n-1)` with `a(0)=1, a(1)=1`
-/

namespace A290000.P13556931629741194145
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 1] fun n a =>
  (1 + (3 : ℚ) ^ ((n : ℤ) - 1 : ℤ)) * a (n - 1)

end

end A290000.P13556931629741194145

/-! ## A290000.P5181752189825399448

`lcm(2, ∏[A094388(n)])/2`
-/

namespace A290000.P5181752189825399448
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094388 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm 2 (∏ j ∈ Finset.range (n + 1), f1 j) : ℚ) / 2

end

end A290000.P5181752189825399448

/-! ## A290000.P14391963668792255054

`a(n-1)*A103457(n-1)` with `a(0)=1`
-/

namespace A290000.P14391963668792255054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) * A103457 (n - 1)

end

end A290000.P14391963668792255054

/-!
# A290001: Numbers k such that the iteration k -> (sigma(k)+phi(k))/2 terminates at a fraction later than at the first step.

The programs for A290001, there is no canonical definition to state claims against.
-/

/-! ## A290001.P15060195981175091864

`lt[0, A291914(1+n)]+1`
-/

namespace A290001.P15060195981175091864
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291914 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A290001.P15060195981175091864

/-! ## A290001.P18351900060233131716

`lt[0, A291914(abs(C(2, n)-n))]`
-/

namespace A290001.P18351900060233131716
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291914 |(Nat.choose 2 n : ℤ) - (n : ℤ)|.toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A290001.P18351900060233131716

/-! ## A290001.P189248802235282616

`lt[0, A291914(A028310(n))]`
-/

namespace A290001.P189248802235282616
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291914 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A290001.P189248802235282616

/-! ## A290001.P12281367845654305786

`A020725(lt[0, A291914(n+1)])`
-/

namespace A290001.P12281367845654305786
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291914 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A290001.P12281367845654305786

/-! ## A290001.P18218241072292034198

`A065475(lt[0, A291914(n+1)])`
-/

namespace A290001.P18218241072292034198
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291914 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065475 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A290001.P18218241072292034198

/-! ## A290001.P14180250711194121149

`lt[0, A291914(A233583(n+1))]`
-/

namespace A290001.P14180250711194121149
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291914 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A290001.P14180250711194121149

/-! ## A290001.P17847375706167989934

`lt[1, A291914(A123108(2*n))]`
-/

namespace A290001.P17847375706167989934
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291914 (A123108 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A290001.P17847375706167989934

/-! ## A290001.P969276682926786358

`lt[1, A291914(A000038(n)+n)]`
-/

namespace A290001.P969276682926786358
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291914 (A000038 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A290001.P969276682926786358

/-! ## A290001.P14586944367078198352

`lt[A093709(n), char[A291791(n+1)]]`
-/

namespace A290001.P14586944367078198352
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093709 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291791 (n + 1)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A290001.P14586944367078198352

/-! ## A290001.P9016677622636398943

`∩[A028983(n+1), A291791(n+1)]`
-/

namespace A290001.P9016677622636398943
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028983 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291791 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A290001.P9016677622636398943

/-!
# A290005: Primes of the form 3^k + 32.

The programs for A290005, there is no canonical definition to state claims against.
-/

/-! ## A290005.P17387636962003209726

`3^A219048(n+1)+32`
-/

namespace A290005.P17387636962003209726
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) ^ (A219048 (n + 1) : ℤ) + 32

end

end A290005.P17387636962003209726

/-! ## A290005.P3458682203137577850

`A205646(A219048(n+1))+16`
-/

namespace A290005.P3458682203137577850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A205646 (A219048 (n + 1)).toNat + 16

end

end A290005.P3458682203137577850

/-!
# A290006: Primes of the form 3^k + 34.

The programs for A290006, there is no canonical definition to state claims against.
-/

/-! ## A290006.P13080633911705846340

`3^A219050(n+1)+34`
-/

namespace A290006.P13080633911705846340
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) ^ (A219050 (n + 1) : ℤ) + 34

end

end A290006.P13080633911705846340

/-! ## A290006.P13617148486288581180

`p?[3^n+34]`
-/

namespace A290006.P13617148486288581180
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ n + 34

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A290006.P13617148486288581180

/-! ## A290006.P12522958482243409540

`record[∑{p}[34+3^(n+1), #]]`
-/

namespace A290006.P12522958482243409540
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  34 + 3 ^ (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n), p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A290006.P12522958482243409540

/-!
# A290007: Prime numbers of the form 5^k - 6.

The programs for A290007, there is no canonical definition to state claims against.
-/

/-! ## A290007.P17905070582846218040

`5^A165701(n+1)-6`
-/

namespace A290007.P17905070582846218040
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (5 : ℚ) ^ (A165701 (n + 1) : ℤ) - 6

end

end A290007.P17905070582846218040

/-!
# A290011: Number of ways to connect n nodes with n+1 edges to form a 2-edge-connected graph.

The programs for A290011, the canonical program `A290011.P6438235908657788238` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290011 has offset 4).

The definition of A290011 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A290011.P16876738271534097391

`((n+4)²+2*(n+4)-18)*(n+4)!/24`
-/

namespace A290011.P16876738271534097391
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((n + 4) ^ 2 + 2 * (n + 4) : ℤ) - 18 : ℚ) * ((Nat.factorial (n + 4) : ℚ) / 24)

end

end A290011.P16876738271534097391

namespace A290011

/-- `((n+4)²+2*(n+4)-18)*(n+4)!/24` -/
def P16876738271534097391.Spec : Prop :=
  ∀ n, P16876738271534097391.a n = (A290011 (n + 4) : ℚ)

end A290011

/-! ## A290011.P6438235908657788238

`n*(n+4)!/8+((n+4)*(n+3)/2-3)*(n+4)!/12`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A290011

/-- `n*(n+4)!/8+((n+4)*(n+3)/2-3)*(n+4)!/12` -/
def P6438235908657788238.Spec : Prop :=
  ∀ n, P6438235908657788238.a n = (A290011 (n + 4) : ℚ)

end A290011

/-!
# A290012: a(n) is the smallest prime number p satisfying p^2 >= Sum_{1 <= k <= n} prime(k)^2.

The programs for A290012, the canonical program `A290012.P17829117189530674867` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290012 has offset 1).

The definition of A290012 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 822 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A290012.P17829117189530674867

`A151800(ceil(sqrt(A024450(n+1)))-1)`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A290012

/-- `A151800(ceil(sqrt(A024450(n+1)))-1)` -/
def P17829117189530674867.Spec : Prop :=
  ∀ n, P17829117189530674867.a n = A290012 (n + 1)

theorem P17829117189530674867.correct : P17829117189530674867.Spec := by
  intro n
  simp only [A290012, Nat.add_sub_cancel]

end A290012

/-! ## A290012.P18386779922967431386

`A007918(ceil(sqrt(A024450(n+1))))`
-/

namespace A290012.P18386779922967431386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007918 ⌈Real.sqrt (A024450 (n + 1) : ℝ)⌉.toNat

end

end A290012.P18386779922967431386

namespace A290012

/-- `A007918(ceil(sqrt(A024450(n+1))))` -/
def P18386779922967431386.Spec : Prop :=
  ∀ n, P18386779922967431386.a n = A290012 (n + 1)

end A290012

/-! ## A290012.P8793573928042130333

`A230775(A212755(n))`
-/

namespace A290012.P8793573928042130333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230775 (A212755 n).toNat

end

end A290012.P8793573928042130333

namespace A290012

/-- `A230775(A212755(n))` -/
def P8793573928042130333.Spec : Prop :=
  ∀ n, P8793573928042130333.a n = A290012 (n + 1)

end A290012

/-! ## A290012.P11528901349819689641

`A123318(A166709(n+1))`
-/

namespace A290012.P11528901349819689641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123318 (A166709 (n + 1)).toNat

end

end A290012.P11528901349819689641

namespace A290012

/-- `A123318(A166709(n+1))` -/
def P11528901349819689641.Spec : Prop :=
  ∀ n, P11528901349819689641.a n = A290012 (n + 1)

end A290012

/-! ## A290012.P9506785184763975406

`A137847(A038160(n+1))`
-/

namespace A290012.P9506785184763975406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137847 (A038160 (n + 1)).toNat

end

end A290012.P9506785184763975406

namespace A290012

/-- `A137847(A038160(n+1))` -/
def P9506785184763975406.Spec : Prop :=
  ∀ n, P9506785184763975406.a n = A290012 (n + 1)

end A290012

/-!
# A290015: Brazilian numbers which have exactly two Brazilian representations.

The programs for A290015, there is no canonical definition to state claims against.
-/

/-! ## A290015.P4266943197303971926

`eq[2, A220136(n+1)]+1`
-/

namespace A290015.P4266943197303971926
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220136 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A290015.P4266943197303971926

/-! ## A290015.P717053682497585833

`eq[2, A220136(A028310(n))]`
-/

namespace A290015.P717053682497585833
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220136 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A290015.P717053682497585833

/-! ## A290015.P5292831677047771394

`A020725(eq[2, A220136(n+1)])`
-/

namespace A290015.P5292831677047771394
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220136 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A290015.P5292831677047771394

/-! ## A290015.P12932599283866883755

`A065475(eq[2, A220136(n+1)])`
-/

namespace A290015.P12932599283866883755
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220136 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065475 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A290015.P12932599283866883755

/-! ## A290015.P7490946885998897659

`A114637(eq[2, A220136(n+1)])`
-/

namespace A290015.P7490946885998897659
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220136 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114637 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A290015.P7490946885998897659

/-! ## A290015.P9481281656804462635

`eq[2, A220136(A000007(n)+n)]`
-/

namespace A290015.P9481281656804462635
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220136 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A290015.P9481281656804462635

/-! ## A290015.P10204415937457630447

`eq[2, A220136(A123108(2*n))]`
-/

namespace A290015.P10204415937457630447
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220136 (A123108 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A290015.P10204415937457630447

/-! ## A290015.P14810395838142484863

`eq[2, A220136(A233583(n+1))]`
-/

namespace A290015.P14810395838142484863
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220136 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A290015.P14810395838142484863

/-!
# A290016: Brazilian numbers which have exactly three Brazilian representations.

The programs for A290016, there is no canonical definition to state claims against.
-/

/-! ## A290016.P16468494032697238320

`eq[3, A220136(n+1)]+1`
-/

namespace A290016.P16468494032697238320
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220136 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A290016.P16468494032697238320

/-! ## A290016.P10778549225018985076

`eq[3, A220136(A028310(n))]`
-/

namespace A290016.P10778549225018985076
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220136 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A290016.P10778549225018985076

/-! ## A290016.P15195169800108855815

`A020725(eq[3, A220136(n+1)])`
-/

namespace A290016.P15195169800108855815
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220136 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A290016.P15195169800108855815

/-! ## A290016.P9971249686035206448

`A065475(eq[3, A220136(n+1)])`
-/

namespace A290016.P9971249686035206448
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220136 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065475 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A290016.P9971249686035206448

/-! ## A290016.P6273802540928244439

`eq[3, A220136(A000007(n)+n)]`
-/

namespace A290016.P6273802540928244439
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220136 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A290016.P6273802540928244439

/-! ## A290016.P17243596751603927732

`eq[3, A220136(A123108(2*n))]`
-/

namespace A290016.P17243596751603927732
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220136 (A123108 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A290016.P17243596751603927732

/-! ## A290016.P9896132909689512915

`A113484(eq[3, A220136(n+1)])`
-/

namespace A290016.P9896132909689512915
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220136 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113484 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A290016.P9896132909689512915

/-! ## A290016.P8212300443700220818

`eq[3, A220136(A233583(n+1))]`
-/

namespace A290016.P8212300443700220818
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220136 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A290016.P8212300443700220818

/-!
# A290017: Brazilian numbers which have exactly four Brazilian representations.

The programs for A290017, there is no canonical definition to state claims against.
-/

/-! ## A290017.P9306692476472110840

`eq[4, A220136(n+1)]+1`
-/

namespace A290017.P9306692476472110840
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220136 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A290017.P9306692476472110840

/-! ## A290017.P11015996969654569589

`eq[4, A220136(A028310(n))]`
-/

namespace A290017.P11015996969654569589
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220136 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A290017.P11015996969654569589

/-! ## A290017.P15716781168778461799

`A020725(eq[4, A220136(n+1)])`
-/

namespace A290017.P15716781168778461799
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220136 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A290017.P15716781168778461799

/-! ## A290017.P18126438817958757997

`A065475(eq[4, A220136(n+1)])`
-/

namespace A290017.P18126438817958757997
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220136 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065475 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A290017.P18126438817958757997

/-! ## A290017.P8966425093219378729

`A114637(eq[4, A220136(n+1)])`
-/

namespace A290017.P8966425093219378729
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220136 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114637 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A290017.P8966425093219378729

/-! ## A290017.P10543178874880324412

`eq[4, A220136(A123108(2*n))]`
-/

namespace A290017.P10543178874880324412
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220136 (A123108 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A290017.P10543178874880324412

/-! ## A290017.P10646380934191489944

`A113484(eq[4, A220136(n+1)])`
-/

namespace A290017.P10646380934191489944
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220136 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113484 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A290017.P10646380934191489944

/-! ## A290017.P1332528026899001111

`eq[4, A220136(A233583(n+1))]`
-/

namespace A290017.P1332528026899001111
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220136 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A290017.P1332528026899001111

/-!
# A290018: Numbers with exactly five Brazilian representations: bases 1 < b_1 < b_2 < b_3 < b_4 < b_5 < n-1 such that n is a repdigit in base b_i.

The programs for A290018, there is no canonical definition to state claims against.
-/

/-! ## A290018.P3581259381804830853

`eq[5, A220136(n+1)]+1`
-/

namespace A290018.P3581259381804830853
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220136 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A290018.P3581259381804830853

/-! ## A290018.P14655842597731199426

`eq[5, A220136(A028310(n))]`
-/

namespace A290018.P14655842597731199426
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220136 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A290018.P14655842597731199426

/-! ## A290018.P9657475959291192345

`A020725(eq[5, A220136(n+1)])`
-/

namespace A290018.P9657475959291192345
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220136 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A290018.P9657475959291192345

/-! ## A290018.P1253136006109424858

`eq[5, A220136(A000007(n)+n)]`
-/

namespace A290018.P1253136006109424858
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220136 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A290018.P1253136006109424858

/-! ## A290018.P16524663602408369795

`eq[5, A220136(A123108(2*n))]`
-/

namespace A290018.P16524663602408369795
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220136 (A123108 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A290018.P16524663602408369795

/-! ## A290018.P8301559389329366543

`eq[5, A220136(A233583(n+1))]`
-/

namespace A290018.P8301559389329366543
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220136 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A290018.P8301559389329366543

/-!
# A290019: Sort the positive integers according to 3 keys, which are, in order of priority, number of digits, omega (A001221), and the number itself.

The programs for A290019, there is no canonical definition to state claims against.
-/

/-! ## A290019.P3692083508460724082

`A322990(A326836(n+1))%A180429(n+1)`
-/

namespace A290019.P3692083508460724082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A322990 (A326836 (n + 1)).toNat) (A180429 (n + 1))

end

end A290019.P3692083508460724082

/-!
# A290021: a(0) = 1; for n > 0, a(n) = a(k) + a(m) where binomial(k + m + 2, 2) - m = n and binomial(k + m + 2, 2) is the smallest triangular number larger than or equal to m.

The programs for A290021, the canonical program `A290021.P11662465135056403279` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290021 has offset 0).

The definition of A290021 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A290021.P11662465135056403279

`A071673(n)+1`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A290021

/-- `A071673(n)+1` -/
def P11662465135056403279.Spec : Prop :=
  ∀ n, P11662465135056403279.a n = A290021 n

theorem P11662465135056403279.correct : P11662465135056403279.Spec := by
  intro n
  simp only [A290021]

end A290021

/-! ## A290021.P15754037020993680426

`A008619(2*A071673(n))`
-/

namespace A290021.P15754037020993680426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (2 * A071673 n).toNat

end

end A290021.P15754037020993680426

namespace A290021

/-- `A008619(2*A071673(n))` -/
def P15754037020993680426.Spec : Prop :=
  ∀ n, P15754037020993680426.a n = A290021 n

end A290021

/-! ## A290021.P9183309523214928682

`A008620(3*A071673(n))`
-/

namespace A290021.P9183309523214928682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008620 (3 * A071673 n).toNat

end

end A290021.P9183309523214928682

namespace A290021

/-- `A008620(3*A071673(n))` -/
def P9183309523214928682.Spec : Prop :=
  ∀ n, P9183309523214928682.a n = A290021 n

end A290021

/-! ## A290021.P13216769246391716227

`A122918(3*A071673(n))`
-/

namespace A290021.P13216769246391716227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122918 (3 * A071673 n).toNat

end

end A290021.P13216769246391716227

namespace A290021

/-- `A122918(3*A071673(n))` -/
def P13216769246391716227.Spec : Prop :=
  ∀ n, P13216769246391716227.a n = A290021 n

end A290021

/-! ## A290021.P11714803886489228310

`A000005(2^A071673(n))`
-/

namespace A290021.P11714803886489228310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A071673 n : ℤ))).toNat

end

end A290021.P11714803886489228310

namespace A290021

/-- `A000005(2^A071673(n))` -/
def P11714803886489228310.Spec : Prop :=
  ∀ n, P11714803886489228310.a n = A290021 n

end A290021

/-! ## A290021.P7114473108113203402

`A000124(n)-(∑[n]-A071673(n))`
-/

namespace A290021.P7114473108113203402
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000124 n - (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A071673 n)

end

end A290021.P7114473108113203402

namespace A290021

/-- `A000124(n)-(∑[n]-A071673(n))` -/
def P7114473108113203402.Spec : Prop :=
  ∀ n, P7114473108113203402.a n = A290021 n

end A290021

/-! ## A290021.P3550413544507565571

`a(A025581(n-1))+a(A002262(n-1))` with `a(0)=1`
-/

namespace A290021.P3550413544507565571
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (A025581 (n - 1)).toNat + a (A002262 (n - 1)).toNat

end

end A290021.P3550413544507565571

namespace A290021

/-- `a(A025581(n-1))+a(A002262(n-1))` -/
def P3550413544507565571.Spec : Prop :=
  ∀ n, (P3550413544507565571.a n : ℤ) = A290021 n

end A290021

/-! ## A290021.P8387649404118646817

`A001222(2*2^A071673(n))`
-/

namespace A290021.P8387649404118646817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (SequenceMachineLib.roundAway (2 * (2 : ℚ) ^ (A071673 n : ℤ))).toNat

end

end A290021.P8387649404118646817

namespace A290021

/-- `A001222(2*2^A071673(n))` -/
def P8387649404118646817.Spec : Prop :=
  ∀ n, P8387649404118646817.a n = A290021 n

end A290021

/-! ## A290021.P15078172186486969827

`A018892(2^A071673(n))`
-/

namespace A290021.P15078172186486969827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018892 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A071673 n : ℤ))).toNat

end

end A290021.P15078172186486969827

namespace A290021

/-- `A018892(2^A071673(n))` -/
def P15078172186486969827.Spec : Prop :=
  ∀ n, P15078172186486969827.a n = A290021 n

end A290021

/-! ## A290021.P12688407951902740940

`∑{d}[A122803(A071673(n)), A030101(#)]`
-/

namespace A290021.P12688407951902740940
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122803 (A071673 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A030101 d

end

end A290021.P12688407951902740940

namespace A290021

/-- `∑{d}[A122803(A071673(n)), A030101(#)]` -/
def P12688407951902740940.Spec : Prop :=
  ∀ n, P12688407951902740940.a n = A290021 n

end A290021

/-! ## A290021.P1627337100000693623

`A000051(n)-(A000079(n)-A071673(n))`
-/

namespace A290021.P1627337100000693623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000051 n - (A000079 n - A071673 n)

end

end A290021.P1627337100000693623

namespace A290021

/-- `A000051(n)-(A000079(n)-A071673(n))` -/
def P1627337100000693623.Spec : Prop :=
  ∀ n, P1627337100000693623.a n = A290021 n

/-- Found by the tactic `unfold_references`. -/
theorem P1627337100000693623.correct : P1627337100000693623.Spec := by
  intro n
  simp only [A290021, Nat.add_sub_cancel, A290021.P1627337100000693623.a, A290021.P11662465135056403279.a, A000051, A000051.P14067217022188782580.a, A000079, A000079.P10855139691139572931.a, A071673, A071673.P16572548944788639740.a, A002262, A002262.P17823619022233514403.a, A025581, A025581.P16112744757063613497.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A290021

/-! ## A290021.P1365598579643965212

`A072643(A071652(n))+1`
-/

namespace A290021.P1365598579643965212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072643 (A071652 n).toNat + 1

end

end A290021.P1365598579643965212

namespace A290021

/-- `A072643(A071652(n))+1` -/
def P1365598579643965212.Spec : Prop :=
  ∀ n, P1365598579643965212.a n = A290021 n

end A290021

/-! ## A290021.P12874423794949215009

`A072643(A071654(n))+1`
-/

namespace A290021.P12874423794949215009
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072643 (A071654 n).toNat + 1

end

end A290021.P12874423794949215009

namespace A290021

/-- `A072643(A071654(n))+1` -/
def P12874423794949215009.Spec : Prop :=
  ∀ n, P12874423794949215009.a n = A290021 n

end A290021

/-! ## A290021.P3490405127598792098

`A002024(A153249(A071673(n)²))`
-/

namespace A290021.P3490405127598792098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002024 (A153249 (A071673 n ^ 2).toNat).toNat

end

end A290021.P3490405127598792098

namespace A290021

/-- `A002024(A153249(A071673(n)²))` -/
def P3490405127598792098.Spec : Prop :=
  ∀ n, P3490405127598792098.a n = A290021 n

end A290021

/-! ## A290021.P8151281341668887524

`A071673(A000124(n))`
-/

namespace A290021.P8151281341668887524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071673 (A000124 n).toNat

end

end A290021.P8151281341668887524

namespace A290021

/-- `A071673(A000124(n))` -/
def P8151281341668887524.Spec : Prop :=
  ∀ n, P8151281341668887524.a n = A290021 n

end A290021

/-!
# A290022: Prime numbers of the form 6^k - 7.

The programs for A290022, there is no canonical definition to state claims against.
-/

/-! ## A290022.P2251416689302800466

`6^A217352(n+1)-7`
-/

namespace A290022.P2251416689302800466
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (6 : ℚ) ^ (A217352 (n + 1) : ℤ) - 7

end

end A290022.P2251416689302800466

/-! ## A290022.P15926691084601371632

`A000400(A217352(n+1))-7`
-/

namespace A290022.P15926691084601371632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000400 (A217352 (n + 1)).toNat - 7

end

end A290022.P15926691084601371632

/-!
# A290023: a(n) is the 2n-th derivative of the difference between the n-th tetration of x (power tower of order n) and its predecessor (or 0 if n=0) at x=1.

The programs for A290023, there is no canonical definition to state claims against.
-/

/-! ## A290023.P7228812183142537279

`A277536(C(2*n+1, 2)+n)`
-/

namespace A290023.P7228812183142537279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277536 (Nat.choose (2 * n + 1) 2 + n)

end

end A290023.P7228812183142537279

/-! ## A290023.P12945061465471399512

`A277536(∑[4*n])`
-/

namespace A290023.P12945061465471399512
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277536 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A290023.P12945061465471399512

/-!
# A290024: Number of permutations in S_n that are factorials of permutations in lexicographic order.

The programs for A290024, there is no canonical definition to state claims against.
-/

/-! ## A290024.P11238103121804159655

`A226190(A330346(n)+A000142(n))`
-/

namespace A290024.P11238103121804159655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226190 (A330346 n + A000142 n).toNat

end

end A290024.P11238103121804159655

/-! ## A290024.P8842051138728069832

`A194920(A358500(n)+A358498(n))`
-/

namespace A290024.P8842051138728069832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194920 (A358500 n + A358498 n).toNat

end

end A290024.P8842051138728069832

/-!
# A290025: The partial sums of 2^d(n) where d(n) is the n-th digit of the concatenated triangular numbers, and d(1)=0.

The programs for A290025, there is no canonical definition to state claims against.
-/

/-! ## A290025.P9407374582304311243

`∑[2^A034004(1+n)]`
-/

namespace A290025.P9407374582304311243
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A034004 (1 + n) : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A290025.P9407374582304311243

/-!
# A290026: Number of 3-cycles in the n-halved cube graph.

The programs for A290026, the canonical program `A290026.P12125621906110631631` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290026 has offset 1).

The definition of A290026 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A290026.P6399260453693672889

`2^n*C(n+1, 3)`
-/

namespace A290026.P6399260453693672889
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n * Nat.choose (n + 1) 3

end

end A290026.P6399260453693672889

namespace A290026

/-- `2^n*C(n+1, 3)` -/
def P6399260453693672889.Spec : Prop :=
  ∀ n, (P6399260453693672889.a n : ℤ) = A290026 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P6399260453693672889.correct : P6399260453693672889.Spec := by
  sequence_tactic Tactics.keepers_merged [A290026] [A290026.P6399260453693672889.a, A290026.P12125621906110631631.a] []

end A290026

/-! ## A290026.P12099371897660774043

`(n+1)*((n+1)²-3*(n+1)+2)*2^(n-1)/3`
-/

namespace A290026.P12099371897660774043
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℤ) * (((n + 1) ^ 2 : ℤ) - (3 * (n + 1) : ℤ) + 2) : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) / 3

end

end A290026.P12099371897660774043

namespace A290026

/-- `(n+1)*((n+1)²-3*(n+1)+2)*2^(n-1)/3` -/
def P12099371897660774043.Spec : Prop :=
  ∀ n, P12099371897660774043.a n = (A290026 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P12099371897660774043.correct : P12099371897660774043.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A290026, Nat.add_sub_cancel, A290026.P12099371897660774043.a, A290026.P12125621906110631631.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A290026, Nat.add_sub_cancel, A290026.P12099371897660774043.a, A290026.P12125621906110631631.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1)

end A290026

/-! ## A290026.P14330908184838316070

`ogf(4x^2/(1-8x+24x^2-32x^3+16x^4))`
-/

namespace A290026.P14330908184838316070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 4] [1, -8, 24, -32, 16] n

end

end A290026.P14330908184838316070

namespace A290026

/-- `ogf(4x^2/(1-8x+24x^2-32x^3+16x^4))` -/
def P14330908184838316070.Spec : Prop :=
  ∀ n, P14330908184838316070.a n = A290026 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P14330908184838316070.correct : P14330908184838316070.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A290026, Nat.add_sub_cancel, A290026.P14330908184838316070.a, A290026.P12125621906110631631.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A290026

/-! ## A290026.P12125621906110631631

`8*a(n-1)-24*a(n-2)+32*a(n-3)-16*a(n-4)` with `a(0)=0, a(1)=0, a(2)=4, a(3)=32`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A290026

/-- `8*a(n-1)-24*a(n-2)+32*a(n-3)-16*a(n-4)` -/
def P12125621906110631631.Spec : Prop :=
  ∀ n, P12125621906110631631.a n = A290026 (n + 1)

theorem P12125621906110631631.correct : P12125621906110631631.Spec := by
  intro n
  simp only [A290026, Nat.add_sub_cancel]

end A290026

/-! ## A290026.P2006388871957506786

`2^n*∑[C(n, 2)]`
-/

namespace A290026.P2006388871957506786
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A290026.P2006388871957506786

namespace A290026

/-- `2^n*∑[C(n, 2)]` -/
def P2006388871957506786.Spec : Prop :=
  ∀ n, (P2006388871957506786.a n : ℤ) = A290026 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P2006388871957506786.correct : P2006388871957506786.Spec := by
  sequence_tactic Tactics.keepers_merged [A290026] [A290026.P2006388871957506786.f1, A290026.P2006388871957506786.a, A290026.P12125621906110631631.a] []

end A290026

/-! ## A290026.P17016213054052262041

`∑[C(n, 2)]/2^-n`
-/

namespace A290026.P17016213054052262041
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / (2 : ℚ) ^ (-(n : ℤ) : ℤ)

end

end A290026.P17016213054052262041

namespace A290026

/-- `∑[C(n, 2)]/2^-n` -/
def P17016213054052262041.Spec : Prop :=
  ∀ n, P17016213054052262041.a n = (A290026 (n + 1) : ℚ)

end A290026

/-! ## A290026.P319660879044534807

`∑{#}[n, 2^n*C(#, 2)]`
-/

namespace A290026.P319660879044534807
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), 2 ^ n * Nat.choose k 2

end

end A290026.P319660879044534807

namespace A290026

/-- `∑{#}[n, 2^n*C(#, 2)]` -/
def P319660879044534807.Spec : Prop :=
  ∀ n, (P319660879044534807.a n : ℤ) = A290026 (n + 1)

end A290026

/-! ## A290026.P16155973354389705827

`C(n+1, 3)/2^-n`
-/

namespace A290026.P16155973354389705827
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (n + 1) 3 : ℚ) / (2 : ℚ) ^ (-(n : ℤ) : ℤ)

end

end A290026.P16155973354389705827

namespace A290026

/-- `C(n+1, 3)/2^-n` -/
def P16155973354389705827.Spec : Prop :=
  ∀ n, P16155973354389705827.a n = (A290026 (n + 1) : ℚ)

end A290026

/-! ## A290026.P8175905050996676277

`∑{#}[n-1, (#+1)*(n-(#+1))*2^n]`
-/

namespace A290026.P8175905050996676277
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (k + 1 : ℤ) * ((n : ℤ) - (k + 1 : ℤ)) * (2 ^ n : ℤ)

end

end A290026.P8175905050996676277

namespace A290026

/-- `∑{#}[n-1, (#+1)*(n-(#+1))*2^n]` -/
def P8175905050996676277.Spec : Prop :=
  ∀ n, P8175905050996676277.a n = A290026 (n + 1)

end A290026

/-! ## A290026.P15214798298260765815

`A331408(Δ[n²])`
-/

namespace A290026.P15214798298260765815
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331408 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A290026.P15214798298260765815

namespace A290026

/-- `A331408(Δ[n²])` -/
def P15214798298260765815.Spec : Prop :=
  ∀ n, P15214798298260765815.a n = A290026 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15214798298260765815.correct : P15214798298260765815.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290026] [A290026.P15214798298260765815.f1, A290026.P15214798298260765815.a, A290026.P12125621906110631631.a] [A331408, A331408.P6077468583728711160.a]

end A290026

/-! ## A290026.P10606598146391507889

`∑[(∑[∑[n]]-n)*A131577(n)]`
-/

namespace A290026.P10606598146391507889
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - (n : ℤ)) * A131577 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A290026.P10606598146391507889

namespace A290026

/-- `∑[(∑[∑[n]]-n)*A131577(n)]` -/
def P10606598146391507889.Spec : Prop :=
  ∀ n, P10606598146391507889.a n = A290026 (n + 1)

end A290026

/-! ## A290026.P17873957197801428562

`a(n-1)+A100381(n)+a(n-1)` with `a(0)=0`
-/

namespace A290026.P17873957197801428562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + (A100381 n + a (n - 1))

end

end A290026.P17873957197801428562

namespace A290026

/-- `a(n-1)+A100381(n)+a(n-1)` -/
def P17873957197801428562.Spec : Prop :=
  ∀ n, P17873957197801428562.a n = A290026 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17873957197801428562.correct : P17873957197801428562.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290026] [A290026.P17873957197801428562.a, A290026.P12125621906110631631.a] [A100381, A100381.P11000662029855507408.a]

end A290026

/-! ## A290026.P10064903199984530235

`A087076(n)-A001788(n)`
-/

namespace A290026.P10064903199984530235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087076 n - A001788 n

end

end A290026.P10064903199984530235

namespace A290026

/-- `A087076(n)-A001788(n)` -/
def P10064903199984530235.Spec : Prop :=
  ∀ n, P10064903199984530235.a n = A290026 (n + 1)

end A290026

/-! ## A290026.P6492782837199227538

`A001789(n+3)-A014477(n)`
-/

namespace A290026.P6492782837199227538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001789 (n + 3) - A014477 n

end

end A290026.P6492782837199227538

namespace A290026

/-- `A001789(n+3)-A014477(n)` -/
def P6492782837199227538.Spec : Prop :=
  ∀ n, P6492782837199227538.a n = A290026 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6492782837199227538.correct : P6492782837199227538.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290026] [A290026.P6492782837199227538.a, A290026.P12125621906110631631.a] [A001789, A001789.P13247548514107046821.a, A014477, A014477.P15801602020113746063.a]

end A290026

/-! ## A290026.P17297873189847411747

`∑[(A000292(n)-n)*A011782(n)]`
-/

namespace A290026.P17297873189847411747
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000292 n - (n : ℤ)) * A011782 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A290026.P17297873189847411747

namespace A290026

/-- `∑[(A000292(n)-n)*A011782(n)]` -/
def P17297873189847411747.Spec : Prop :=
  ∀ n, P17297873189847411747.a n = A290026 (n + 1)

end A290026

/-! ## A290026.P632612572299547963

`A001789(n+3)-A000079(n)*(n+1)²`
-/

namespace A290026.P632612572299547963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001789 (n + 3) - A000079 n * ((n + 1) ^ 2 : ℤ)

end

end A290026.P632612572299547963

namespace A290026

/-- `A001789(n+3)-A000079(n)*(n+1)²` -/
def P632612572299547963.Spec : Prop :=
  ∀ n, P632612572299547963.a n = A290026 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P632612572299547963.correct : P632612572299547963.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290026] [A290026.P632612572299547963.a, A290026.P12125621906110631631.a] [A000079, A000079.P10855139691139572931.a, A001789, A001789.P13247548514107046821.a]

end A290026

/-! ## A290026.P6419867445305649098

`(A000295(n)-A002663(n))*A000079(n)`
-/

namespace A290026.P6419867445305649098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000295 n - A002663 n) * A000079 n

end

end A290026.P6419867445305649098

namespace A290026

/-- `(A000295(n)-A002663(n))*A000079(n)` -/
def P6419867445305649098.Spec : Prop :=
  ∀ n, P6419867445305649098.a n = A290026 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6419867445305649098.correct : P6419867445305649098.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290026] [A290026.P6419867445305649098.a, A290026.P12125621906110631631.a] [A000079, A000079.P10855139691139572931.a, A000295, A000295.P9955939544913215267.a, A002663, A002663.P16035654248427437417.a]

end A290026

/-! ## A290026.P13132870881768337243

`(A000292(n)-A000217(n))*A011782(n+1)`
-/

namespace A290026.P13132870881768337243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000292 n - A000217 n) * A011782 (n + 1)

end

end A290026.P13132870881768337243

namespace A290026

/-- `(A000292(n)-A000217(n))*A011782(n+1)` -/
def P13132870881768337243.Spec : Prop :=
  ∀ n, P13132870881768337243.a n = A290026 (n + 1)

end A290026

/-! ## A290026.P9093578742304242694

`(A000125(n+1)-A000124(n+1))*A000079(n)`
-/

namespace A290026.P9093578742304242694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000125 (n + 1) - A000124 (n + 1)) * A000079 n

end

end A290026.P9093578742304242694

namespace A290026

/-- `(A000125(n+1)-A000124(n+1))*A000079(n)` -/
def P9093578742304242694.Spec : Prop :=
  ∀ n, P9093578742304242694.a n = A290026 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9093578742304242694.correct : P9093578742304242694.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290026] [A290026.P9093578742304242694.a, A290026.P12125621906110631631.a] [A000079, A000079.P10855139691139572931.a, A000124, A000124.P675563980313077261.a, A000125, A000125.P10762125132202112265.a]

end A290026

/-! ## A290026.P16730337214352229463

`(A002662(n+1)-A002663(n+1))*A000079(n)`
-/

namespace A290026.P16730337214352229463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A002662 (n + 1) - A002663 (n + 1)) * A000079 n

end

end A290026.P16730337214352229463

namespace A290026

/-- `(A002662(n+1)-A002663(n+1))*A000079(n)` -/
def P16730337214352229463.Spec : Prop :=
  ∀ n, P16730337214352229463.a n = A290026 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16730337214352229463.correct : P16730337214352229463.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290026] [A290026.P16730337214352229463.a, A290026.P12125621906110631631.a] [A000079, A000079.P10855139691139572931.a, A002662, A002662.P6774456480096010218.a, A002663, A002663.P16035654248427437417.a]

end A290026

/-!
# A290027: Number of 4-cycles in the n-halved cube graph.

The programs for A290027, the canonical program `A290027.P16854549035411927076` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290027 has offset 1).

The definition of A290027 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A290027.P16854549035411927076

`3*2^(n-4)*C(n+1, 3)*(13*(n+1)-35)`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A290027

/-- `3*2^(n-4)*C(n+1, 3)*(13*(n+1)-35)` -/
def P16854549035411927076.Spec : Prop :=
  ∀ n, P16854549035411927076.a n = (A290027 (n + 1) : ℚ)

end A290027

/-! ## A290027.P6974475930746395118

`ogf((3x^2+72x^3)/(1-10x+40x^2-80x^3+80x^4-32x^5))`
-/

namespace A290027.P6974475930746395118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 3, 72] [1, -10, 40, -80, 80, -32] n

end

end A290027.P6974475930746395118

namespace A290027

/-- `ogf((3x^2+72x^3)/(1-10x+40x^2-80x^3+80x^4-32x^5))` -/
def P6974475930746395118.Spec : Prop :=
  ∀ n, P6974475930746395118.a n = A290027 (n + 1)

end A290027

/-!
# A290028: Number of 5-cycles in the n-halved cube graph.

The programs for A290028, the canonical program `A290028.P4543954558350385794` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290028 has offset 1).

The definition of A290028 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A290028.P4543954558350385794

`3*2^(n+1)*C(n+1, 4)*(29*(n+1)-86)/5`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A290028

/-- `3*2^(n+1)*C(n+1, 4)*(29*(n+1)-86)/5` -/
def P4543954558350385794.Spec : Prop :=
  ∀ n, P4543954558350385794.a n = (A290028 (n + 1) : ℚ)

end A290028

/-!
# A290029: Number of 6-cycles in the n-halved cube graph.

The programs for A290029, the canonical program `A290029.P2211199332680037998` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290029 has offset 1).

The definition of A290029 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A290029.P2211199332680037998

`2^(n+1)*C(n+1, 4)*(81*(n+1)²-552*(n+1)+952)`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A290029

/-- `2^(n+1)*C(n+1, 4)*(81*(n+1)²-552*(n+1)+952)` -/
def P2211199332680037998.Spec : Prop :=
  ∀ n, P2211199332680037998.a n = A290029 (n + 1)

theorem P2211199332680037998.correct : P2211199332680037998.Spec := by
  intro n
  simp only [A290029, Nat.add_sub_cancel]

end A290029

/-!
# A290030: Leading coefficients of numerators of Norlund's B_{nu}^(n) polynomials (Nørlund, Tafel 5, p. 459).

The programs for A290030, there is no canonical definition to state claims against.
-/

/-! ## A290030.P17268512804198329772

`A144845(n)/A122803(n)*A341109(n)`
-/

namespace A290030.P17268512804198329772
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A144845 n : ℚ) / (A122803 n : ℚ) * (A341109 n : ℚ)

end

end A290030.P17268512804198329772

/-! ## A290030.P17546105959061035619

`A001898(n)/A122803(n)`
-/

namespace A290030.P17546105959061035619
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001898 n : ℚ) / (A122803 n : ℚ)

end

end A290030.P17546105959061035619

/-! ## A290030.P8581879292445961168

`A001898(n)/Δ[A084247(n)]`
-/

namespace A290030.P8581879292445961168
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084247 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001898 n : ℚ) / (f1 (n + 1) - f1 n : ℚ)

end

end A290030.P8581879292445961168

/-! ## A290030.P16865303094915909096

`(n+1)/A122803(n)*A163176(n+1)`
-/

namespace A290030.P16865303094915909096
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A122803 n : ℚ) * (A163176 (n + 1) : ℚ)

end

end A290030.P16865303094915909096

/-! ## A290030.P3499285515534768951

`A001898(n)/A123876(∑[n])`
-/

namespace A290030.P3499285515534768951
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001898 n : ℚ) / (A123876 (∑ j ∈ Finset.range (n + 1), f1 j) : ℚ)

end

end A290030.P3499285515534768951

/-!
# A290031: Number of 6-cycles in the n-hypercube graph.

The programs for A290031, the canonical program `A290031.P11188334914464403451` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290031 has offset 0).

The definition of A290031 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A290031.P11188334914464403451

`2^(n+1)*C(n, 3)`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A290031

/-- `2^(n+1)*C(n, 3)` -/
def P11188334914464403451.Spec : Prop :=
  ∀ n, (P11188334914464403451.a n : ℤ) = A290031 n

theorem P11188334914464403451.correct : P11188334914464403451.Spec := by
  intro n
  simp only [A290031]

end A290031

/-! ## A290031.P3961349018814020032

`ogf(16x^3/(1-8x+24x^2-32x^3+16x^4))`
-/

namespace A290031.P3961349018814020032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 16] [1, -8, 24, -32, 16] n

end

end A290031.P3961349018814020032

namespace A290031

/-- `ogf(16x^3/(1-8x+24x^2-32x^3+16x^4))` -/
def P3961349018814020032.Spec : Prop :=
  ∀ n, P3961349018814020032.a n = A290031 n

/-- Found by the tactic `generating_function`. -/
theorem P3961349018814020032.correct : P3961349018814020032.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A290031, Nat.add_sub_cancel, A290031.P3961349018814020032.a, A290031.P11188334914464403451.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A290031

/-! ## A290031.P5990685807841594332

`2*2^n*C(n, 3)`
-/

namespace A290031.P5990685807841594332
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (2 ^ n * Nat.choose n 3)

end

end A290031.P5990685807841594332

namespace A290031

/-- `2*2^n*C(n, 3)` -/
def P5990685807841594332.Spec : Prop :=
  ∀ n, (P5990685807841594332.a n : ℤ) = A290031 n

/-- Found by the tactic `unfold_ring`. -/
theorem P5990685807841594332.correct : P5990685807841594332.Spec := by
  intro n
  simp only [A290031, Nat.add_sub_cancel, A290031.P5990685807841594332.a, A290031.P11188334914464403451.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A290031

/-! ## A290031.P13569848811550160422

`C(n, 3)/2^-(n+1)`
-/

namespace A290031.P13569848811550160422
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose n 3 : ℚ) / (2 : ℚ) ^ (-(n + 1 : ℤ) : ℤ)

end

end A290031.P13569848811550160422

namespace A290031

/-- `C(n, 3)/2^-(n+1)` -/
def P13569848811550160422.Spec : Prop :=
  ∀ n, P13569848811550160422.a n = (A290031 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P13569848811550160422.correct : P13569848811550160422.Spec := by
  intro n
  simp only [A290031, Nat.add_sub_cancel, A290031.P13569848811550160422.a, A290031.P11188334914464403451.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A290031

/-! ## A290031.P3976273757763372881

`(∑[∑[n]]-n²)*2^(n+1)`
-/

namespace A290031.P3976273757763372881
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (n ^ 2 : ℤ)) * (2 ^ (n + 1) : ℤ)

end

end A290031.P3976273757763372881

namespace A290031

/-- `(∑[∑[n]]-n²)*2^(n+1)` -/
def P3976273757763372881.Spec : Prop :=
  ∀ n, P3976273757763372881.a n = A290031 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3976273757763372881.correct : P3976273757763372881.Spec := by
  sequence_tactic Tactics.keepers_merged [A290031] [A290031.P3976273757763372881.f2, A290031.P3976273757763372881.f1, A290031.P3976273757763372881.a, A290031.P11188334914464403451.a] []

end A290031

/-! ## A290031.P10395346813856715730

`A007290(n)/(1-1/2)^n`
-/

namespace A290031.P10395346813856715730
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007290 n : ℚ) / (1 - (1 : ℚ) / 2) ^ n

end

end A290031.P10395346813856715730

namespace A290031

/-- `A007290(n)/(1-1/2)^n` -/
def P10395346813856715730.Spec : Prop :=
  ∀ n, P10395346813856715730.a n = (A290031 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10395346813856715730.correct : P10395346813856715730.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290031] [A290031.P10395346813856715730.a, A290031.P11188334914464403451.a] [A007290, A007290.P9295456119697579818.a]

end A290031

/-! ## A290031.P3600994172285495602

`C(n, 3)+C(n, 3)*A000225(n+1)`
-/

namespace A290031.P3600994172285495602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose n 3 : ℤ) + (Nat.choose n 3 : ℤ) * A000225 (n + 1)

end

end A290031.P3600994172285495602

namespace A290031

/-- `C(n, 3)+C(n, 3)*A000225(n+1)` -/
def P3600994172285495602.Spec : Prop :=
  ∀ n, P3600994172285495602.a n = A290031 n

/-- Found by the tactic `unfold_references`. -/
theorem P3600994172285495602.correct : P3600994172285495602.Spec := by
  intro n
  simp only [A290031, Nat.add_sub_cancel, A290031.P3600994172285495602.a, A290031.P11188334914464403451.a, A000225, A000225.P6535533121115206393.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A290031

/-! ## A290031.P13418651878935381073

`A000051(n)*A007290(n)-A007290(n)`
-/

namespace A290031.P13418651878935381073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000051 n * A007290 n - A007290 n

end

end A290031.P13418651878935381073

namespace A290031

/-- `A000051(n)*A007290(n)-A007290(n)` -/
def P13418651878935381073.Spec : Prop :=
  ∀ n, P13418651878935381073.a n = A290031 n

/-- Found by the tactic `unfold_references`. -/
theorem P13418651878935381073.correct : P13418651878935381073.Spec := by
  intro n
  simp only [A290031, Nat.add_sub_cancel, A290031.P13418651878935381073.a, A290031.P11188334914464403451.a, A000051, A000051.P14067217022188782580.a, A007290, A007290.P9295456119697579818.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A290031

/-! ## A290031.P15163954518374286375

`A000079(n+1)*A050407(n+1)-A000079(n+1)`
-/

namespace A290031.P15163954518374286375
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (n + 1) * A050407 (n + 1) - A000079 (n + 1)

end

end A290031.P15163954518374286375

namespace A290031

/-- `A000079(n+1)*A050407(n+1)-A000079(n+1)` -/
def P15163954518374286375.Spec : Prop :=
  ∀ n, P15163954518374286375.a n = A290031 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15163954518374286375.correct : P15163954518374286375.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290031] [A290031.P15163954518374286375.a, A290031.P11188334914464403451.a] [A000079, A000079.P10855139691139572931.a, A050407, A050407.P1701616867197434212.a]

end A290031

/-! ## A290031.P755719442017645405

`n*A181407(n+2)/3`
-/

namespace A290031.P755719442017645405
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * A181407 (n + 2) : ℚ) / 3

end

end A290031.P755719442017645405

namespace A290031

/-- `n*A181407(n+2)/3` -/
def P755719442017645405.Spec : Prop :=
  ∀ n, P755719442017645405.a n = (A290031 n : ℚ)

end A290031

/-! ## A290031.P189181885279368954

`(n-2)*A128796(n)/3`
-/

namespace A290031.P189181885279368954
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((n : ℤ) - 2) * A128796 n : ℚ) / 3

end

end A290031.P189181885279368954

namespace A290031

/-- `(n-2)*A128796(n)/3` -/
def P189181885279368954.Spec : Prop :=
  ∀ n, P189181885279368954.a n = (A290031 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P189181885279368954.correct : P189181885279368954.Spec := by
  intro n
  simp only [A290031, Nat.add_sub_cancel, A290031.P189181885279368954.a, A290031.P11188334914464403451.a, A128796, A128796.P2345555735138113176.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A290031

/-! ## A290031.P4762202746902567866

`2^n*A007531(n)/3`
-/

namespace A290031.P4762202746902567866
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 ^ n : ℤ) * A007531 n : ℚ) / 3

end

end A290031.P4762202746902567866

namespace A290031

/-- `2^n*A007531(n)/3` -/
def P4762202746902567866.Spec : Prop :=
  ∀ n, P4762202746902567866.a n = (A290031 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P4762202746902567866.correct : P4762202746902567866.Spec := by
  intro n
  simp only [A290031, Nat.add_sub_cancel, A290031.P4762202746902567866.a, A290031.P11188334914464403451.a, A007531, A007531.P15538264737483534371.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A290031

/-! ## A290031.P9603038745418141153

`A000079(n+1)*A014557(2*n)/2`
-/

namespace A290031.P9603038745418141153
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000079 (n + 1) * A014557 (2 * n) : ℚ) / 2

end

end A290031.P9603038745418141153

namespace A290031

/-- `A000079(n+1)*A014557(2*n)/2` -/
def P9603038745418141153.Spec : Prop :=
  ∀ n, P9603038745418141153.a n = (A290031 n : ℚ)

end A290031

/-! ## A290031.P9061737507929594267

`A351632(n+1)/A060798(n+1)`
-/

namespace A290031.P9061737507929594267
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A351632 (n + 1) : ℚ) / (A060798 (n + 1) : ℚ)

end

end A290031.P9061737507929594267

namespace A290031

/-- `A351632(n+1)/A060798(n+1)` -/
def P9061737507929594267.Spec : Prop :=
  ∀ n, P9061737507929594267.a n = (A290031 n : ℚ)

end A290031

/-!
# A290032: a(0)=0; for n > 0, a(n) is the sum of the partial sums of binary digits of a(n-1) + 1, starting from the least significant digit, and given weights 1, 2, 2^2, etc.

The programs for A290032, there is no canonical definition to state claims against.
-/

/-! ## A290032.P2169499253772017084

`A045917(A351813(n+1))`
-/

namespace A290032.P2169499253772017084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045917 (A351813 (n + 1)).toNat

end

end A290032.P2169499253772017084

/-! ## A290032.P717789993085890362

`A048865(A281429(n))+n`
-/

namespace A290032.P717789993085890362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048865 (A281429 n).toNat + (n : ℤ)

end

end A290032.P717789993085890362

/-! ## A290032.P12386129624265240973

`A239703(A038154(n))+A003422(n)`
-/

namespace A290032.P12386129624265240973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239703 (A038154 n).toNat + A003422 n

end

end A290032.P12386129624265240973

/-!
# A290034: Number of set partitions of [n] having exactly five blocks of size > 1.

The programs for A290034, there is no canonical definition to state claims against.
-/

/-! ## A290034.P10226850682160704774

`A124324(eq[5, A055087(n)])`
-/

namespace A290034.P10226850682160704774
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055087 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124324 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A290034.P10226850682160704774

/-! ## A290034.P17422660230361982085

`A112493(eq[3, 8-col(n)])`
-/

namespace A290034.P17422660230361982085
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 - (SequenceMachineLib.triCol n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112493 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A290034.P17422660230361982085

/-!
# A290035: Number of set partitions of [n] having exactly six blocks of size > 1.

The programs for A290035, there is no canonical definition to state claims against.
-/

/-! ## A290035.P7035170768905449806

`A124324(eq[6, A055087(n)])`
-/

namespace A290035.P7035170768905449806
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055087 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124324 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A290035.P7035170768905449806

/-! ## A290035.P13167110236139466868

`A112493(eq[-1, 5-col(n)])`
-/

namespace A290035.P13167110236139466868
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 - (SequenceMachineLib.triCol n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112493 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A290035.P13167110236139466868

/-!
# A290036: Number of set partitions of [n] having exactly seven blocks of size > 1.

The programs for A290036, there is no canonical definition to state claims against.
-/

/-! ## A290036.P189291669519081765

`A124324(eq[7, A055087(n)])`
-/

namespace A290036.P189291669519081765
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055087 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124324 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A290036.P189291669519081765

/-! ## A290036.P13882396666878715841

`A112493(eq[1, 8-col(n)])`
-/

namespace A290036.P13882396666878715841
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 - (SequenceMachineLib.triCol n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112493 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A290036.P13882396666878715841

/-!
# A290037: Number of set partitions of [n] having exactly eight blocks of size > 1.

The programs for A290037, there is no canonical definition to state claims against.
-/

/-! ## A290037.P7530962518513185296

`A124324(eq[8, A055087(n)])`
-/

namespace A290037.P7530962518513185296
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055087 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124324 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A290037.P7530962518513185296

/-! ## A290037.P5065762497974125172

`A112493(eq[9, col(n)+1])`
-/

namespace A290037.P5065762497974125172
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112493 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A290037.P5065762497974125172

/-!
# A290038: Number of set partitions of [n] having exactly nine blocks of size > 1.

The programs for A290038, there is no canonical definition to state claims against.
-/

/-! ## A290038.P7279880242309444635

`A124324(eq[9, A055087(n)])`
-/

namespace A290038.P7279880242309444635
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055087 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124324 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A290038.P7279880242309444635

/-! ## A290038.P14787244082379497380

`A112493(eq[-1, 8-col(n)])`
-/

namespace A290038.P14787244082379497380
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 - (SequenceMachineLib.triCol n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112493 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A290038.P14787244082379497380

/-!
# A290039: Number of set partitions of [n] having exactly ten blocks of size > 1.

The programs for A290039, there is no canonical definition to state claims against.
-/

/-! ## A290039.P13810386041640298221

`A112493(eq[-2, 8-col(n)])`
-/

namespace A290039.P13810386041640298221
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 - (SequenceMachineLib.triCol n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112493 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A290039.P13810386041640298221

/-!
# A290042: a(n) = product of n consecutive primes starting with nextprime(a(n-1)), with a(0) = 1.

The programs for A290042, there is no canonical definition to state claims against.
-/

/-! ## A290042.P11569728632810080925

`A290043(A000124(n))-A037444(n)`
-/

namespace A290042.P11569728632810080925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290043 (A000124 n).toNat - A037444 n

end

end A290042.P11569728632810080925

/-!
# A290043: Prime factors of A290042.

The programs for A290043, there is no canonical definition to state claims against.
-/

/-! ## A290043.P583215321564742728

`p?[∑[A052512(A083202(n))]]`
-/

namespace A290043.P583215321564742728
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052512 (A083202 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A290043.P583215321564742728

/-!
# A290044: a(n) = |Sum_{k=0..n} (-1)^k*(2k)!!|.

The programs for A290044, there is no canonical definition to state claims against.
-/

/-! ## A290044.P5407550469256420936

`abs(∑[(-2)^n*n!])`
-/

namespace A290044.P5407550469256420936
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-2) ^ n * (Nat.factorial n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j|

end

end A290044.P5407550469256420936

/-! ## A290044.P10240699465214707832

`2^n*n!-a(n-1)` with `a(0)=1`
-/

namespace A290044.P10240699465214707832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (2 ^ n * Nat.factorial n : ℤ) - a (n - 1)

end

end A290044.P10240699465214707832

/-! ## A290044.P8004335471138084775

`∏[log2(lcm(2, 4^n))]-a(n-1)` with `a(0)=1`
-/

namespace A290044.P8004335471138084775
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (Nat.lcm 2 (4 ^ n) : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.rec [1] fun n a =>
  ∏ j ∈ Finset.range (n + 1), f1 j - a (n - 1)

end

end A290044.P8004335471138084775

/-! ## A290044.P18017910075069723414

`n!/2^-n-a(n-1)` with `a(0)=1`
-/

namespace A290044.P18017910075069723414
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (Nat.factorial n : ℚ) / (2 : ℚ) ^ (-(n : ℤ) : ℤ) - a (n - 1)

end

end A290044.P18017910075069723414

/-! ## A290044.P8925605718832832084

`record[2*T(n-1,k)*row(n)]-a(n-1)` with `a(0)=1`
-/

namespace A290044.P8925605718832832084
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  2 * SequenceMachineLib.triUp f1 n * SequenceMachineLib.triRow n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℤ) - a (n - 1)

end

end A290044.P8925605718832832084

/-! ## A290044.P4102271962931695639

`2*n*(a(n-2)+a(n-1))-a(n-1)` with `a(0)=1, a(1)=1`
-/

namespace A290044.P4102271962931695639
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  (2 * n : ℤ) * (a (n - 2) + a (n - 1)) - a (n - 1)

end

end A290044.P4102271962931695639

/-! ## A290044.P7247044797146878452

`∑{#}[n, #!*(n-#)!*C(n, #)²]-a(n-1)` with `a(0)=1`
-/

namespace A290044.P7247044797146878452
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ((∑ k ∈ Finset.range (f1 n + 1), Nat.factorial k * Nat.factorial ((n : ℤ) - (k : ℤ)).toNat * Nat.choose n k ^ 2 : ℕ) : ℤ) - a (n - 1)

end

end A290044.P7247044797146878452

/-! ## A290044.P12131906156523209793

`abs(∑[∏[-A004277(n)]])`
-/

namespace A290044.P12131906156523209793
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A004277 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j|

end

end A290044.P12131906156523209793

/-! ## A290044.P15040406152135768556

`A000165(n)-a(n-1)` with `a(0)=1`
-/

namespace A290044.P15040406152135768556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A000165 n - a (n - 1)

end

end A290044.P15040406152135768556

/-! ## A290044.P9581633483568611888

`A006882(2*n)-a(n-1)` with `a(0)=1`
-/

namespace A290044.P9581633483568611888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A006882 (2 * n) - a (n - 1)

end

end A290044.P9581633483568611888

/-!
# A290046: a(n) = |Sum_{k=0..n} (-1)^k*(3k)!!|.

The programs for A290046, there is no canonical definition to state claims against.
-/

/-! ## A290046.P9011240978454027645

`A006882(3*n)-a(n-1)` with `a(0)=1`
-/

namespace A290046.P9011240978454027645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A006882 (3 * n) - a (n - 1)

end

end A290046.P9011240978454027645

/-!
# A290052: Number of X-rays of n X n binary matrices with exactly n ones.

The programs for A290052, there is no canonical definition to state claims against.
-/

/-! ## A290052.P8537164478737064377

`A290057(∑[n²])`
-/

namespace A290052.P8537164478737064377
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290057 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A290052.P8537164478737064377

/-!
# A290054: Square array A(n,k), n>=0, k>=0, read by antidiagonals, where column k is the expansion of (Sum_{j>=0} x^(j^3))^k.

The programs for A290054, there is no canonical definition to state claims against.
-/

/-! ## A290054.P7078165476615284171

`A185284(A205573(n))+A052553(n)`
-/

namespace A290054.P7078165476615284171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185284 (A205573 n).toNat + A052553 n

end

end A290054.P7078165476615284171

/-! ## A290054.P408423858822122168

`A052553(n)^A186726(A068385(n+1))`
-/

namespace A290054.P408423858822122168
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A052553 n : ℚ) ^ (A186726 (A068385 (n + 1)).toNat : ℤ)

end

end A290054.P408423858822122168

/-! ## A290054.P12514293922221090008

`A052553(n)^A053840(A309858(n))`
-/

namespace A290054.P12514293922221090008
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A052553 n : ℚ) ^ (A053840 (A309858 n).toNat : ℤ)

end

end A290054.P12514293922221090008

/-! ## A290054.P18384670680091359013

`or(A025469(A047812(n+1)), A052553(n))`
-/

namespace A290054.P18384670680091359013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A025469 (A047812 (n + 1)).toNat) (A052553 n)

end

end A290054.P18384670680091359013

/-! ## A290054.P6369591461286479441

`A321537(A001511(A000009(n)))+A052553(n)`
-/

namespace A290054.P6369591461286479441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321537 (A001511 (A000009 n).toNat).toNat + A052553 n

end

end A290054.P6369591461286479441

/-! ## A290054.P14426918586524579294

`A052553(n)+A025909(A304465(A121061(n+1)))`
-/

namespace A290054.P14426918586524579294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052553 n + A025909 (A304465 (A121061 (n + 1)).toNat).toNat

end

end A290054.P14426918586524579294

/-! ## A290054.P13171625205659009020

`A341995(A322553(n+1))+A052553(n)`
-/

namespace A290054.P13171625205659009020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341995 (A322553 (n + 1)).toNat + A052553 n

end

end A290054.P13171625205659009020

/-!
# A290055: Expansion of x*(1 + 4*x + x^2)/((1 - x)^5*(1 + x)^4).

The programs for A290055, the canonical program `A290055.P1787559497525897581` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290055 has offset 0).

The definition of A290055 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((x+4x^2+x^3)/(1-x-4x^2+4x^3+6x^4-6x^5-4x^6+4x^7+x^8-x^9))` (program `A290055.P1787559497525897581`, by `A290055.P1787559497525897581.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A290055.P1787559497525897581

`ogf((x+4x^2+x^3)/(1-x-4x^2+4x^3+6x^4-6x^5-4x^6+4x^7+x^8-x^9))`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A290055

/-- `ogf((x+4x^2+x^3)/(1-x-4x^2+4x^3+6x^4-6x^5-4x^6+4x^7+x^8-x^9))` -/
def P1787559497525897581.Spec : Prop :=
  ∀ n, P1787559497525897581.a n = A290055 n

theorem P1787559497525897581.correct : P1787559497525897581.Spec := by
  intro n
  simp only [A290055]

end A290055

/-! ## A290055.P12727281191958805709

`∑[gcd(2, n)*A006918(n)]`
-/

namespace A290055.P12727281191958805709
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.gcd 2 n : ℤ) * A006918 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A290055.P12727281191958805709

namespace A290055

/-- `∑[gcd(2, n)*A006918(n)]` -/
def P12727281191958805709.Spec : Prop :=
  ∀ n, P12727281191958805709.a n = A290055 n

end A290055

/-! ## A290055.P1832080955176495236

`C(1+A024206(n+1), 2)-a(n-1)` with `a(0)=0`
-/

namespace A290055.P1832080955176495236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (Nat.choose (1 + A024206 (n + 1)).toNat 2 : ℤ) - a (n - 1)

end

end A290055.P1832080955176495236

namespace A290055

/-- `C(1+A024206(n+1), 2)-a(n-1)` -/
def P1832080955176495236.Spec : Prop :=
  ∀ n, P1832080955176495236.a n = A290055 n

end A290055

/-! ## A290055.P17283562416807351737

`∑[A006918(n)*A040001(n)]`
-/

namespace A290055.P17283562416807351737
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006918 n * A040001 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A290055.P17283562416807351737

namespace A290055

/-- `∑[A006918(n)*A040001(n)]` -/
def P17283562416807351737.Spec : Prop :=
  ∀ n, P17283562416807351737.a n = A290055 n

end A290055

/-! ## A290055.P13249061219571941108

`∑[A006918(n)*A134451(n)]`
-/

namespace A290055.P13249061219571941108
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006918 n * A134451 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A290055.P13249061219571941108

namespace A290055

/-- `∑[A006918(n)*A134451(n)]` -/
def P13249061219571941108.Spec : Prop :=
  ∀ n, P13249061219571941108.a n = A290055 n

end A290055

/-! ## A290055.P12119354649261648746

`∑[∑[A229834(n)]-A229834(n)]`
-/

namespace A290055.P12119354649261648746
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229834 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - A229834 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A290055.P12119354649261648746

namespace A290055

/-- `∑[∑[A229834(n)]-A229834(n)]` -/
def P12119354649261648746.Spec : Prop :=
  ∀ n, P12119354649261648746.a n = A290055 n

end A290055

/-! ## A290055.P10472943195614932666

`∑[Δ[A007494(n)]*A006918(n)]`
-/

namespace A290055.P10472943195614932666
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007494 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) - f2 n) * A006918 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A290055.P10472943195614932666

namespace A290055

/-- `∑[Δ[A007494(n)]*A006918(n)]` -/
def P10472943195614932666.Spec : Prop :=
  ∀ n, P10472943195614932666.a n = A290055 n

end A290055

/-! ## A290055.P14590806738777548394

`∑[(A059841(n)+1)*A006918(n)]`
-/

namespace A290055.P14590806738777548394
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A059841 n + 1) * A006918 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A290055.P14590806738777548394

namespace A290055

/-- `∑[(A059841(n)+1)*A006918(n)]` -/
def P14590806738777548394.Spec : Prop :=
  ∀ n, P14590806738777548394.a n = A290055 n

end A290055

/-! ## A290055.P11300524869689406147

`∑[(2-A000035(n))*A006918(n)]`
-/

namespace A290055.P11300524869689406147
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - A000035 n) * A006918 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A290055.P11300524869689406147

namespace A290055

/-- `∑[(2-A000035(n))*A006918(n)]` -/
def P11300524869689406147.Spec : Prop :=
  ∀ n, P11300524869689406147.a n = A290055 n

end A290055

/-! ## A290055.P540567383963710929

`∑[2/A000034(n)*A006918(n)]`
-/

namespace A290055.P540567383963710929
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 / (A000034 n : ℚ) * (A006918 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A290055.P540567383963710929

namespace A290055

/-- `∑[2/A000034(n)*A006918(n)]` -/
def P540567383963710929.Spec : Prop :=
  ∀ n, P540567383963710929.a n = (A290055 n : ℚ)

end A290055

/-! ## A290055.P5419102043433210941

`∑[A000034(A008611(n))*A006918(n)]`
-/

namespace A290055.P5419102043433210941
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 (A008611 n).toNat * A006918 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A290055.P5419102043433210941

namespace A290055

/-- `∑[A000034(A008611(n))*A006918(n)]` -/
def P5419102043433210941.Spec : Prop :=
  ∀ n, P5419102043433210941.a n = A290055 n

end A290055

/-! ## A290055.P11590277457732753029

`∑[A000034(n+1)*A006918(n)]`
-/

namespace A290055.P11590277457732753029
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 (n + 1) * A006918 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A290055.P11590277457732753029

namespace A290055

/-- `∑[A000034(n+1)*A006918(n)]` -/
def P11590277457732753029.Spec : Prop :=
  ∀ n, P11590277457732753029.a n = A290055 n

end A290055

/-! ## A290055.P7929350260924929557

`∑[∑[A110660(n+1)]/A040001(n+1)]`
-/

namespace A290055.P7929350260924929557
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110660 (n + 1)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℤ) : ℚ) / (A040001 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A290055.P7929350260924929557

namespace A290055

/-- `∑[∑[A110660(n+1)]/A040001(n+1)]` -/
def P7929350260924929557.Spec : Prop :=
  ∀ n, P7929350260924929557.a n = (A290055 n : ℚ)

end A290055

/-! ## A290055.P8260617230621895856

`∑[A006584(n+2)/(1+n%2)]`
-/

namespace A290055.P8260617230621895856
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A006584 (n + 2) : ℚ) / ((1 + n % 2 : ℕ) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A290055.P8260617230621895856

namespace A290055

/-- `∑[A006584(n+2)/(1+n%2)]` -/
def P8260617230621895856.Spec : Prop :=
  ∀ n, P8260617230621895856.a n = (A290055 n : ℚ)

end A290055

/-!
# A290056: Number of cliques in the n-triangular graph.

The programs for A290056, the canonical program `A290056.P11044424890120168760` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290056 has offset 1).

The definition of A290056 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A290056.P11044424890120168760

`1+C(n+1, 2)+(2^n-(n+1))*(n+1)+C(n+1, 3)`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A290056

/-- `1+C(n+1, 2)+(2^n-(n+1))*(n+1)+C(n+1, 3)` -/
def P11044424890120168760.Spec : Prop :=
  ∀ n, P11044424890120168760.a n = A290056 (n + 1)

theorem P11044424890120168760.correct : P11044424890120168760.Spec := by
  intro n
  simp only [A290056, Nat.add_sub_cancel]

end A290056

/-! ## A290056.P16996127854107224064

`ogf((1-6x+18x^2-29x^3+21x^4-4x^5)/(1-8x+26x^2-44x^3+41x^4-20x^5+4x^6))`
-/

namespace A290056.P16996127854107224064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -6, 18, -29, 21, -4] [1, -8, 26, -44, 41, -20, 4] n

end

end A290056.P16996127854107224064

namespace A290056

/-- `ogf((1-6x+18x^2-29x^3+21x^4-4x^5)/(1-8x+26x^2-44x^3+41x^4-20x^5+4x^6))` -/
def P16996127854107224064.Spec : Prop :=
  ∀ n, P16996127854107224064.a n = A290056 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P16996127854107224064.correct : P16996127854107224064.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A290056, Nat.add_sub_cancel, A290056.P16996127854107224064.a, A290056.P11044424890120168760.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A290056

/-! ## A290056.P11864199333908760075

`A188626(n+2)+∑[∑[n-2]]`
-/

namespace A290056.P11864199333908760075
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188626 (n + 2) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A290056.P11864199333908760075

namespace A290056

/-- `A188626(n+2)+∑[∑[n-2]]` -/
def P11864199333908760075.Spec : Prop :=
  ∀ n, P11864199333908760075.a n = A290056 (n + 1)

end A290056

/-! ## A290056.P6370624245585460693

`A005581(n)+∑[A066368(n)]`
-/

namespace A290056.P6370624245585460693
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066368 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005581 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A290056.P6370624245585460693

namespace A290056

/-- `A005581(n)+∑[A066368(n)]` -/
def P6370624245585460693.Spec : Prop :=
  ∀ n, P6370624245585460693.a n = A290056 (n + 1)

end A290056

/-! ## A290056.P102863388010778966

`A105163(n+1)+A092442(n)`
-/

namespace A290056.P102863388010778966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105163 (n + 1) + A092442 n

end

end A290056.P102863388010778966

namespace A290056

/-- `A105163(n+1)+A092442(n)` -/
def P102863388010778966.Spec : Prop :=
  ∀ n, P102863388010778966.a n = A290056 (n + 1)

end A290056

/-! ## A290056.P4976332145522421233

`∑[A001792(n)]+1-A081498(n+1)`
-/

namespace A290056.P4976332145522421233
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001792 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (1 - A081498 (n + 1))

end

end A290056.P4976332145522421233

namespace A290056

/-- `∑[A001792(n)]+1-A081498(n+1)` -/
def P4976332145522421233.Spec : Prop :=
  ∀ n, P4976332145522421233.a n = A290056 (n + 1)

end A290056

/-! ## A290056.P17541024850444476735

`(n+1)*A000295(n)+A000292(n)+1`
-/

namespace A290056.P17541024850444476735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A000295 n + (A000292 n + 1)

end

end A290056.P17541024850444476735

namespace A290056

/-- `(n+1)*A000295(n)+A000292(n)+1` -/
def P17541024850444476735.Spec : Prop :=
  ∀ n, P17541024850444476735.a n = A290056 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17541024850444476735.correct : P17541024850444476735.Spec := by
  intro n
  simp only [A290056, Nat.add_sub_cancel, A290056.P17541024850444476735.a, A290056.P11044424890120168760.a, A000292, A000292.P18322089543142633594.a, A000295, A000295.P9955939544913215267.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A290056

/-! ## A290056.P5816719919343276255

`A000292(n)+A048470(n)-A000096(n)`
-/

namespace A290056.P5816719919343276255
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000292 n + (A048470 n - A000096 n)

end

end A290056.P5816719919343276255

namespace A290056

/-- `A000292(n)+A048470(n)-A000096(n)` -/
def P5816719919343276255.Spec : Prop :=
  ∀ n, P5816719919343276255.a n = A290056 (n + 1)

end A290056

/-!
# A290058: Number of X-rays of n X n binary matrices with exactly floor(n^2/2) ones.

The programs for A290058, there is no canonical definition to state claims against.
-/

/-! ## A290058.P9850207720004849035

`A233187(a(n-1))` with `a(0)=1, a(1)=1, a(2)=4`
-/

namespace A290058.P9850207720004849035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 4] fun n a =>
  A233187 (a (n - 1)).toNat

end

end A290058.P9850207720004849035

/-!
# A290059: a(n) = binomial(2*prime(n)-1, prime(n)-1) where prime(n) is the n-th prime.

The programs for A290059, the canonical program `A290059.P1064016935964577377` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290059 has offset 1).

The definition of A290059 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `C(2*A000040(n+1)-1, A000040(n+1))` (program `A290059.P1064016935964577377`, by `A290059.P1064016935964577377.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A290059.P1064016935964577377

`C(2*A000040(n+1)-1, A000040(n+1))`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A290059

/-- `C(2*A000040(n+1)-1, A000040(n+1))` -/
def P1064016935964577377.Spec : Prop :=
  ∀ n, (P1064016935964577377.a n : ℤ) = A290059 (n + 1)

theorem P1064016935964577377.correct : P1064016935964577377.Spec := by
  intro n
  simp only [A290059, Nat.add_sub_cancel]

end A290059

/-! ## A290059.P732817892091556479

`C(2*A000040(n+1)-1, A000040(n+1)-1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A290059.P732817892091556479
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 * A000040 (n + 1) - 1).toNat (A000040 (n + 1) - 1).toNat

end

end A290059.P732817892091556479

namespace A290059

/-- `C(2*A000040(n+1)-1, A000040(n+1)-1)` -/
def P732817892091556479.Spec : Prop :=
  ∀ n, (P732817892091556479.a n : ℤ) = A290059 (n + 1)

end A290059

/-! ## A290059.P24022635662512327

`A088218(eq[1, ∑{e}[n, #]])`
-/

namespace A290059.P24022635662512327
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n), Nat.factorization (f3 n) p

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088218 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A290059.P24022635662512327

namespace A290059

/-- `A088218(eq[1, ∑{e}[n, #]])` -/
def P24022635662512327.Spec : Prop :=
  ∀ n, P24022635662512327.a n = A290059 (n + 1)

end A290059

/-! ## A290059.P754580772685521759

`record[∏{p}[n+2, A088218(#)]]`
-/

namespace A290059.P754580772685521759
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), A088218 p

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A290059.P754580772685521759

namespace A290059

/-- `record[∏{p}[n+2, A088218(#)]]` -/
def P754580772685521759.Spec : Prop :=
  ∀ n, P754580772685521759.a n = A290059 (n + 1)

end A290059

/-! ## A290059.P6775165276478917365

`A001700(A006093(n+1))`
-/

namespace A290059.P6775165276478917365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001700 (A006093 (n + 1)).toNat

end

end A290059.P6775165276478917365

namespace A290059

/-- `A001700(A006093(n+1))` -/
def P6775165276478917365.Spec : Prop :=
  ∀ n, P6775165276478917365.a n = A290059 (n + 1)

end A290059

/-!
# A290061: a(n) = (1/24)*(n + 3)*(3*n^3 + 5*n^2 - 6*n + 16).

The programs for A290061, the canonical program `A290061.P13580417884600533758` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290061 has offset 1).

The definition of A290061 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `1/24*(n+4)*(3*(n+1)^3+5*(n+1)²-6*(n+1)+16)` (program `A290061.P15556925034874235712`, by `A290061.P15556925034874235712.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A290061.P4262870255396304373

`ogf((3-5x+11x^2-8x^3+2x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A290061.P4262870255396304373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -5, 11, -8, 2] [1, -5, 10, -10, 5, -1] n

end

end A290061.P4262870255396304373

namespace A290061

/-- `ogf((3-5x+11x^2-8x^3+2x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P4262870255396304373.Spec : Prop :=
  ∀ n, P4262870255396304373.a n = A290061 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P4262870255396304373.correct : P4262870255396304373.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A290061, Nat.add_sub_cancel, A290061.P4262870255396304373.a, A290061.P13580417884600533758.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A290061

/-! ## A290061.P10432366853707357544

`(n+4)*(3*(n+1)^3+5*(n+1)²-6*(n+1)+16)/24`
-/

namespace A290061.P10432366853707357544
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 4 : ℤ) * ((3 * (n + 1) ^ 3 + 5 * (n + 1) ^ 2 : ℤ) - (6 * (n + 1) : ℤ) + 16) : ℚ) / 24

end

end A290061.P10432366853707357544

namespace A290061

/-- `(n+4)*(3*(n+1)^3+5*(n+1)²-6*(n+1)+16)/24` -/
def P10432366853707357544.Spec : Prop :=
  ∀ n, P10432366853707357544.a n = (A290061 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P10432366853707357544.correct : P10432366853707357544.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp [A290061, Nat.add_sub_cancel, A290061.P10432366853707357544.a, A290061.P13580417884600533758.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 5 =>
      have h1 := ih (m + 4) (by omega)
      have h2 := ih (m + 3) (by omega)
      have h3 := ih (m + 2) (by omega)
      have h4 := ih (m + 1) (by omega)
      have h5 := ih m (by omega)
      simp only [A290061, Nat.add_sub_cancel, A290061.P10432366853707357544.a, A290061.P13580417884600533758.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 h5 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega, show m + 4 < m + 5 by omega, show m + 3 < m + 5 by omega, show m + 2 < m + 5 by omega, show m + 1 < m + 5 by omega, show m < m + 5 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 h5 ⊢
      rw [← h1, ← h2, ← h3, ← h4, ← h5]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A290061

/-! ## A290061.P15556925034874235712

`1/24*(n+4)*(3*(n+1)^3+5*(n+1)²-6*(n+1)+16)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A290061.P15556925034874235712
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 24 * (n + 4 : ℚ) * ((3 * (n + 1) ^ 3 + 5 * (n + 1) ^ 2 : ℤ) - (6 * (n + 1) : ℤ) + 16 : ℚ)

end

end A290061.P15556925034874235712

namespace A290061

/-- `1/24*(n+4)*(3*(n+1)^3+5*(n+1)²-6*(n+1)+16)` -/
def P15556925034874235712.Spec : Prop :=
  ∀ n, P15556925034874235712.a n = (A290061 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P15556925034874235712.correct : P15556925034874235712.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp [A290061, Nat.add_sub_cancel, A290061.P15556925034874235712.a, A290061.P13580417884600533758.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 5 =>
      have h1 := ih (m + 4) (by omega)
      have h2 := ih (m + 3) (by omega)
      have h3 := ih (m + 2) (by omega)
      have h4 := ih (m + 1) (by omega)
      have h5 := ih m (by omega)
      simp only [A290061, Nat.add_sub_cancel, A290061.P15556925034874235712.a, A290061.P13580417884600533758.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 h5 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega, show m + 4 < m + 5 by omega, show m + 3 < m + 5 by omega, show m + 2 < m + 5 by omega, show m + 1 < m + 5 by omega, show m < m + 5 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 h5 ⊢
      rw [← h1, ← h2, ← h3, ← h4, ← h5]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A290061

/-! ## A290061.P13580417884600533758

`5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` with `a(0)=3, a(1)=10, a(2)=31, a(3)=77, a(4)=162`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A290061

/-- `5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` -/
def P13580417884600533758.Spec : Prop :=
  ∀ n, P13580417884600533758.a n = A290061 (n + 1)

theorem P13580417884600533758.correct : P13580417884600533758.Spec := by
  intro n
  simp only [A290061, Nat.add_sub_cancel]

end A290061

/-! ## A290061.P1859045960604790932

`∑[C(n+3, 2)*n+1]+2`
-/

namespace A290061.P1859045960604790932
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 3) 2 * n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2

end

end A290061.P1859045960604790932

namespace A290061

/-- `∑[C(n+3, 2)*n+1]+2` -/
def P1859045960604790932.Spec : Prop :=
  ∀ n, (P1859045960604790932.a n : ℤ) = A290061 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P1859045960604790932.correct : P1859045960604790932.Spec := by
  sequence_tactic Tactics.keepers_merged [A290061] [A290061.P1859045960604790932.f1, A290061.P1859045960604790932.a, A290061.P13580417884600533758.a] []

end A290061

/-! ## A290061.P4224714235168183219

`∑[∑[∑[a(n-1)+3]]]+2` with `a(0)=1, a(1)=5`
-/

namespace A290061.P4224714235168183219
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.rec [1, 5] fun n f3 =>
  f3 (n - 1) + 3

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2

end

end A290061.P4224714235168183219

namespace A290061

/-- `∑[∑[∑[a(n-1)+3]]]+2` -/
def P4224714235168183219.Spec : Prop :=
  ∀ n, (P4224714235168183219.a n : ℤ) = A290061 (n + 1)

end A290061

/-! ## A290061.P5031605569559260640

`A290312(n)+2`
-/

namespace A290061.P5031605569559260640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290312 n + 2

end

end A290061.P5031605569559260640

namespace A290061

/-- `A290312(n)+2` -/
def P5031605569559260640.Spec : Prop :=
  ∀ n, P5031605569559260640.a n = A290061 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5031605569559260640.correct : P5031605569559260640.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290061] [A290061.P5031605569559260640.a, A290061.P13580417884600533758.a] [A290312, A290312.P15030326888209738730.a]

end A290061

/-! ## A290061.P17926989229680659465

`∑[A127736(n+1)]+2`
-/

namespace A290061.P17926989229680659465
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127736 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2

end

end A290061.P17926989229680659465

namespace A290061

/-- `∑[A127736(n+1)]+2` -/
def P17926989229680659465.Spec : Prop :=
  ∀ n, P17926989229680659465.a n = A290061 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17926989229680659465.correct : P17926989229680659465.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290061] [A290061.P17926989229680659465.f1, A290061.P17926989229680659465.a, A290061.P13580417884600533758.a] [A127736, A127736.P1544195889050059924.a]

end A290061

/-! ## A290061.P12655145726099563226

`∑[(A000217(round(sqrt(n²+1)))+n)*(n+2)+1]`
-/

namespace A290061.P12655145726099563226
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000217 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat + (n : ℤ)) * (n + 2 : ℤ) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A290061.P12655145726099563226

namespace A290061

/-- `∑[(A000217(round(sqrt(n²+1)))+n)*(n+2)+1]` -/
def P12655145726099563226.Spec : Prop :=
  ∀ n, P12655145726099563226.a n = A290061 (n + 1)

end A290061

/-! ## A290061.P12371375825324455115

`A363256(n)+A363256(n)+A116699(n+1)`
-/

namespace A290061.P12371375825324455115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363256 n + (A363256 n + A116699 (n + 1))

end

end A290061.P12371375825324455115

namespace A290061

/-- `A363256(n)+A363256(n)+A116699(n+1)` -/
def P12371375825324455115.Spec : Prop :=
  ∀ n, P12371375825324455115.a n = A290061 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12371375825324455115.correct : P12371375825324455115.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290061] [A290061.P12371375825324455115.a, A290061.P13580417884600533758.a] [A116699, A116699.P15111731721590890983.a, A363256, A363256.P16364204772609489346.a]

end A290061

/-!
# A290062: Binary representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 633", based on the 5-celled von Neumann neighborhood.

The programs for A290062, there is no canonical definition to state claims against.
-/

/-! ## A290062.P1864705975048411001

`A289038(n)+A288050(n)-A287979(n)`
-/

namespace A290062.P1864705975048411001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289038 n + A288050 n - A287979 n

end

end A290062.P1864705975048411001

/-! ## A290062.P3987751207108550872

`A288895(n)+A288336(n)-A287979(n)`
-/

namespace A290062.P3987751207108550872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288895 n + A288336 n - A287979 n

end

end A290062.P3987751207108550872

/-! ## A290062.P3930832029152476737

`A289406(n)+A288012(n)-A287979(n)`
-/

namespace A290062.P3930832029152476737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289406 n + A288012 n - A287979 n

end

end A290062.P3930832029152476737

/-! ## A290062.P17425465762741560361

`A289407(n)+A288013(n)-A287979(n)`
-/

namespace A290062.P17425465762741560361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289407 n + A288013 n - A287979 n

end

end A290062.P17425465762741560361

/-! ## A290062.P17773579649187340148

`A289375(n)+A288435(n)-A287979(n)`
-/

namespace A290062.P17773579649187340148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289375 n + A288435 n - A287979 n

end

end A290062.P17773579649187340148

/-! ## A290062.P10834940733943109945

`A289937(n)+A288121(n)-A287979(n)`
-/

namespace A290062.P10834940733943109945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289937 n + A288121 n - A287979 n

end

end A290062.P10834940733943109945

/-! ## A290062.P9951294236848894421

`A289963(n)+A288393(n)-A287979(n)`
-/

namespace A290062.P9951294236848894421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289963 n + A288393 n - A287979 n

end

end A290062.P9951294236848894421

/-! ## A290062.P10513930731520801706

`A289929(n)+A288642(n)-A287979(n)`
-/

namespace A290062.P10513930731520801706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289929 n + A288642 n - A287979 n

end

end A290062.P10513930731520801706

/-! ## A290062.P2972664777823253604

`A000042(n+1)-(A287979(n)-A000007(n))`
-/

namespace A290062.P2972664777823253604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000042 (n + 1) - (A287979 n - A000007 n)

end

end A290062.P2972664777823253604

/-!
# A290063: Binary representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 633", based on the 5-celled von Neumann neighborhood.

The programs for A290063, there is no canonical definition to state claims against.
-/

/-! ## A290063.P12977831835041170744

`A007088(A290065(n))`
-/

namespace A290063.P12977831835041170744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A290065 n).toNat

end

end A290063.P12977831835041170744

/-! ## A290063.P4662234894601215183

`A305989(A290064(n))`
-/

namespace A290063.P4662234894601215183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305989 (A290064 n).toNat

end

end A290063.P4662234894601215183

/-! ## A290063.P8699664588612240653

`A130556(A313758(n))`
-/

namespace A290063.P8699664588612240653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130556 (A313758 n).toNat

end

end A290063.P8699664588612240653

/-!
# A290064: Decimal representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 633", based on the 5-celled von Neumann neighborhood.

The programs for A290064, there is no canonical definition to state claims against.
-/

/-! ## A290064.P16720687973670795193

`A095121(n)+1-A287981(n)`
-/

namespace A290064.P16720687973670795193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095121 n + (1 - A287981 n)

end

end A290064.P16720687973670795193

/-! ## A290064.P2910976209173273337

`xor(record[A324821(1+n)], A287981(n))`
-/

namespace A290064.P2910976209173273337
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324821 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) (A287981 n)

end

end A290064.P2910976209173273337

/-! ## A290064.P316031379135791442

`A052955(A004277(n))-A287981(n)`
-/

namespace A290064.P316031379135791442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052955 (A004277 n).toNat - A287981 n

end

end A290064.P316031379135791442

/-! ## A290064.P8863732867026275644

`xor(A287981(n), A324821(A008578(n+1)))`
-/

namespace A290064.P8863732867026275644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A287981 n) (A324821 (A008578 (n + 1)).toNat)

end

end A290064.P8863732867026275644

/-! ## A290064.P18423464079753871211

`A289040(n)+A288052(n)-A287981(n)`
-/

namespace A290064.P18423464079753871211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289040 n + A288052 n - A287981 n

end

end A290064.P18423464079753871211

/-! ## A290064.P6731016611897579619

`A288897(n)+A288338(n)-A287981(n)`
-/

namespace A290064.P6731016611897579619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288897 n + A288338 n - A287981 n

end

end A290064.P6731016611897579619

/-! ## A290064.P684180344453443374

`A288898(n)+A288339(n)-A287981(n)`
-/

namespace A290064.P684180344453443374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288898 n + A288339 n - A287981 n

end

end A290064.P684180344453443374

/-! ## A290064.P9709897680168652660

`A289409(n)+A288015(n)-A287981(n)`
-/

namespace A290064.P9709897680168652660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289409 n + A288015 n - A287981 n

end

end A290064.P9709897680168652660

/-! ## A290064.P13723665054574477843

`A289774(n)+A288044(n)-A287981(n)`
-/

namespace A290064.P13723665054574477843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289774 n + A288044 n - A287981 n

end

end A290064.P13723665054574477843

/-! ## A290064.P13483247329618996983

`A289775(n)+A288045(n)-A287981(n)`
-/

namespace A290064.P13483247329618996983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289775 n + A288045 n - A287981 n

end

end A290064.P13483247329618996983

/-! ## A290064.P17574193754792544536

`A287982(n)+A290065(n)-A287981(n)`
-/

namespace A290064.P17574193754792544536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287982 n + (A290065 n - A287981 n)

end

end A290064.P17574193754792544536

/-! ## A290064.P15200551178343045493

`A288396(n)-(A287981(n)-A289966(n))`
-/

namespace A290064.P15200551178343045493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288396 n - (A287981 n - A289966 n)

end

end A290064.P15200551178343045493

/-! ## A290064.P1582219014325612607

`A126646(n)-A287981(n)%A000079(n)`
-/

namespace A290064.P1582219014325612607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126646 n - Int.tmod (A287981 n) (A000079 n)

end

end A290064.P1582219014325612607

/-! ## A290064.P418232735556660430

`or(A126646(n)-A287981(n), A287982(n))`
-/

namespace A290064.P418232735556660430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A126646 n - A287981 n) (A287982 n)

end

end A290064.P418232735556660430

/-!
# A290065: Decimal representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 633", based on the 5-celled von Neumann neighborhood.

The programs for A290065, there is no canonical definition to state claims against.
-/

/-! ## A290065.P3308965946999384184

`A095121(n)+1-A287982(n)`
-/

namespace A290065.P3308965946999384184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095121 n + (1 - A287982 n)

end

end A290065.P3308965946999384184

/-! ## A290065.P12045277732977205113

`or(1, A126646(n)-A287982(n))`
-/

namespace A290065.P12045277732977205113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A126646 n - A287982 n)

end

end A290065.P12045277732977205113

/-! ## A290065.P6699113412954708634

`xor(record[A324821(n+1)], A287982(n))`
-/

namespace A290065.P6699113412954708634
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324821 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) (A287982 n)

end

end A290065.P6699113412954708634

/-! ## A290065.P7862512104933609557

`or(1, A000225(n+1)-A287982(n))`
-/

namespace A290065.P7862512104933609557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A000225 (n + 1) - A287982 n)

end

end A290065.P7862512104933609557

/-! ## A290065.P2885566046245944500

`A052955(A004277(n))-A287982(n)`
-/

namespace A290065.P2885566046245944500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052955 (A004277 n).toNat - A287982 n

end

end A290065.P2885566046245944500

/-! ## A290065.P8298801880562742670

`A052955(A004273(n)+1)-A287982(n)`
-/

namespace A290065.P8298801880562742670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052955 (A004273 n + 1).toNat - A287982 n

end

end A290065.P8298801880562742670

/-! ## A290065.P8802339513770238431

`xor(A287982(n), A324821(A008578(n+1)))`
-/

namespace A290065.P8802339513770238431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A287982 n) (A324821 (A008578 (n + 1)).toNat)

end

end A290065.P8802339513770238431

/-! ## A290065.P11707754202888202058

`A289409(n)+A288015(n)-A287982(n)`
-/

namespace A290065.P11707754202888202058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289409 n + A288015 n - A287982 n

end

end A290065.P11707754202888202058

/-! ## A290065.P13515815764372539630

`A289775(n)+A288045(n)-A287982(n)`
-/

namespace A290065.P13515815764372539630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289775 n + A288045 n - A287982 n

end

end A290065.P13515815764372539630

/-! ## A290065.P2038262537621838470

`A287981(n)+A290064(n)-A287982(n)`
-/

namespace A290065.P2038262537621838470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287981 n + (A290064 n - A287982 n)

end

end A290065.P2038262537621838470

/-! ## A290065.P1326265121699221042

`A126646(n)+A097331(A255049(n))-A287982(n)`
-/

namespace A290065.P1326265121699221042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126646 n + (A097331 (A255049 n).toNat - A287982 n)

end

end A290065.P1326265121699221042

/-!
# A290066: Binary representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 637", based on the 5-celled von Neumann neighborhood.

The programs for A290066, there is no canonical definition to state claims against.
-/

/-! ## A290066.P16897887501471711057

`A007088(A290068(n))`
-/

namespace A290066.P16897887501471711057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A290068 n).toNat

end

end A290066.P16897887501471711057

/-! ## A290066.P13027090240303942484

`A185544(2*A290068(n))`
-/

namespace A290066.P13027090240303942484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185544 (2 * A290068 n).toNat

end

end A290066.P13027090240303942484

/-! ## A290066.P8293035112660747410

`A289967(n)-A011731(A020012(n))`
-/

namespace A290066.P8293035112660747410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289967 n - A011731 (A020012 n).toNat

end

end A290066.P8293035112660747410

/-! ## A290066.P17453489003435545025

`A289967(n)-A056978(A007097(n))`
-/

namespace A290066.P17453489003435545025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289967 n - A056978 (A007097 n).toNat

end

end A290066.P17453489003435545025

/-!
# A290067: Binary representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 637", based on the 5-celled von Neumann neighborhood.

The programs for A290067, there is no canonical definition to state claims against.
-/

/-! ## A290067.P517375007775201986

`A007088(A290069(n))`
-/

namespace A290067.P517375007775201986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A290069 n).toNat

end

end A290067.P517375007775201986

/-! ## A290067.P2169367772880133912

`A185544(2*A290069(n))`
-/

namespace A290067.P2169367772880133912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185544 (2 * A290069 n).toNat

end

end A290067.P2169367772880133912

/-! ## A290067.P1478691285366684477

`A305989(A290068(n)/A294775(n))`
-/

namespace A290067.P1478691285366684477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305989 (SequenceMachineLib.roundAway ((A290068 n : ℚ) / (A294775 n : ℚ))).toNat

end

end A290067.P1478691285366684477

/-! ## A290067.P5587908334071670958

`A305989(A290068(n))`
-/

namespace A290067.P5587908334071670958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305989 (A290068 n).toNat

end

end A290067.P5587908334071670958

/-!
# A290068: Decimal representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 637", based on the 5-celled von Neumann neighborhood.

The programs for A290068, there is no canonical definition to state claims against.
-/

/-! ## A290068.P11905695238410051653

`A065033(A289969(n)+A289961(n))`
-/

namespace A290068.P11905695238410051653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 (A289969 n + A289961 n).toNat

end

end A290068.P11905695238410051653

/-! ## A290068.P4784951468374503893

`A289961(n)+A236109(A023431(n))`
-/

namespace A290068.P4784951468374503893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289961 n + A236109 (A023431 n).toNat

end

end A290068.P4784951468374503893

/-! ## A290068.P13749745227493879557

`A289961(n)+A162641(A339402(n))`
-/

namespace A290068.P13749745227493879557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289961 n + A162641 (A339402 n).toNat

end

end A290068.P13749745227493879557

/-! ## A290068.P6688993187052003326

`A289935(n)-A011731(A020012(n))`
-/

namespace A290068.P6688993187052003326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289935 n - A011731 (A020012 n).toNat

end

end A290068.P6688993187052003326

/-!
# A290069: Decimal representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 637", based on the 5-celled von Neumann neighborhood.

The programs for A290069, there is no canonical definition to state claims against.
-/

/-! ## A290069.P10925044431866928147

`A325401(A000265(A290068(n)))`
-/

namespace A290069.P10925044431866928147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325401 (A000265 (A290068 n).toNat).toNat

end

end A290069.P10925044431866928147

/-! ## A290069.P12490582887558235254

`A325401(A290068(n))`
-/

namespace A290069.P12490582887558235254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325401 (A290068 n).toNat

end

end A290069.P12490582887558235254

/-! ## A290069.P16919875102468034576

`A281589(lcm(2, A290068(n)))`
-/

namespace A290069.P16919875102468034576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281589 (Int.lcm 2 (A290068 n))

end

end A290069.P16919875102468034576

/-! ## A290069.P5857951466195435764

`A030101(A290068(n)/A294775(n))`
-/

namespace A290069.P5857951466195435764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030101 (SequenceMachineLib.roundAway ((A290068 n : ℚ) / (A294775 n : ℚ))).toNat

end

end A290069.P5857951466195435764

/-! ## A290069.P3226155585408912931

`A030101(A290068(n))`
-/

namespace A290069.P3226155585408912931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030101 (A290068 n).toNat

end

end A290069.P3226155585408912931

/-!
# A290070: Binary representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 641", based on the 5-celled von Neumann neighborhood.

The programs for A290070, the canonical program `A290070.P6745444455141305829` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290070 has offset 0).

The definition of A290070 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 100 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A290070.P11984452526449842702

`ogf((1+90x^3+100x^4)/(1-10x-x^2+10x^3))`
-/

namespace A290070.P11984452526449842702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 0, 90, 100] [1, -10, -1, 10] n

end

end A290070.P11984452526449842702

namespace A290070

/-- `ogf((1+90x^3+100x^4)/(1-10x-x^2+10x^3))` -/
def P11984452526449842702.Spec : Prop :=
  ∀ n, P11984452526449842702.a n = A290070 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11984452526449842702.correct : P11984452526449842702.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290070] [A290070.P11984452526449842702.a, A290070.P6745444455141305829.a] [A290111, A290111.P6308211452929282687.a]

end A290070

/-! ## A290070.P6745444455141305829

`A290111(n)-n%2`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A290070

/-- `A290111(n)-n%2` -/
def P6745444455141305829.Spec : Prop :=
  ∀ n, P6745444455141305829.a n = A290070 n

theorem P6745444455141305829.correct : P6745444455141305829.Spec := by
  intro n
  simp only [A290070]

end A290070

/-! ## A290070.P2081704732329552189

`A290111(n)-A000035(n)`
-/

namespace A290070.P2081704732329552189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290111 n - A000035 n

end

end A290070.P2081704732329552189

namespace A290070

/-- `A290111(n)-A000035(n)` -/
def P2081704732329552189.Spec : Prop :=
  ∀ n, P2081704732329552189.a n = A290070 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P2081704732329552189.correct : P2081704732329552189.Spec := by
  sequence_tactic Tactics.offset_window_closers [A290070] [A290070.P2081704732329552189.a, A290070.P6745444455141305829.a] []

end A290070

/-! ## A290070.P2289787848158687540

`A290111(n)-log2(A000034(n))`
-/

namespace A290070.P2289787848158687540
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A290111 n : ℝ) - Real.logb 2 (A000034 n : ℝ)

end

end A290070.P2289787848158687540

namespace A290070

/-- `A290111(n)-log2(A000034(n))` -/
def P2289787848158687540.Spec : Prop :=
  ∀ n, P2289787848158687540.a n = (A290070 n : ℝ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2289787848158687540.correct : P2289787848158687540.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290070] [A290070.P2289787848158687540.a, A290070.P6745444455141305829.a] [A000034, A000034.P10773112074177680709.a, A290111, A290111.P6308211452929282687.a]

end A290070

/-! ## A290070.P2498258661845813739

`A290111(n)-Δ[A004526(n)]`
-/

namespace A290070.P2498258661845813739
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290111 n - (f1 (n + 1) - f1 n)

end

end A290070.P2498258661845813739

namespace A290070

/-- `A290111(n)-Δ[A004526(n)]` -/
def P2498258661845813739.Spec : Prop :=
  ∀ n, P2498258661845813739.a n = A290070 n

end A290070

/-! ## A290070.P10309028957190969378

`A290111(n)-char[A005408(n)]`
-/

namespace A290070.P10309028957190969378
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290111 n - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A290070.P10309028957190969378

namespace A290070

/-- `A290111(n)-char[A005408(n)]` -/
def P10309028957190969378.Spec : Prop :=
  ∀ n, P10309028957190969378.a n = A290070 n

end A290070

/-! ## A290070.P11702719224537374113

`or(1, A290192(n))-A000035(n)`
-/

namespace A290070.P11702719224537374113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A290192 n) - A000035 n

end

end A290070.P11702719224537374113

namespace A290070

/-- `or(1, A290192(n))-A000035(n)` -/
def P11702719224537374113.Spec : Prop :=
  ∀ n, P11702719224537374113.a n = A290070 n

end A290070

/-! ## A290070.P8941944623101270355

`xor(A000035(A007918(n)), A290192(n))`
-/

namespace A290070.P8941944623101270355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A000035 (A007918 n).toNat) (A290192 n)

end

end A290070.P8941944623101270355

namespace A290070

/-- `xor(A000035(A007918(n)), A290192(n))` -/
def P8941944623101270355.Spec : Prop :=
  ∀ n, P8941944623101270355.a n = A290070 n

end A290070

/-!
# A290071: a(n) = (1/48)*n*(n+5)^2*(1*n^3 + 7*n^2 + 16*n + 28).

The programs for A290071, the canonical program `A290071.P7738402322194378689` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290071 has offset 0).

The definition of A290071 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A290071.anchor (n : ℕ) : (A290071 n : ℚ) = (1 : ℚ) / 48 * (n : ℚ) * ((n + 5) ^ 2 : ℚ) * (1 * n ^ 3 + 7 * n ^ 2 + 16 * n + 28 : ℚ)` in `Proof.A290.A290071`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A290071.P1055678961948346704

`ogf((39x-77x^2+111x^3-88x^4+36x^5-6x^6)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`
-/

namespace A290071.P1055678961948346704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 39, -77, 111, -88, 36, -6] [1, -7, 21, -35, 35, -21, 7, -1] n

end

end A290071.P1055678961948346704

namespace A290071

/-- `ogf((39x-77x^2+111x^3-88x^4+36x^5-6x^6)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P1055678961948346704.Spec : Prop :=
  ∀ n, P1055678961948346704.a n = A290071 n

end A290071

/-! ## A290071.P14606039825561648646

`n*(n+5)²*(n^3+7*n²+16*n+28)/48`
-/

namespace A290071.P14606039825561648646
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n * (n + 5) ^ 2 * (n ^ 3 + 7 * n ^ 2 + 16 * n + 28) : ℚ) / 48

end

end A290071.P14606039825561648646

namespace A290071

/-- `n*(n+5)²*(n^3+7*n²+16*n+28)/48` -/
def P14606039825561648646.Spec : Prop :=
  ∀ n, P14606039825561648646.a n = (A290071 n : ℚ)

end A290071

/-! ## A290071.P7738402322194378689

`1/48*n*(n+5)²*(1*n^3+7*n²+16*n+28)`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A290071

/-- `1/48*n*(n+5)²*(1*n^3+7*n²+16*n+28)` -/
def P7738402322194378689.Spec : Prop :=
  ∀ n, P7738402322194378689.a n = (A290071 n : ℚ)

end A290071

/-! ## A290071.P13081979031525663084

`A001303(n+1)-(A241765(n)+6)`
-/

namespace A290071.P13081979031525663084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001303 (n + 1) - (A241765 n + 6)

end

end A290071.P13081979031525663084

namespace A290071

/-- `A001303(n+1)-(A241765(n)+6)` -/
def P13081979031525663084.Spec : Prop :=
  ∀ n, P13081979031525663084.a n = A290071 n

end A290071

/-!
# A290072: Binary representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 641", based on the 5-celled von Neumann neighborhood.

The programs for A290072, the canonical program `A290072.P12916737471976448683` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290072 has offset 0).

The definition of A290072 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 100 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A290072.P6126939271569272907

`ogf((1-90x^3+100x^4)/(1-x-100x^2+100x^3))`
-/

namespace A290072.P6126939271569272907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 0, -90, 100] [1, -1, -100, 100] n

end

end A290072.P6126939271569272907

namespace A290072

/-- `ogf((1-90x^3+100x^4)/(1-x-100x^2+100x^3))` -/
def P6126939271569272907.Spec : Prop :=
  ∀ n, P6126939271569272907.a n = A290072 n

end A290072

/-! ## A290072.P12916737471976448683

`or(1, A283505(n))`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A290072

/-- `or(1, A283505(n))` -/
def P12916737471976448683.Spec : Prop :=
  ∀ n, P12916737471976448683.a n = A290072 n

theorem P12916737471976448683.correct : P12916737471976448683.Spec := by
  intro n
  simp only [A290072]

end A290072

/-! ## A290072.P9049263199456847708

`A283505(n-char[1])`
-/

namespace A290072.P9049263199456847708
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283505 (n - (if ∃ j, f1 j = n then 1 else 0))

end

end A290072.P9049263199456847708

namespace A290072

/-- `A283505(n-char[1])` -/
def P9049263199456847708.Spec : Prop :=
  ∀ n, P9049263199456847708.a n = A290072 n

end A290072

/-! ## A290072.P16685820528326631216

`A283505(n)+A063524(n)`
-/

namespace A290072.P16685820528326631216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283505 n + A063524 n

end

end A290072.P16685820528326631216

namespace A290072

/-- `A283505(n)+A063524(n)` -/
def P16685820528326631216.Spec : Prop :=
  ∀ n, P16685820528326631216.a n = A290072 n

end A290072

/-! ## A290072.P2821947457325858066

`A283505(n)-A159075(n)`
-/

namespace A290072.P2821947457325858066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283505 n - A159075 n

end

end A290072.P2821947457325858066

namespace A290072

/-- `A283505(n)-A159075(n)` -/
def P2821947457325858066.Spec : Prop :=
  ∀ n, P2821947457325858066.a n = A290072 n

end A290072

/-! ## A290072.P4188158068584950672

`A283505(n)+char[A283499(n)]`
-/

namespace A290072.P4188158068584950672
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283499 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283505 n + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A290072.P4188158068584950672

namespace A290072

/-- `A283505(n)+char[A283499(n)]` -/
def P4188158068584950672.Spec : Prop :=
  ∀ n, P4188158068584950672.a n = A290072 n

end A290072

/-! ## A290072.P2225286239395094155

`A283505(n)+char[A283510(n)]`
-/

namespace A290072.P2225286239395094155
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283510 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283505 n + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A290072.P2225286239395094155

namespace A290072

/-- `A283505(n)+char[A283510(n)]` -/
def P2225286239395094155.Spec : Prop :=
  ∀ n, P2225286239395094155.a n = A290072 n

end A290072

/-! ## A290072.P5138524365437114406

`A283505(n)+char[A283534(n)]`
-/

namespace A290072.P5138524365437114406
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283534 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283505 n + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A290072.P5138524365437114406

namespace A290072

/-- `A283505(n)+char[A283534(n)]` -/
def P5138524365437114406.Spec : Prop :=
  ∀ n, P5138524365437114406.a n = A290072 n

end A290072

/-! ## A290072.P1195931728936989526

`A283505(n)+char[A283536(n)]`
-/

namespace A290072.P1195931728936989526
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283536 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283505 n + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A290072.P1195931728936989526

namespace A290072

/-- `A283505(n)+char[A283536(n)]` -/
def P1195931728936989526.Spec : Prop :=
  ∀ n, P1195931728936989526.a n = A290072 n

end A290072

/-! ## A290072.P13264352278167754407

`A283505(n)+A000007((1-n)²)`
-/

namespace A290072.P13264352278167754407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283505 n + A000007 ((1 - (n : ℤ)) ^ 2).toNat

end

end A290072.P13264352278167754407

namespace A290072

/-- `A283505(n)+A000007((1-n)²)` -/
def P13264352278167754407.Spec : Prop :=
  ∀ n, P13264352278167754407.a n = A290072 n

end A290072

/-! ## A290072.P14219614864760462678

`A283505(n)+char[A283535(n+1)]`
-/

namespace A290072.P14219614864760462678
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283535 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283505 n + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A290072.P14219614864760462678

namespace A290072

/-- `A283505(n)+char[A283535(n+1)]` -/
def P14219614864760462678.Spec : Prop :=
  ∀ n, P14219614864760462678.a n = A290072 n

end A290072

/-! ## A290072.P10899616196987312700

`A283505(n)+A290074(n)-A283507(n)`
-/

namespace A290072.P10899616196987312700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283505 n + (A290074 n - A283507 n)

end

end A290072.P10899616196987312700

namespace A290072

/-- `A283505(n)+A290074(n)-A283507(n)` -/
def P10899616196987312700.Spec : Prop :=
  ∀ n, P10899616196987312700.a n = A290072 n

end A290072

/-! ## A290072.P11167327176407161644

`A283505(n)+A283505(A283507(n)/A290074(n))`
-/

namespace A290072.P11167327176407161644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283505 n + A283505 (SequenceMachineLib.roundAway ((A283507 n : ℚ) / (A290074 n : ℚ))).toNat

end

end A290072.P11167327176407161644

namespace A290072

/-- `A283505(n)+A283505(A283507(n)/A290074(n))` -/
def P11167327176407161644.Spec : Prop :=
  ∀ n, P11167327176407161644.a n = A290072 n

end A290072

/-!
# A290073: Decimal representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 641", based on the 5-celled von Neumann neighborhood.

The programs for A290073, the canonical program `A290073.P2813329921165927220` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290073 has offset 0).

The definition of A290073 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 332 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A290073.P2813329921165927220

`ogf((1+2x^3+4x^4)/(1-2x-x^2+2x^3))`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A290073

/-- `ogf((1+2x^3+4x^4)/(1-2x-x^2+2x^3))` -/
def P2813329921165927220.Spec : Prop :=
  ∀ n, P2813329921165927220.a n = A290073 n

theorem P2813329921165927220.correct : P2813329921165927220.Spec := by
  intro n
  simp only [A290073]

end A290073

/-! ## A290073.P5646453648965262103

`2*a(n-1)+a(n-2)-2*a(n-3)` with `a(0)=1, a(1)=2, a(2)=5, a(3)=12, a(4)=29`
-/

namespace A290073.P5646453648965262103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 5, 12, 29] fun n a =>
  2 * a (n - 1) + a (n - 2) - 2 * a (n - 3)

end

end A290073.P5646453648965262103

namespace A290073

/-- `2*a(n-1)+a(n-2)-2*a(n-3)` -/
def P5646453648965262103.Spec : Prop :=
  ∀ n, P5646453648965262103.a n = A290073 n

/-- Found by the tactic `generating_function`. -/
theorem P5646453648965262103.correct : P5646453648965262103.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A290073, Nat.add_sub_cancel, A290073.P5646453648965262103.a, A290073.P2813329921165927220.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A290073

/-! ## A290073.P17655404409959189503

`xor(∑[2^(n-char[2])], and(1, n))`
-/

namespace A290073.P17655404409959189503
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

open Classical in
def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (SequenceMachineLib.roundAway (∑ j ∈ Finset.range (n + 1), f1 j)) (Nat.land 1 n : ℤ)

end

end A290073.P17655404409959189503

namespace A290073

/-- `xor(∑[2^(n-char[2])], and(1, n))` -/
def P17655404409959189503.Spec : Prop :=
  ∀ n, P17655404409959189503.a n = A290073 n

end A290073

/-! ## A290073.P8679390576610347585

`∑[2^n-1]+abs(or(1, 1-n))`
-/

namespace A290073.P8679390576610347585
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + |Int.lor 1 (1 - (n : ℤ))|

end

end A290073.P8679390576610347585

namespace A290073

/-- `∑[2^n-1]+abs(or(1, 1-n))` -/
def P8679390576610347585.Spec : Prop :=
  ∀ n, P8679390576610347585.a n = A290073 n

end A290073

/-! ## A290073.P5210372718731355892

`A290113(n)-n%2`
-/

namespace A290073.P5210372718731355892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290113 n - ((n % 2 : ℕ) : ℤ)

end

end A290073.P5210372718731355892

namespace A290073

/-- `A290113(n)-n%2` -/
def P5210372718731355892.Spec : Prop :=
  ∀ n, P5210372718731355892.a n = A290073 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5210372718731355892.correct : P5210372718731355892.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290073] [A290073.P5210372718731355892.a, A290073.P2813329921165927220.a] [A290113, A290113.P12940986176026262881.a]

end A290073

/-! ## A290073.P13679434308046602374

`∑[2^n]-A158478(n)`
-/

namespace A290073.P13679434308046602374
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A158478 n

end

end A290073.P13679434308046602374

namespace A290073

/-- `∑[2^n]-A158478(n)` -/
def P13679434308046602374.Spec : Prop :=
  ∀ n, P13679434308046602374.a n = A290073 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13679434308046602374.correct : P13679434308046602374.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290073] [A290073.P13679434308046602374.f1, A290073.P13679434308046602374.a, A290073.P2813329921165927220.a] [A158478, A158478.P14224120277923389740.a]

end A290073

/-! ## A290073.P12559303783352848997

`A014551(n)+a(n-1)` with `a(0)=1, a(1)=2, a(2)=5`
-/

namespace A290073.P12559303783352848997
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 5] fun n a =>
  A014551 n + a (n - 1)

end

end A290073.P12559303783352848997

namespace A290073

/-- `A014551(n)+a(n-1)` -/
def P12559303783352848997.Spec : Prop :=
  ∀ n, P12559303783352848997.a n = A290073 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12559303783352848997.correct : P12559303783352848997.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290073] [A290073.P12559303783352848997.a, A290073.P2813329921165927220.a] [A014551, A014551.P15201545406723710920.a]

end A290073

/-! ## A290073.P7490167305532190875

`2^(n+1)-A158515(n+1)`
-/

namespace A290073.P7490167305532190875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ (n + 1) : ℤ) - A158515 (n + 1)

end

end A290073.P7490167305532190875

namespace A290073

/-- `2^(n+1)-A158515(n+1)` -/
def P7490167305532190875.Spec : Prop :=
  ∀ n, P7490167305532190875.a n = A290073 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7490167305532190875.correct : P7490167305532190875.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A290073, Nat.add_sub_cancel, A290073.P7490167305532190875.a, A290073.P2813329921165927220.a, A158515, A158515.P14726528997804140092.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 0, 0, 2, 4] [1, -2, -1, 2] [1] [1, -2, -1, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [0, 1, 2, 2, 2] [1, 0, -1] [1, -2] [1, -2, -1, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A290073

/-! ## A290073.P6481756358741537470

`A290113(n)-A000035(n)`
-/

namespace A290073.P6481756358741537470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290113 n - A000035 n

end

end A290073.P6481756358741537470

namespace A290073

/-- `A290113(n)-A000035(n)` -/
def P6481756358741537470.Spec : Prop :=
  ∀ n, P6481756358741537470.a n = A290073 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6481756358741537470.correct : P6481756358741537470.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290073] [A290073.P6481756358741537470.a, A290073.P2813329921165927220.a] [A000035, A000035.P2023072528413494694.a, A290113, A290113.P12940986176026262881.a]

end A290073

/-! ## A290073.P3884098237728842623

`A083706(n)-A267460(n)`
-/

namespace A290073.P3884098237728842623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083706 n - A267460 n

end

end A290073.P3884098237728842623

namespace A290073

/-- `A083706(n)-A267460(n)` -/
def P3884098237728842623.Spec : Prop :=
  ∀ n, P3884098237728842623.a n = A290073 n

end A290073

/-! ## A290073.P1019550639645115199

`gcd(A130706(n), A283506(n))`
-/

namespace A290073.P1019550639645115199
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A130706 n) (A283506 n)

end

end A290073.P1019550639645115199

namespace A290073

/-- `gcd(A130706(n), A283506(n))` -/
def P1019550639645115199.Spec : Prop :=
  ∀ n, (P1019550639645115199.a n : ℤ) = A290073 n

end A290073

/-! ## A290073.P14198225101591599700

`and(A289098(n), A290113(n))`
-/

namespace A290073.P14198225101591599700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A289098 n) (A290113 n)

end

end A290073.P14198225101591599700

namespace A290073

/-- `and(A289098(n), A290113(n))` -/
def P14198225101591599700.Spec : Prop :=
  ∀ n, P14198225101591599700.a n = A290073 n

end A290073

/-! ## A290073.P14708219808646724891

`or(A000079(n), A283506(n))`
-/

namespace A290073.P14708219808646724891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000079 n) (A283506 n)

end

end A290073.P14708219808646724891

namespace A290073

/-- `or(A000079(n), A283506(n))` -/
def P14708219808646724891.Spec : Prop :=
  ∀ n, P14708219808646724891.a n = A290073 n

end A290073

/-! ## A290073.P89105128456106188

`xor(A126646(n), A158478(n))`
-/

namespace A290073.P89105128456106188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A126646 n) (A158478 n)

end

end A290073.P89105128456106188

namespace A290073

/-- `xor(A126646(n), A158478(n))` -/
def P89105128456106188.Spec : Prop :=
  ∀ n, P89105128456106188.a n = A290073 n

end A290073

/-! ## A290073.P6899716886521162789

`xor(A091270(n), A266070(n))`
-/

namespace A290073.P6899716886521162789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A091270 n) (A266070 n)

end

end A290073.P6899716886521162789

namespace A290073

/-- `xor(A091270(n), A266070(n))` -/
def P6899716886521162789.Spec : Prop :=
  ∀ n, P6899716886521162789.a n = A290073 n

end A290073

/-! ## A290073.P14788416215908250481

`xor(∑[A000079(n)], A158478(n))`
-/

namespace A290073.P14788416215908250481
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (∑ j ∈ Finset.range (n + 1), f1 j) (A158478 n)

end

end A290073.P14788416215908250481

namespace A290073

/-- `xor(∑[A000079(n)], A158478(n))` -/
def P14788416215908250481.Spec : Prop :=
  ∀ n, P14788416215908250481.a n = A290073 n

end A290073

/-! ## A290073.P3630587441140246029

`A283506(n)+and(2, A287197(n))`
-/

namespace A290073.P3630587441140246029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283506 n + Int.land 2 (A287197 n)

end

end A290073.P3630587441140246029

namespace A290073

/-- `A283506(n)+and(2, A287197(n))` -/
def P3630587441140246029.Spec : Prop :=
  ∀ n, P3630587441140246029.a n = A290073 n

end A290073

/-! ## A290073.P14361321907582410621

`or(1, A290194(n))-A000035(n)`
-/

namespace A290073.P14361321907582410621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A290194 n) - A000035 n

end

end A290073.P14361321907582410621

namespace A290073

/-- `or(1, A290194(n))-A000035(n)` -/
def P14361321907582410621.Spec : Prop :=
  ∀ n, P14361321907582410621.a n = A290073 n

end A290073

/-! ## A290073.P8047313186877766616

`∑[2^n]-A266664(A266664(n))`
-/

namespace A290073.P8047313186877766616
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A266664 (A266664 n).toNat

end

end A290073.P8047313186877766616

namespace A290073

/-- `∑[2^n]-A266664(A266664(n))` -/
def P8047313186877766616.Spec : Prop :=
  ∀ n, P8047313186877766616.a n = A290073 n

end A290073

/-! ## A290073.P12987168285984379659

`abs(A176895(2*n)-∑[A000225(n)])+n`
-/

namespace A290073.P12987168285984379659
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A176895 (2 * n) - ∑ j ∈ Finset.range (n + 1), f1 j| + (n : ℤ)

end

end A290073.P12987168285984379659

namespace A290073

/-- `abs(A176895(2*n)-∑[A000225(n)])+n` -/
def P12987168285984379659.Spec : Prop :=
  ∀ n, P12987168285984379659.a n = A290073 n

end A290073

/-!
# A290074: Decimal representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 641", based on the 5-celled von Neumann neighborhood.

The programs for A290074, the canonical program `A290074.P13651105132228346623` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290074 has offset 0).

The definition of A290074 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 332 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A290074.P13651105132228346623

`ogf((1-2x^3+4x^4)/(1-x-4x^2+4x^3))`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A290074

/-- `ogf((1-2x^3+4x^4)/(1-x-4x^2+4x^3))` -/
def P13651105132228346623.Spec : Prop :=
  ∀ n, P13651105132228346623.a n = A290074 n

theorem P13651105132228346623.correct : P13651105132228346623.Spec := by
  intro n
  simp only [A290074]

end A290074

/-! ## A290074.P7702457920903127356

`a(n-1)+4*a(n-2)-4*a(n-3)` with `a(0)=1, a(1)=1, a(2)=5, a(3)=3, a(4)=23`
-/

namespace A290074.P7702457920903127356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 5, 3, 23] fun n a =>
  a (n - 1) + 4 * a (n - 2) - 4 * a (n - 3)

end

end A290074.P7702457920903127356

namespace A290074

/-- `a(n-1)+4*a(n-2)-4*a(n-3)` -/
def P7702457920903127356.Spec : Prop :=
  ∀ n, P7702457920903127356.a n = A290074 n

/-- Found by the tactic `generating_function`. -/
theorem P7702457920903127356.correct : P7702457920903127356.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A290074, Nat.add_sub_cancel, A290074.P7702457920903127356.a, A290074.P13651105132228346623.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A290074

/-! ## A290074.P7711781495628453683

`3+4*a(n-2)` with `a(0)=1, a(1)=1, a(2)=5, a(3)=3`
-/

namespace A290074.P7711781495628453683
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 5, 3] fun n a =>
  3 + 4 * a (n - 2)

end

end A290074.P7711781495628453683

namespace A290074

/-- `3+4*a(n-2)` -/
def P7711781495628453683.Spec : Prop :=
  ∀ n, (P7711781495628453683.a n : ℤ) = A290074 n

/-- Found by the tactic `generating_function`. -/
theorem P7711781495628453683.correct : P7711781495628453683.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A290074, Nat.add_sub_cancel, A290074.P7711781495628453683.a, A290074.P13651105132228346623.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A290074

/-! ## A290074.P16111365453279804690

`or(1, A283507(n))`
-/

namespace A290074.P16111365453279804690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A283507 n)

end

end A290074.P16111365453279804690

namespace A290074

/-- `or(1, A283507(n))` -/
def P16111365453279804690.Spec : Prop :=
  ∀ n, P16111365453279804690.a n = A290074 n

end A290074

/-! ## A290074.P9583962204683200964

`A283507(n-char[1])`
-/

namespace A290074.P9583962204683200964
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283507 (n - (if ∃ j, f1 j = n then 1 else 0))

end

end A290074.P9583962204683200964

namespace A290074

/-- `A283507(n-char[1])` -/
def P9583962204683200964.Spec : Prop :=
  ∀ n, P9583962204683200964.a n = A290074 n

end A290074

/-! ## A290074.P4796959326013812554

`A084633(n)+∑[and(-n, 2^abs(1-n))]`
-/

namespace A290074.P4796959326013812554
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-(n : ℤ)) (SequenceMachineLib.roundAway ((2 : ℚ) ^ (|1 - (n : ℤ)| : ℤ)))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084633 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A290074.P4796959326013812554

namespace A290074

/-- `A084633(n)+∑[and(-n, 2^abs(1-n))]` -/
def P4796959326013812554.Spec : Prop :=
  ∀ n, P4796959326013812554.a n = A290074 n

end A290074

/-! ## A290074.P11004655678104166219

`A084633(n)+A000225(n)`
-/

namespace A290074.P11004655678104166219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084633 n + A000225 n

end

end A290074.P11004655678104166219

namespace A290074

/-- `A084633(n)+A000225(n)` -/
def P11004655678104166219.Spec : Prop :=
  ∀ n, P11004655678104166219.a n = A290074 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11004655678104166219.correct : P11004655678104166219.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A290074, Nat.add_sub_cancel, A290074.P11004655678104166219.a, A290074.P13651105132228346623.a, A000225, A000225.P6535533121115206393.a, A084633, A084633.P3917237112478776836.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 0, 0, -2, 4] [1, -1, -4, 4] [1] [1, -1, -4, 4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 2, 2] [1, 2] [1, -3, 2] [1, -1, -4, 4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A290074

/-! ## A290074.P16007017704956472400

`A283507(n)+A063524(n)`
-/

namespace A290074.P16007017704956472400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283507 n + A063524 n

end

end A290074.P16007017704956472400

namespace A290074

/-- `A283507(n)+A063524(n)` -/
def P16007017704956472400.Spec : Prop :=
  ∀ n, P16007017704956472400.a n = A290074 n

end A290074

/-! ## A290074.P11664298818883604319

`A283507(n)-A159075(n)`
-/

namespace A290074.P11664298818883604319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283507 n - A159075 n

end

end A290074.P11664298818883604319

namespace A290074

/-- `A283507(n)-A159075(n)` -/
def P11664298818883604319.Spec : Prop :=
  ∀ n, P11664298818883604319.a n = A290074 n

end A290074

/-! ## A290074.P13255819166689952563

`A290114(n)%A098646(n)`
-/

namespace A290074.P13255819166689952563
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A290114 n) (A098646 n)

end

end A290074.P13255819166689952563

namespace A290074

/-- `A290114(n)%A098646(n)` -/
def P13255819166689952563.Spec : Prop :=
  ∀ n, P13255819166689952563.a n = A290074 n

end A290074

/-! ## A290074.P17427368220981324255

`and(A289099(n), A290114(n))`
-/

namespace A290074.P17427368220981324255
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A289099 n) (A290114 n)

end

end A290074.P17427368220981324255

namespace A290074

/-- `and(A289099(n), A290114(n))` -/
def P17427368220981324255.Spec : Prop :=
  ∀ n, P17427368220981324255.a n = A290074 n

end A290074

/-! ## A290074.P13589741625087532265

`A283507(n)+char[A283499(n)]`
-/

namespace A290074.P13589741625087532265
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283499 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283507 n + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A290074.P13589741625087532265

namespace A290074

/-- `A283507(n)+char[A283499(n)]` -/
def P13589741625087532265.Spec : Prop :=
  ∀ n, P13589741625087532265.a n = A290074 n

end A290074

/-! ## A290074.P15806339624774608960

`A283507(n)+char[A283534(n)]`
-/

namespace A290074.P15806339624774608960
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283534 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283507 n + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A290074.P15806339624774608960

namespace A290074

/-- `A283507(n)+char[A283534(n)]` -/
def P15806339624774608960.Spec : Prop :=
  ∀ n, P15806339624774608960.a n = A290074 n

end A290074

/-! ## A290074.P16833140863830137509

`A283507(n)+char[A283536(n)]`
-/

namespace A290074.P16833140863830137509
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283536 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283507 n + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A290074.P16833140863830137509

namespace A290074

/-- `A283507(n)+char[A283536(n)]` -/
def P16833140863830137509.Spec : Prop :=
  ∀ n, P16833140863830137509.a n = A290074 n

end A290074

/-! ## A290074.P17253351683081723443

`gcd(A033322(n+1), A283507(n))`
-/

namespace A290074.P17253351683081723443
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A033322 (n + 1)) (A283507 n)

end

end A290074.P17253351683081723443

namespace A290074

/-- `gcd(A033322(n+1), A283507(n))` -/
def P17253351683081723443.Spec : Prop :=
  ∀ n, (P17253351683081723443.a n : ℤ) = A290074 n

end A290074

/-! ## A290074.P2869409445759115836

`and(A290114(n), A290829(n+1))`
-/

namespace A290074.P2869409445759115836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A290114 n) (A290829 (n + 1))

end

end A290074.P2869409445759115836

namespace A290074

/-- `and(A290114(n), A290829(n+1))` -/
def P2869409445759115836.Spec : Prop :=
  ∀ n, P2869409445759115836.a n = A290074 n

end A290074

/-! ## A290074.P4283258329200689744

`or(1, xor(A055010(n), A103424(n)))`
-/

namespace A290074.P4283258329200689744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (Int.xor (A055010 n) (A103424 n))

end

end A290074.P4283258329200689744

namespace A290074

/-- `or(1, xor(A055010(n), A103424(n)))` -/
def P4283258329200689744.Spec : Prop :=
  ∀ n, P4283258329200689744.a n = A290074 n

end A290074

/-! ## A290074.P14396597588885922746

`A283507(n)-A199969(n+1)+n`
-/

namespace A290074.P14396597588885922746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283507 n - A199969 (n + 1) + (n : ℤ)

end

end A290074.P14396597588885922746

namespace A290074

/-- `A283507(n)-A199969(n+1)+n` -/
def P14396597588885922746.Spec : Prop :=
  ∀ n, P14396597588885922746.a n = A290074 n

end A290074

/-! ## A290074.P2275421977853700317

`A090129(n+1)+A077957(n)²-1`
-/

namespace A290074.P2275421977853700317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090129 (n + 1) + (A077957 n ^ 2 - 1)

end

end A290074.P2275421977853700317

namespace A290074

/-- `A090129(n+1)+A077957(n)²-1` -/
def P2275421977853700317.Spec : Prop :=
  ∀ n, P2275421977853700317.a n = A290074 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2275421977853700317.correct : P2275421977853700317.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290074] [A290074.P2275421977853700317.a, A290074.P13651105132228346623.a] [A077957, A077957.P5207507075211113912.a, A090129, A090129.P2495849977123060500.a]

end A290074

/-! ## A290074.P2306621477571967719

`or(A011782(n)-1, A011782(A004442(n)))`
-/

namespace A290074.P2306621477571967719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A011782 n - 1) (A011782 (A004442 n).toNat)

end

end A290074.P2306621477571967719

namespace A290074

/-- `or(A011782(n)-1, A011782(A004442(n)))` -/
def P2306621477571967719.Spec : Prop :=
  ∀ n, P2306621477571967719.a n = A290074 n

end A290074

/-!
# A290075: Number of monomials in c(n) where c(1) = x, c(2) = y, c(n+2) = c(n+1) + c(n)^2.

The programs for A290075, the canonical program `A290075.P3657318124371409779` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290075 has offset 1).

The definition of A290075 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A290075.P3657318124371409779

`ogf((1-x-2x^2+x^3-x^4)/(1-2x-2x^2+4x^3))`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A290075

/-- `ogf((1-x-2x^2+x^3-x^4)/(1-2x-2x^2+4x^3))` -/
def P3657318124371409779.Spec : Prop :=
  ∀ n, P3657318124371409779.a n = A290075 (n + 1)

theorem P3657318124371409779.correct : P3657318124371409779.Spec := by
  intro n
  simp only [A290075, Nat.add_sub_cancel]

end A290075

/-! ## A290075.P4019777472719683760

`A007179(floor(n-atan(n)))+2^floor(n/2)`
-/

namespace A290075.P4019777472719683760
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007179 ⌊(n : ℝ) - Real.arctan (n : ℝ)⌋.toNat : ℚ) + (2 : ℚ) ^ (⌊(n : ℚ) / 2⌋ : ℤ)

end

end A290075.P4019777472719683760

namespace A290075

/-- `A007179(floor(n-atan(n)))+2^floor(n/2)` -/
def P4019777472719683760.Spec : Prop :=
  ∀ n, P4019777472719683760.a n = (A290075 (n + 1) : ℚ)

end A290075

/-! ## A290075.P15877821345693824039

`A016116(n)+A007179(floor(n-atan(n)))`
-/

namespace A290075.P15877821345693824039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016116 n + A007179 ⌊(n : ℝ) - Real.arctan (n : ℝ)⌋.toNat

end

end A290075.P15877821345693824039

namespace A290075

/-- `A016116(n)+A007179(floor(n-atan(n)))` -/
def P15877821345693824039.Spec : Prop :=
  ∀ n, P15877821345693824039.a n = A290075 (n + 1)

end A290075

/-! ## A290075.P15704188963845953926

`A016116(n)+A007179(A289207(n))`
-/

namespace A290075.P15704188963845953926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016116 n + A007179 (A289207 n).toNat

end

end A290075.P15704188963845953926

namespace A290075

/-- `A016116(n)+A007179(A289207(n))` -/
def P15704188963845953926.Spec : Prop :=
  ∀ n, P15704188963845953926.a n = A290075 (n + 1)

end A290075

/-! ## A290075.P14450208216357211112

`(A034008(n)+A029744(n+1))/2`
-/

namespace A290075.P14450208216357211112
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A034008 n + A029744 (n + 1) : ℚ) / 2

end

end A290075.P14450208216357211112

namespace A290075

/-- `(A034008(n)+A029744(n+1))/2` -/
def P14450208216357211112.Spec : Prop :=
  ∀ n, P14450208216357211112.a n = (A290075 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14450208216357211112.correct : P14450208216357211112.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290075] [A290075.P14450208216357211112.a, A290075.P3657318124371409779.a] [A029744, A029744.P1115822501332250061.a, A034008, A034008.P3865077651518371232.a]

end A290075

/-! ## A290075.P13917989210012647964

`ceil(2^(n-1))-A135094(floor(n-atan(n)))`
-/

namespace A290075.P13917989210012647964
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉ - A135094 ⌊(n : ℝ) - Real.arctan (n : ℝ)⌋.toNat

end

end A290075.P13917989210012647964

namespace A290075

/-- `ceil(2^(n-1))-A135094(floor(n-atan(n)))` -/
def P13917989210012647964.Spec : Prop :=
  ∀ n, P13917989210012647964.a n = A290075 (n + 1)

end A290075

/-!
# A290076: Restricted growth sequence transform of A289625(A005940(1+n)).

The programs for A290076, there is no canonical definition to state claims against.
-/

/-! ## A290076.P10499872389988785442

`A289626(n+1)-A243055(A110880(n))`
-/

namespace A290076.P10499872389988785442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289626 (n + 1) - A243055 (A110880 n).toNat

end

end A290076.P10499872389988785442

/-! ## A290076.P11759517592045772972

`A290085(3*A289625(n+1))-A070824(A109606(3*(n+1)))`
-/

namespace A290076.P11759517592045772972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290085 (3 * A289625 (n + 1)).toNat - A070824 (A109606 (3 * (n + 1))).toNat

end

end A290076.P11759517592045772972

/-!
# A290077: a(n) = A000010(A005940(1+n)).

The programs for A290077, the canonical program `A290077.P1811018423005109397` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290077 has offset 0).

The definition of A290077 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A290077.P1811018423005109397

`A000010(A005940(1+n))`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A290077

/-- `A000010(A005940(1+n))` -/
def P1811018423005109397.Spec : Prop :=
  ∀ n, P1811018423005109397.a n = A290077 n

theorem P1811018423005109397.correct : P1811018423005109397.Spec := by
  intro n
  simp only [A290077]

end A290077

/-! ## A290077.P12342078569978592287

`A364568(n)+A364567(n)`
-/

namespace A290077.P12342078569978592287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364568 n + A364567 n

end

end A290077.P12342078569978592287

namespace A290077

/-- `A364568(n)+A364567(n)` -/
def P12342078569978592287.Spec : Prop :=
  ∀ n, P12342078569978592287.a n = A290077 n

/-- Found by the tactic `unfold_references`. -/
theorem P12342078569978592287.correct : P12342078569978592287.Spec := by
  intro n
  simp only [A290077, Nat.add_sub_cancel, A290077.P12342078569978592287.a, A290077.P1811018423005109397.a, A000010, A000010.P4673923239450215316.a, A005940, A005940.P5942875842694471387.a, A364567, A364567.P9242672006614262804.a, A364568, A364568.P5776167922759784493.a, A003557, A003557.P6364735403900941810.a, A122111, A122111.P18124015185857335041.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A253563, A253563.P8520361847049590329.a, A297112, A297112.P11559940049491738029.f1, A297112.P11559940049491738029.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A057335, A057335.P1378643245781663048.a, A064989, A064989.P2068368621474667966.f1, A064989.P2068368621474667966.a, A105560, A105560.P10934841406439867276.a, A156552, A156552.P8999755264744801691.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000079, A000079.P10855139691139572931.a, A000120, A000120.P2816527436160941581.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A008578, A008578.P3639467937083264764.a, A052126, A052126.P1944428405920482243.a, A061395, A061395.P8431317036300486107.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A290077

/-! ## A290077.P16422809132600986007

`∑{d}[A005940(1+n), A007431(#)]`
-/

namespace A290077.P16422809132600986007
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005940 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A007431 d

end

end A290077.P16422809132600986007

namespace A290077

/-- `∑{d}[A005940(1+n), A007431(#)]` -/
def P16422809132600986007.Spec : Prop :=
  ∀ n, P16422809132600986007.a n = A290077 n

end A290077

/-! ## A290077.P6788972576643666927

`A109606(A005940(n+1))+1`
-/

namespace A290077.P6788972576643666927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109606 (A005940 (n + 1)).toNat + 1

end

end A290077.P6788972576643666927

namespace A290077

/-- `A109606(A005940(n+1))+1` -/
def P6788972576643666927.Spec : Prop :=
  ∀ n, P6788972576643666927.a n = A290077 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6788972576643666927.correct : P6788972576643666927.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290077] [A290077.P6788972576643666927.a, A290077.P1811018423005109397.a] [A000010, A000010.P4673923239450215316.a, A005940, A005940.P5942875842694471387.a, A109606, A109606.P2415810041766612210.a, A003557, A003557.P6364735403900941810.a, A122111, A122111.P18124015185857335041.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A253563, A253563.P8520361847049590329.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A057335, A057335.P1378643245781663048.a, A064989, A064989.P2068368621474667966.f1, A064989.P2068368621474667966.a, A105560, A105560.P10934841406439867276.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000120, A000120.P2816527436160941581.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A008578, A008578.P3639467937083264764.a]

end A290077

/-! ## A290077.P223105342370718017

`A039649(A005940(char[2]+1+n))-1`
-/

namespace A290077.P223105342370718017
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039649 (A005940 ((if ∃ j, f1 j = n then 1 else 0) + 1 + n)).toNat - 1

end

end A290077.P223105342370718017

namespace A290077

/-- `A039649(A005940(char[2]+1+n))-1` -/
def P223105342370718017.Spec : Prop :=
  ∀ n, P223105342370718017.a n = A290077 n

end A290077

/-! ## A290077.P18382173460802367078

`A039649(abs(1-A005940(n+1))+1)-1`
-/

namespace A290077.P18382173460802367078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039649 (|1 - A005940 (n + 1)| + 1).toNat - 1

end

end A290077.P18382173460802367078

namespace A290077

/-- `A039649(abs(1-A005940(n+1))+1)-1` -/
def P18382173460802367078.Spec : Prop :=
  ∀ n, P18382173460802367078.a n = A290077 n

end A290077

/-! ## A290077.P2113904704250972999

`A285702(A244154(n))`
-/

namespace A290077.P2113904704250972999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285702 (A244154 n).toNat

end

end A290077.P2113904704250972999

namespace A290077

/-- `A285702(A244154(n))` -/
def P2113904704250972999.Spec : Prop :=
  ∀ n, P2113904704250972999.a n = A290077 n

end A290077

/-! ## A290077.P14581488426600183734

`A348045(A005940(2*n+1))`
-/

namespace A290077.P14581488426600183734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348045 (A005940 (2 * n + 1)).toNat

end

end A290077.P14581488426600183734

namespace A290077

/-- `A348045(A005940(2*n+1))` -/
def P14581488426600183734.Spec : Prop :=
  ∀ n, P14581488426600183734.a n = A290077 n

end A290077

/-! ## A290077.P15843686138962765897

`A347115(A005940(2*n+1))`
-/

namespace A290077.P15843686138962765897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347115 (A005940 (2 * n + 1)).toNat

end

end A290077.P15843686138962765897

namespace A290077

/-- `A347115(A005940(2*n+1))` -/
def P15843686138962765897.Spec : Prop :=
  ∀ n, P15843686138962765897.a n = A290077 n

end A290077

/-! ## A290077.P10012547629416964773

`A364568(n)+A297112(A005940(n+1))`
-/

namespace A290077.P10012547629416964773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364568 n + A297112 (A005940 (n + 1)).toNat

end

end A290077.P10012547629416964773

namespace A290077

/-- `A364568(n)+A297112(A005940(n+1))` -/
def P10012547629416964773.Spec : Prop :=
  ∀ n, P10012547629416964773.a n = A290077 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10012547629416964773.correct : P10012547629416964773.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290077] [A290077.P10012547629416964773.a, A290077.P1811018423005109397.a] [A000010, A000010.P4673923239450215316.a, A005940, A005940.P5942875842694471387.a, A297112, A297112.P11559940049491738029.f1, A297112.P11559940049491738029.a, A364568, A364568.P5776167922759784493.a, A003557, A003557.P6364735403900941810.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A122111, A122111.P18124015185857335041.a, A156552, A156552.P8999755264744801691.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A253563, A253563.P8520361847049590329.a, A364567, A364567.P9242672006614262804.a, A000079, A000079.P10855139691139572931.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A052126, A052126.P1944428405920482243.a, A057335, A057335.P1378643245781663048.a, A061395, A061395.P8431317036300486107.a, A064989, A064989.P2068368621474667966.f1, A064989.P2068368621474667966.a, A105560, A105560.P10934841406439867276.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000120, A000120.P2816527436160941581.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A006530, A006530.P7497384957521200611.a, A008578, A008578.P3639467937083264764.a, A029837, A029837.P1050578713049589.a, A087207, A087207.P11502774318173954539.a]

end A290077

/-!
# A290078: Where the ratio A235027(n)/n obtains record values.

The programs for A290078, there is no canonical definition to state claims against.
-/

/-! ## A290078.P10054006405468668181

`A008578(record[A280302(n+5)%(A053012(n+2)+1)])`
-/

namespace A290078.P10054006405468668181
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A280302 (n + 5)) (A053012 (n + 2) + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A290078.P10054006405468668181

/-!
# A290079: Characteristic function for A249721: a(n) = 1 if there are either no 1-digits at all in base-3 representation of n, or if there are exactly two 1's next to each other, a(n) = 0 in any other cases.

The programs for A290079, the canonical program `A290079.P14752260854256598816` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290079 has offset 0).

The definition of A290079 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A290079.P15819658703876186195

`char[A249721(n)]`
-/

namespace A290079.P15819658703876186195
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249721 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A290079.P15819658703876186195

namespace A290079

/-- `char[A249721(n)]` -/
def P15819658703876186195.Spec : Prop :=
  ∀ n, (P15819658703876186195.a n : ℤ) = A290079 n

end A290079

/-! ## A290079.P14079506338308732183

`A386952(n)%2`
-/

namespace A290079.P14079506338308732183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A386952 n) 2

end

end A290079.P14079506338308732183

namespace A290079

/-- `A386952(n)%2` -/
def P14079506338308732183.Spec : Prop :=
  ∀ n, P14079506338308732183.a n = A290079 n

end A290079

/-! ## A290079.P1010448384602870472

`char[2*A051382(1+n)]`
-/

namespace A290079.P1010448384602870472
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A051382 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A290079.P1010448384602870472

namespace A290079

/-- `char[2*A051382(1+n)]` -/
def P1010448384602870472.Spec : Prop :=
  ∀ n, (P1010448384602870472.a n : ℤ) = A290079 n

end A290079

/-! ## A290079.P11152996908780576169

`char[2*lt[A000989(n), 2]]`
-/

namespace A290079.P11152996908780576169
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000989 n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun j => f2 j < (f3 j : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A290079.P11152996908780576169

namespace A290079

/-- `char[2*lt[A000989(n), 2]]` -/
def P11152996908780576169.Spec : Prop :=
  ∀ n, (P11152996908780576169.a n : ℤ) = A290079 n

end A290079

/-! ## A290079.P14752260854256598816

`char[2*eq[0, char[A249719(n+1)]]]`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A290079

/-- `char[2*eq[0, char[A249719(n+1)]]]` -/
def P14752260854256598816.Spec : Prop :=
  ∀ n, (P14752260854256598816.a n : ℤ) = A290079 n

theorem P14752260854256598816.correct : P14752260854256598816.Spec := by
  intro n
  simp only [A290079]

end A290079

/-! ## A290079.P15308396950113060638

`char[2*n]-char[A249720(n+1)]`
-/

namespace A290079.P15308396950113060638
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249720 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) - ((if ∃ j, f2 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A290079.P15308396950113060638

namespace A290079

/-- `char[2*n]-char[A249720(n+1)]` -/
def P15308396950113060638.Spec : Prop :=
  ∀ n, P15308396950113060638.a n = A290079 n

end A290079

/-! ## A290079.P14457312310487847443

`A000035(A386952(n))`
-/

namespace A290079.P14457312310487847443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A386952 n).toNat

end

end A290079.P14457312310487847443

namespace A290079

/-- `A000035(A386952(n))` -/
def P14457312310487847443.Spec : Prop :=
  ∀ n, P14457312310487847443.a n = A290079 n

end A290079

/-! ## A290079.P13543376584287948370

`A290125(C(5, A290091(n)))`
-/

namespace A290079.P13543376584287948370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290125 (Nat.choose 5 (A290091 n).toNat)

end

end A290079.P13543376584287948370

namespace A290079

/-- `A290125(C(5, A290091(n)))` -/
def P13543376584287948370.Spec : Prop :=
  ∀ n, P13543376584287948370.a n = A290079 n

end A290079

/-! ## A290079.P2784092371277076449

`and(A059841(n), A386952(n))`
-/

namespace A290079.P2784092371277076449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A059841 n) (A386952 n)

end

end A290079.P2784092371277076449

namespace A290079

/-- `and(A059841(n), A386952(n))` -/
def P2784092371277076449.Spec : Prop :=
  ∀ n, P2784092371277076449.a n = A290079 n

end A290079

/-! ## A290079.P12648355582863860051

`and(A060576(n), A386952(n))`
-/

namespace A290079.P12648355582863860051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A060576 n) (A386952 n)

end

end A290079.P12648355582863860051

namespace A290079

/-- `and(A060576(n), A386952(n))` -/
def P12648355582863860051.Spec : Prop :=
  ∀ n, P12648355582863860051.a n = A290079 n

end A290079

/-! ## A290079.P14505553350150063896

`and(A158388(n), A386952(n))`
-/

namespace A290079.P14505553350150063896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A158388 n) (A386952 n)

end

end A290079.P14505553350150063896

namespace A290079

/-- `and(A158388(n), A386952(n))` -/
def P14505553350150063896.Spec : Prop :=
  ∀ n, P14505553350150063896.a n = A290079 n

end A290079

/-! ## A290079.P11321071349662577562

`A023533(2*(A290091(n)+1))`
-/

namespace A290079.P11321071349662577562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023533 (2 * (A290091 n + 1)).toNat

end

end A290079.P11321071349662577562

namespace A290079

/-- `A023533(2*(A290091(n)+1))` -/
def P11321071349662577562.Spec : Prop :=
  ∀ n, P11321071349662577562.a n = A290079 n

end A290079

/-! ## A290079.P3271052163158076887

`(A249733(n)+1+n)%2`
-/

namespace A290079.P3271052163158076887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A249733 n + 1 + (n : ℤ)) 2

end

end A290079.P3271052163158076887

namespace A290079

/-- `(A249733(n)+1+n)%2` -/
def P3271052163158076887.Spec : Prop :=
  ∀ n, P3271052163158076887.a n = A290079 n

end A290079

/-! ## A290079.P5579707269790029944

`and(1, A386952(3*n+2))`
-/

namespace A290079.P5579707269790029944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A386952 (3 * n + 2))

end

end A290079.P5579707269790029944

namespace A290079

/-- `and(1, A386952(3*n+2))` -/
def P5579707269790029944.Spec : Prop :=
  ∀ n, P5579707269790029944.a n = A290079 n

end A290079

/-!
# A290080: a(1) = 0; for n > 1, a(n) = sigma(bigomega(n)).

The programs for A290080, the canonical program `A290080.P6472983260701268477` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290080 has offset 1).

The definition of A290080 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A193511, A193512, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A290080.P6472983260701268477

`A193511(n+1)+A193512(n+1)`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A290080

/-- `A193511(n+1)+A193512(n+1)` -/
def P6472983260701268477.Spec : Prop :=
  ∀ n, P6472983260701268477.a n = A290080 (n + 1)

theorem P6472983260701268477.correct : P6472983260701268477.Spec := by
  intro n
  simp only [A290080, Nat.add_sub_cancel]

end A290080

/-! ## A290080.P10385860794590060303

`∑{d}[∑{e}[1+n, #], #]`
-/

namespace A290080.P10385860794590060303
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), d

end

end A290080.P10385860794590060303

namespace A290080

/-- `∑{d}[∑{e}[1+n, #], #]` -/
def P10385860794590060303.Spec : Prop :=
  ∀ n, (P10385860794590060303.a n : ℤ) = A290080 (n + 1)

end A290080

/-! ## A290080.P8666071242174612483

`∑{d}[log(∏{e}[1+n, exp(#)]), #]`
-/

namespace A290080.P8666071242174612483
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.log (∏ p ∈ Nat.primeFactors (f2 n), Real.exp (Nat.factorization (f2 n) p : ℝ))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (SequenceMachineLib.roundAway (f1 n)).natAbs, d

end

end A290080.P8666071242174612483

namespace A290080

/-- `∑{d}[log(∏{e}[1+n, exp(#)]), #]` -/
def P8666071242174612483.Spec : Prop :=
  ∀ n, (P8666071242174612483.a n : ℤ) = A290080 (n + 1)

end A290080

/-! ## A290080.P4592194892615924463

`∑{d}[log2(∏{e}[n+1, 2^#]), #]`
-/

namespace A290080.P4592194892615924463
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 ((∏ p ∈ Nat.primeFactors (f2 n), 2 ^ Nat.factorization (f2 n) p : ℕ) : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (SequenceMachineLib.roundAway (f1 n)).natAbs, d

end

end A290080.P4592194892615924463

namespace A290080

/-- `∑{d}[log2(∏{e}[n+1, 2^#]), #]` -/
def P4592194892615924463.Spec : Prop :=
  ∀ n, (P4592194892615924463.a n : ℤ) = A290080 (n + 1)

end A290080

/-! ## A290080.P10965611303948313290

`∑{d}[val(∏{e}[n+1, 2^#], 2), #]`
-/

namespace A290080.P10965611303948313290
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (∏ p ∈ Nat.primeFactors (f2 n), 2 ^ Nat.factorization (f2 n) p) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), d

end

end A290080.P10965611303948313290

namespace A290080

/-- `∑{d}[val(∏{e}[n+1, 2^#], 2), #]` -/
def P10965611303948313290.Spec : Prop :=
  ∀ n, (P10965611303948313290.a n : ℤ) = A290080 (n + 1)

end A290080

/-! ## A290080.P2860625486078751636

`∑{d}[∑{p}[n+1, val(n+1, #)], #]`
-/

namespace A290080.P2860625486078751636
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n), SequenceMachineLib.valuation (n + 1) p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), d

end

end A290080.P2860625486078751636

namespace A290080

/-- `∑{d}[∑{p}[n+1, val(n+1, #)], #]` -/
def P2860625486078751636.Spec : Prop :=
  ∀ n, (P2860625486078751636.a n : ℤ) = A290080 (n + 1)

end A290080

/-! ## A290080.P14911104538729232934

`∑{d}[Δ[A022559(n)], #]`
-/

namespace A290080.P14911104538729232934
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022559 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A290080.P14911104538729232934

namespace A290080

/-- `∑{d}[Δ[A022559(n)], #]` -/
def P14911104538729232934.Spec : Prop :=
  ∀ n, (P14911104538729232934.a n : ℤ) = A290080 (n + 1)

end A290080

/-! ## A290080.P7616413768467562261

`∑{d}[A001222(n+1), #]`
-/

namespace A290080.P7616413768467562261
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A290080.P7616413768467562261

namespace A290080

/-- `∑{d}[A001222(n+1), #]` -/
def P7616413768467562261.Spec : Prop :=
  ∀ n, (P7616413768467562261.a n : ℤ) = A290080 (n + 1)

end A290080

/-! ## A290080.P8934682479856064288

`∑{d}[1-A073093(n+1), #]`
-/

namespace A290080.P8934682479856064288
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A073093 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A290080.P8934682479856064288

namespace A290080

/-- `∑{d}[1-A073093(n+1), #]` -/
def P8934682479856064288.Spec : Prop :=
  ∀ n, (P8934682479856064288.a n : ℤ) = A290080 (n + 1)

end A290080

/-! ## A290080.P345001525425017732

`∑{d}[A255201(n+1)/2, #]`
-/

namespace A290080.P345001525425017732
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A255201 (n + 1) : ℚ) / 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (SequenceMachineLib.roundAway (f1 n)).natAbs, d

end

end A290080.P345001525425017732

namespace A290080

/-- `∑{d}[A255201(n+1)/2, #]` -/
def P345001525425017732.Spec : Prop :=
  ∀ n, (P345001525425017732.a n : ℤ) = A290080 (n + 1)

end A290080

/-! ## A290080.P4925265355252427463

`∑{d}[1-A317531(2*(n+1)), #]`
-/

namespace A290080.P4925265355252427463
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A317531 (2 * (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A290080.P4925265355252427463

namespace A290080

/-- `∑{d}[1-A317531(2*(n+1)), #]` -/
def P4925265355252427463.Spec : Prop :=
  ∀ n, (P4925265355252427463.a n : ℤ) = A290080 (n + 1)

end A290080

/-! ## A290080.P4002571897187194335

`∑{d}[A066959(n+1)/(n+1), #]`
-/

namespace A290080.P4002571897187194335
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A066959 (n + 1) : ℚ) / (n + 1 : ℚ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (SequenceMachineLib.roundAway (f1 n)).natAbs, d

end

end A290080.P4002571897187194335

namespace A290080

/-- `∑{d}[A066959(n+1)/(n+1), #]` -/
def P4002571897187194335.Spec : Prop :=
  ∀ n, (P4002571897187194335.a n : ℤ) = A290080 (n + 1)

end A290080

/-! ## A290080.P12331761226231007067

`∑{e}[2^∑{e}[n+1, #], A000203(#)]`
-/

namespace A290080.P12331761226231007067
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ (∑ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), A000203 (Nat.factorization (f1 n) p)

end

end A290080.P12331761226231007067

namespace A290080

/-- `∑{e}[2^∑{e}[n+1, #], A000203(#)]` -/
def P12331761226231007067.Spec : Prop :=
  ∀ n, P12331761226231007067.a n = A290080 (n + 1)

end A290080

/-! ## A290080.P2561076563810416114

`∑{d}[A001222(3*n-(n-2))-1, #]`
-/

namespace A290080.P2561076563810416114
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 ((3 * n : ℤ) - ((n : ℤ) - 2)).toNat - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A290080.P2561076563810416114

namespace A290080

/-- `∑{d}[A001222(3*n-(n-2))-1, #]` -/
def P2561076563810416114.Spec : Prop :=
  ∀ n, (P2561076563810416114.a n : ℤ) = A290080 (n + 1)

end A290080

/-! ## A290080.P12771384406887363068

`A324573(A293442(n+1))`
-/

namespace A290080.P12771384406887363068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324573 (A293442 (n + 1)).toNat

end

end A290080.P12771384406887363068

namespace A290080

/-- `A324573(A293442(n+1))` -/
def P12771384406887363068.Spec : Prop :=
  ∀ n, P12771384406887363068.a n = A290080 (n + 1)

end A290080

/-! ## A290080.P15255938892410572333

`∑{d}[A056239(A105560(n+1)), #]`
-/

namespace A290080.P15255938892410572333
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056239 (A105560 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A290080.P15255938892410572333

namespace A290080

/-- `∑{d}[A056239(A105560(n+1)), #]` -/
def P15255938892410572333.Spec : Prop :=
  ∀ n, (P15255938892410572333.a n : ℤ) = A290080 (n + 1)

end A290080

/-! ## A290080.P2804449137568015922

`∑{d}[A056239(A181819(n+1)), #]`
-/

namespace A290080.P2804449137568015922
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056239 (A181819 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A290080.P2804449137568015922

namespace A290080

/-- `∑{d}[A056239(A181819(n+1)), #]` -/
def P2804449137568015922.Spec : Prop :=
  ∀ n, (P2804449137568015922.a n : ℤ) = A290080 (n + 1)

end A290080

/-! ## A290080.P7582453055220660738

`∑{e}[A061142(n+1), A000203(#)]`
-/

namespace A290080.P7582453055220660738
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061142 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A000203 (Nat.factorization (f1 n).natAbs p)

end

end A290080.P7582453055220660738

namespace A290080

/-- `∑{e}[A061142(n+1), A000203(#)]` -/
def P7582453055220660738.Spec : Prop :=
  ∀ n, P7582453055220660738.a n = A290080 (n + 1)

end A290080

/-! ## A290080.P3338301526908715453

`∑{e}[A068794(n+1), A000203(#)]`
-/

namespace A290080.P3338301526908715453
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068794 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A000203 (Nat.factorization (f1 n).natAbs p)

end

end A290080.P3338301526908715453

namespace A290080

/-- `∑{e}[A068794(n+1), A000203(#)]` -/
def P3338301526908715453.Spec : Prop :=
  ∀ n, P3338301526908715453.a n = A290080 (n + 1)

end A290080

/-! ## A290080.P10190070779166801087

`A193511((n+1)²)/2`
-/

namespace A290080.P10190070779166801087
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A193511 ((n + 1) ^ 2) : ℚ) / 2

end

end A290080.P10190070779166801087

namespace A290080

/-- `A193511((n+1)²)/2` -/
def P10190070779166801087.Spec : Prop :=
  ∀ n, P10190070779166801087.a n = (A290080 (n + 1) : ℚ)

end A290080

/-!
# A290081: a(n) = number of ways of writing n as the sum of two odd positive squares.

The programs for A290081, the canonical program `A290081.P14200794155745244303` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290081 has offset 0).

The definition of A290081 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A290081.P12951010244557329975

`char[or(2, n)]*A000925(n)`
-/

namespace A290081.P12951010244557329975
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 2 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) * A000925 n

end

end A290081.P12951010244557329975

namespace A290081

/-- `char[or(2, n)]*A000925(n)` -/
def P12951010244557329975.Spec : Prop :=
  ∀ n, P12951010244557329975.a n = A290081 n

end A290081

/-! ## A290081.P18021571920040293084

`char[or(2, n)]*A063725(n)`
-/

namespace A290081.P18021571920040293084
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 2 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) * A063725 n

end

end A290081.P18021571920040293084

namespace A290081

/-- `char[or(2, n)]*A063725(n)` -/
def P18021571920040293084.Spec : Prop :=
  ∀ n, P18021571920040293084.a n = A290081 n

end A290081

/-! ## A290081.P6522169921950058219

`A063725(and(n, (-1)^C(n, 2)))`
-/

namespace A290081.P6522169921950058219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063725 (Int.land (n : ℤ) ((-1) ^ Nat.choose n 2)).toNat

end

end A290081.P6522169921950058219

namespace A290081

/-- `A063725(and(n, (-1)^C(n, 2)))` -/
def P6522169921950058219.Spec : Prop :=
  ∀ n, P6522169921950058219.a n = A290081 n

end A290081

/-! ## A290081.P14200794155745244303

`A000925(n)*A021913(n)`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A290081

/-- `A000925(n)*A021913(n)` -/
def P14200794155745244303.Spec : Prop :=
  ∀ n, P14200794155745244303.a n = A290081 n

theorem P14200794155745244303.correct : P14200794155745244303.Spec := by
  intro n
  simp only [A290081]

end A290081

/-! ## A290081.P1826875489314261887

`A000925(n)*A050605(n)`
-/

namespace A290081.P1826875489314261887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000925 n * A050605 n

end

end A290081.P1826875489314261887

namespace A290081

/-- `A000925(n)*A050605(n)` -/
def P1826875489314261887.Spec : Prop :=
  ∀ n, P1826875489314261887.a n = A290081 n

end A290081

/-! ## A290081.P11367181601805463181

`A021913(n)*A063725(n)`
-/

namespace A290081.P11367181601805463181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021913 n * A063725 n

end

end A290081.P11367181601805463181

namespace A290081

/-- `A021913(n)*A063725(n)` -/
def P11367181601805463181.Spec : Prop :=
  ∀ n, P11367181601805463181.a n = A290081 n

end A290081

/-! ## A290081.P10812183499367843409

`A050605(n)*A063725(n)`
-/

namespace A290081.P10812183499367843409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050605 n * A063725 n

end

end A290081.P10812183499367843409

namespace A290081

/-- `A050605(n)*A063725(n)` -/
def P10812183499367843409.Spec : Prop :=
  ∀ n, P10812183499367843409.a n = A290081 n

end A290081

/-! ## A290081.P17401665681233455157

`A000925(n)*A132380(n)`
-/

namespace A290081.P17401665681233455157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000925 n * A132380 n

end

end A290081.P17401665681233455157

namespace A290081

/-- `A000925(n)*A132380(n)` -/
def P17401665681233455157.Spec : Prop :=
  ∀ n, P17401665681233455157.a n = A290081 n

end A290081

/-! ## A290081.P15889521086187621151

`A063725(n)*A132380(n)`
-/

namespace A290081.P15889521086187621151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063725 n * A132380 n

end

end A290081.P15889521086187621151

namespace A290081

/-- `A063725(n)*A132380(n)` -/
def P15889521086187621151.Spec : Prop :=
  ∀ n, P15889521086187621151.a n = A290081 n

end A290081

/-! ## A290081.P13088562662171808172

`and(A000925(n), A040270(n))`
-/

namespace A290081.P13088562662171808172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A000925 n) (A040270 n)

end

end A290081.P13088562662171808172

namespace A290081

/-- `and(A000925(n), A040270(n))` -/
def P13088562662171808172.Spec : Prop :=
  ∀ n, P13088562662171808172.a n = A290081 n

end A290081

/-! ## A290081.P17407937168823201945

`A000925(n)*A248174(n+1)`
-/

namespace A290081.P17407937168823201945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000925 n * A248174 (n + 1)

end

end A290081.P17407937168823201945

namespace A290081

/-- `A000925(n)*A248174(n+1)` -/
def P17407937168823201945.Spec : Prop :=
  ∀ n, P17407937168823201945.a n = A290081 n

end A290081

/-! ## A290081.P16797586258021182275

`A063725(n)*A248174(n+1)`
-/

namespace A290081.P16797586258021182275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063725 n * A248174 (n + 1)

end

end A290081.P16797586258021182275

namespace A290081

/-- `A063725(n)*A248174(n+1)` -/
def P16797586258021182275.Spec : Prop :=
  ∀ n, P16797586258021182275.a n = A290081 n

end A290081

/-! ## A290081.P896146515470085499

`(A050603(n)-1)*A063725(n)`
-/

namespace A290081.P896146515470085499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A050603 n - 1) * A063725 n

end

end A290081.P896146515470085499

namespace A290081

/-- `(A050603(n)-1)*A063725(n)` -/
def P896146515470085499.Spec : Prop :=
  ∀ n, P896146515470085499.a n = A290081 n

end A290081

/-! ## A290081.P8607136744796432618

`(1-A133872(n))*A063725(n)`
-/

namespace A290081.P8607136744796432618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A133872 n) * A063725 n

end

end A290081.P8607136744796432618

namespace A290081

/-- `(1-A133872(n))*A063725(n)` -/
def P8607136744796432618.Spec : Prop :=
  ∀ n, P8607136744796432618.a n = A290081 n

end A290081

/-! ## A290081.P34578149392006289

`and(1, A032438(n))*A000925(n)`
-/

namespace A290081.P34578149392006289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A032438 n) * A000925 n

end

end A290081.P34578149392006289

namespace A290081

/-- `and(1, A032438(n))*A000925(n)` -/
def P34578149392006289.Spec : Prop :=
  ∀ n, P34578149392006289.a n = A290081 n

end A290081

/-! ## A290081.P14508821866924399669

`(1-A118831(n+1)²)*A000925(n)`
-/

namespace A290081.P14508821866924399669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A118831 (n + 1) ^ 2) * A000925 n

end

end A290081.P14508821866924399669

namespace A290081

/-- `(1-A118831(n+1)²)*A000925(n)` -/
def P14508821866924399669.Spec : Prop :=
  ∀ n, P14508821866924399669.a n = A290081 n

end A290081

/-! ## A290081.P40280431159320282

`(1-char[A042965(n+1)])*A000925(n)`
-/

namespace A290081.P40280431159320282
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042965 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)) * A000925 n

end

end A290081.P40280431159320282

namespace A290081

/-- `(1-char[A042965(n+1)])*A000925(n)` -/
def P40280431159320282.Spec : Prop :=
  ∀ n, P40280431159320282.a n = A290081 n

end A290081

/-! ## A290081.P9946082919837592898

`A063725(A050603(n))*A063725(n)`
-/

namespace A290081.P9946082919837592898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063725 (A050603 n).toNat * A063725 n

end

end A290081.P9946082919837592898

namespace A290081

/-- `A063725(A050603(n))*A063725(n)` -/
def P9946082919837592898.Spec : Prop :=
  ∀ n, P9946082919837592898.a n = A290081 n

end A290081

/-! ## A290081.P8791056154614995086

`A000925(n)*A098725(n-A098725(n))`
-/

namespace A290081.P8791056154614995086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000925 n * A098725 ((n : ℤ) - A098725 n).toNat

end

end A290081.P8791056154614995086

namespace A290081

/-- `A000925(n)*A098725(n-A098725(n))` -/
def P8791056154614995086.Spec : Prop :=
  ∀ n, P8791056154614995086.a n = A290081 n

end A290081

/-! ## A290081.P12748911258898542202

`A008442(A065260(n+1))`
-/

namespace A290081.P12748911258898542202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008442 (A065260 (n + 1)).toNat

end

end A290081.P12748911258898542202

namespace A290081

/-- `A008442(A065260(n+1))` -/
def P12748911258898542202.Spec : Prop :=
  ∀ n, P12748911258898542202.a n = A290081 n

end A290081

/-!
# A290083: Odd bisection of A289626.

The programs for A290083, there is no canonical definition to state claims against.
-/

/-! ## A290083.P11376836927101800920

`A289626(2*n+1)`
-/

namespace A290083.P11376836927101800920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289626 (2 * n + 1)

end

end A290083.P11376836927101800920

/-! ## A290083.P2866105835243348964

`A290087(A053194(n+1))`
-/

namespace A290083.P2866105835243348964
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290087 (A053194 (n + 1)).toNat

end

end A290083.P2866105835243348964

/-! ## A290083.P2902294537742112424

`A002260(A289628(2*n+1))`
-/

namespace A290083.P2902294537742112424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (A289628 (2 * n + 1)).toNat

end

end A290083.P2902294537742112424

/-! ## A290083.P7375979847406306750

`A144328(A289628(2*n+1)+1)`
-/

namespace A290083.P7375979847406306750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144328 (A289628 (2 * n + 1) + 1).toNat

end

end A290083.P7375979847406306750

/-! ## A290083.P5782041442398023726

`A193738(A289628(2*n+1)-1)`
-/

namespace A290083.P5782041442398023726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193738 (A289628 (2 * n + 1) - 1).toNat

end

end A290083.P5782041442398023726

/-! ## A290083.P8939480461250859128

`A002262(A289628(2*n+1)+A000007(n))`
-/

namespace A290083.P8939480461250859128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 (A289628 (2 * n + 1) + A000007 n).toNat

end

end A290083.P8939480461250859128

/-! ## A290083.P11178005152949688982

`A003991(A289628(2*n+1))/A101296(2*n+1)`
-/

namespace A290083.P11178005152949688982
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003991 (A289628 (2 * n + 1)).toNat : ℚ) / (A101296 (2 * n + 1) : ℚ)

end

end A290083.P11178005152949688982

/-!
# A290084: a(1) = a(2) = 1; for n > 2, a(n) = A000010(n) / A270492(n).

The programs for A290084, there is no canonical definition to state claims against.
-/

/-! ## A290084.P2256825954643368957

`A000010(n+1)/A028310(A270492(n+1))`
-/

namespace A290084.P2256825954643368957
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000010 (n + 1) : ℚ) / (A028310 (A270492 (n + 1)).toNat : ℚ)

end

end A290084.P2256825954643368957

/-! ## A290084.P3460977503047144835

`A000026(A034380(n+1)^A046073(n+1))`
-/

namespace A290084.P3460977503047144835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000026 (SequenceMachineLib.roundAway ((A034380 (n + 1) : ℚ) ^ (A046073 (n + 1) : ℤ))).toNat

end

end A290084.P3460977503047144835

/-! ## A290084.P8526609015468205129

`A033273(A034380(n+1)^A002322(n+1))`
-/

namespace A290084.P8526609015468205129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033273 (SequenceMachineLib.roundAway ((A034380 (n + 1) : ℚ) ^ (A002322 (n + 1) : ℤ))).toNat

end

end A290084.P8526609015468205129

/-! ## A290084.P17317947974927942433

`∏{e}[A034380(n+1)^(A134198(n+1)-A051903(n+1)), #]`
-/

namespace A290084.P17317947974927942433
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A034380 (n + 1) : ℚ) ^ (A134198 (n + 1) - A051903 (n + 1) : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (SequenceMachineLib.roundAway (f1 n)).natAbs, Nat.factorization (SequenceMachineLib.roundAway (f1 n)).natAbs p

end

end A290084.P17317947974927942433

/-! ## A290084.P14883664622329921663

`∏{e}[A034380(n+1)^(A104192(n+1)-A104195(n+1)), #]`
-/

namespace A290084.P14883664622329921663
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A034380 (n + 1) : ℚ) ^ (A104192 (n + 1) - A104195 (n + 1) : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (SequenceMachineLib.roundAway (f1 n)).natAbs, Nat.factorization (SequenceMachineLib.roundAway (f1 n)).natAbs p

end

end A290084.P14883664622329921663

/-! ## A290084.P15604688993305166106

`A000005(A000010(A034380(n+1)^A002322(n+1)))`
-/

namespace A290084.P15604688993305166106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A000010 (SequenceMachineLib.roundAway ((A034380 (n + 1) : ℚ) ^ (A002322 (n + 1) : ℤ))).toNat).toNat

end

end A290084.P15604688993305166106

/-!
# A290085: a(n) = A289626(A000005(n)).

The programs for A290085, there is no canonical definition to state claims against.
-/

/-! ## A290085.P5399533131497280198

`A289626(A000005(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A290085.P5399533131497280198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289626 (A000005 (n + 1)).toNat

end

end A290085.P5399533131497280198

/-! ## A290085.P2429486662855010366

`A289626(∏{e}[1+n, #+1])`
-/

namespace A290085.P2429486662855010366
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289626 (∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1))

end

end A290085.P2429486662855010366

/-! ## A290085.P1491365881007673479

`A096862(A286518(n+1))`
-/

namespace A290085.P1491365881007673479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096862 (A286518 (n + 1)).toNat

end

end A290085.P1491365881007673479

/-! ## A290085.P18405944745661127082

`gcd(A084113(n+1), A219196(n))`
-/

namespace A290085.P18405944745661127082
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A084113 (n + 1)) (A219196 n)

end

end A290085.P18405944745661127082

/-! ## A290085.P16659397896677273774

`A166497(A280684(n+1))`
-/

namespace A290085.P16659397896677273774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166497 (A280684 (n + 1)).toNat

end

end A290085.P16659397896677273774

/-!
# A290086: a(n) = A289626(A000010(n)).

The programs for A290086, there is no canonical definition to state claims against.
-/

/-! ## A290086.P6871134311534774359

`A289626(A000010(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A290086.P6871134311534774359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289626 (A000010 (n + 1)).toNat

end

end A290086.P6871134311534774359

/-! ## A290086.P1566393791951328967

`A289626(Δ[A005728(n)])`
-/

namespace A290086.P1566393791951328967
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005728 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289626 (f1 (n + 1) - f1 n).toNat

end

end A290086.P1566393791951328967

/-!
# A290087: a(1) = 0; for n > 1, a(n) = A289626(A051953(n)).

The programs for A290087, there is no canonical definition to state claims against.
-/

/-! ## A290087.P12599665928255230583

`A054634(A054571(n+1)^5)`
-/

namespace A290087.P12599665928255230583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054634 (A054571 (n + 1) ^ 5).toNat

end

end A290087.P12599665928255230583

/-! ## A290087.P8862676222325923551

`A318717(n+1)-A010054(A003242(n+3))`
-/

namespace A290087.P8862676222325923551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318717 (n + 1) - A010054 (A003242 (n + 3)).toNat

end

end A290087.P8862676222325923551

/-! ## A290087.P16654349671890878631

`A323369(n+1)%A110798(3*n+2)-A322592(n+1)`
-/

namespace A290087.P16654349671890878631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A323369 (n + 1)) (A110798 (3 * n + 2)) - A322592 (n + 1)

end

end A290087.P16654349671890878631

/-! ## A290087.P12754640381758634726

`A323400(n+1)%A110798(3*n+2)-A322592(n+1)`
-/

namespace A290087.P12754640381758634726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A323400 (n + 1)) (A110798 (3 * n + 2)) - A322592 (n + 1)

end

end A290087.P12754640381758634726

/-!
# A290088: a(n) = A289626(A000203(n)).

The programs for A290088, there is no canonical definition to state claims against.
-/

/-! ## A290088.P11790956380040103365

`A289626(A000203(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A290088.P11790956380040103365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289626 (A000203 (n + 1)).toNat

end

end A290088.P11790956380040103365

/-! ## A290088.P1465606911213983683

`A289626(∑{d}[1+n, #])`
-/

namespace A290088.P1465606911213983683
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289626 (∑ d ∈ Nat.divisors (f1 n), d)

end

end A290088.P1465606911213983683

/-!
# A290089: Filter-sequence for the prime signature of cototient: a(1) = 0; for n > 1, a(n) = A101296(A051953(n)).

The programs for A290089, the canonical program `A290089.P18168785963007816849` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290089 has offset 1).

The definition of A290089 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A290089.P18168785963007816849

`A101296(A016035(n+1)+1)%(n+1)`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A290089

/-- `A101296(A016035(n+1)+1)%(n+1)` -/
def P18168785963007816849.Spec : Prop :=
  ∀ n, P18168785963007816849.a n = A290089 (n + 1)

theorem P18168785963007816849.correct : P18168785963007816849.Spec := by
  intro n
  simp only [A290089, Nat.add_sub_cancel]

end A290089

/-! ## A290089.P13502979603767423550

`A101296(A028310(A051953(n+1)))%A080513(n)`
-/

namespace A290089.P13502979603767423550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A101296 (A028310 (A051953 (n + 1)).toNat).toNat) (A080513 n)

end

end A290089.P13502979603767423550

namespace A290089

/-- `A101296(A028310(A051953(n+1)))%A080513(n)` -/
def P13502979603767423550.Spec : Prop :=
  ∀ n, P13502979603767423550.a n = A290089 (n + 1)

end A290089

/-! ## A290089.P11891029467409072716

`A336123(A282659(n+1))`
-/

namespace A290089.P11891029467409072716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336123 (A282659 (n + 1)).toNat

end

end A290089.P11891029467409072716

namespace A290089

/-- `A336123(A282659(n+1))` -/
def P11891029467409072716.Spec : Prop :=
  ∀ n, P11891029467409072716.a n = A290089 (n + 1)

end A290089

/-!
# A290090: a(n) is the number of proper divisors of n that are odious (A000069).

The programs for A290090, the canonical program `A290090.P12479799207567123634` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290090 has offset 1).

The definition of A290090 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A290090.P12479799207567123634

`A227872(n+1)-A010060(n+1)`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A290090

/-- `A227872(n+1)-A010060(n+1)` -/
def P12479799207567123634.Spec : Prop :=
  ∀ n, P12479799207567123634.a n = A290090 (n + 1)

theorem P12479799207567123634.correct : P12479799207567123634.Spec := by
  intro n
  simp only [A290090, Nat.add_sub_cancel]

end A290090

/-! ## A290090.P7607859738578657192

`A007814(A293231(n+1))`
-/

namespace A290090.P7607859738578657192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007814 (A293231 (n + 1)).toNat

end

end A290090.P7607859738578657192

namespace A290090

/-- `A007814(A293231(n+1))` -/
def P7607859738578657192.Spec : Prop :=
  ∀ n, P7607859738578657192.a n = A290090 (n + 1)

end A290090

/-! ## A290090.P16012446043241297722

`∑{d}[n+1, A000120(#%(n+1))%2]`
-/

namespace A290090.P16012446043241297722
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), Int.tmod (A000120 (d % (n + 1))) 2

end

end A290090.P16012446043241297722

namespace A290090

/-- `∑{d}[n+1, A000120(#%(n+1))%2]` -/
def P16012446043241297722.Spec : Prop :=
  ∀ n, P16012446043241297722.a n = A290090 (n + 1)

end A290090

/-! ## A290090.P8924075636643342725

`∑{d}[n+1, A010060(#)]-A010060(n+1)`
-/

namespace A290090.P8924075636643342725
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A010060 d - A010060 (n + 1)

end

end A290090.P8924075636643342725

namespace A290090

/-- `∑{d}[n+1, A010060(#)]-A010060(n+1)` -/
def P8924075636643342725.Spec : Prop :=
  ∀ n, P8924075636643342725.a n = A290090 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8924075636643342725.correct : P8924075636643342725.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290090] [A290090.P8924075636643342725.f1, A290090.P8924075636643342725.a, A290090.P12479799207567123634.a] [A010060, A010060.P3080921269106500717.a, A227872, A227872.P9091759505244018972.f1, A227872.P9091759505244018972.a, A000035, A000035.P2023072528413494694.a, A000120, A000120.P2816527436160941581.a, A005187, A005187.P3874015513960485494.a]

end A290090

/-! ## A290090.P14540344126997774397

`∑{d}[n+1, A157658(#)*A227872((n+1)/#)]`
-/

namespace A290090.P14540344126997774397
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A157658 d * A227872 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A290090.P14540344126997774397

namespace A290090

/-- `∑{d}[n+1, A157658(#)*A227872((n+1)/#)]` -/
def P14540344126997774397.Spec : Prop :=
  ∀ n, P14540344126997774397.a n = A290090 (n + 1)

end A290090

/-! ## A290090.P9679971351590228125

`A227872(n+1)-A001969(n+2)%2`
-/

namespace A290090.P9679971351590228125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227872 (n + 1) - Int.tmod (A001969 (n + 2)) 2

end

end A290090.P9679971351590228125

namespace A290090

/-- `A227872(n+1)-A001969(n+2)%2` -/
def P9679971351590228125.Spec : Prop :=
  ∀ n, P9679971351590228125.a n = A290090 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9679971351590228125.correct : P9679971351590228125.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290090] [A290090.P9679971351590228125.a, A290090.P12479799207567123634.a] [A001969, A001969.P9139304774861292784.a, A010060, A010060.P3080921269106500717.a, A227872, A227872.P9091759505244018972.f1, A227872.P9091759505244018972.a, A000035, A000035.P2023072528413494694.a, A000120, A000120.P2816527436160941581.a, A005187, A005187.P3874015513960485494.a]

end A290090

/-! ## A290090.P13250707321630581671

`A227872(n+1)-A000035(A193231(n+1))`
-/

namespace A290090.P13250707321630581671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227872 (n + 1) - A000035 (A193231 (n + 1)).toNat

end

end A290090.P13250707321630581671

namespace A290090

/-- `A227872(n+1)-A000035(A193231(n+1))` -/
def P13250707321630581671.Spec : Prop :=
  ∀ n, P13250707321630581671.a n = A290090 (n + 1)

end A290090

/-! ## A290090.P1863867855535624911

`val(A293231(n+1), 2)`
-/

namespace A290090.P1863867855535624911
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A293231 (n + 1)).toNat 2

end

end A290090.P1863867855535624911

namespace A290090

/-- `val(A293231(n+1), 2)` -/
def P1863867855535624911.Spec : Prop :=
  ∀ n, (P1863867855535624911.a n : ℤ) = A290090 (n + 1)

end A290090

/-!
# A290091: Filter based on 1-digits of base-3 expansion: a(n) = A278222(A289813(n)).

The programs for A290091, the canonical program `A290091.P8071021601090758947` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290091 has offset 0).

The definition of A290091 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A289813, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A290091.P8071021601090758947

`A278222(A289813(n))`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A290091

/-- `A278222(A289813(n))` -/
def P8071021601090758947.Spec : Prop :=
  ∀ n, P8071021601090758947.a n = A290091 n

theorem P8071021601090758947.correct : P8071021601090758947.Spec := by
  intro n
  simp only [A290091]

end A290091

/-! ## A290091.P8561164159728276217

`A290092(A004488(n))`
-/

namespace A290091.P8561164159728276217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290092 (A004488 n).toNat

end

end A290091.P8561164159728276217

namespace A290091

/-- `A290092(A004488(n))` -/
def P8561164159728276217.Spec : Prop :=
  ∀ n, P8561164159728276217.a n = A290091 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P8561164159728276217.correct : P8561164159728276217.Spec := by
  sequence_tactic Tactics.offset_window_closers [A290091] [A290091.P8561164159728276217.a, A290091.P8071021601090758947.a] []

end A290091

/-! ## A290091.P9053589779383655315

`A278219(A332497(n))`
-/

namespace A290091.P9053589779383655315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278219 (A332497 n).toNat

end

end A290091.P9053589779383655315

namespace A290091

/-- `A278219(A332497(n))` -/
def P9053589779383655315.Spec : Prop :=
  ∀ n, P9053589779383655315.a n = A290091 n

end A290091

/-! ## A290091.P1281916481900119989

`A002260(A290093(n))`
-/

namespace A290091.P1281916481900119989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (A290093 n).toNat

end

end A290091.P1281916481900119989

namespace A290091

/-- `A002260(A290093(n))` -/
def P1281916481900119989.Spec : Prop :=
  ∀ n, P1281916481900119989.a n = A290091 n

end A290091

/-! ## A290091.P10553998803032855975

`A333145(A369818(n+1))`
-/

namespace A290091.P10553998803032855975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333145 (A369818 (n + 1)).toNat

end

end A290091.P10553998803032855975

namespace A290091

/-- `A333145(A369818(n+1))` -/
def P10553998803032855975.Spec : Prop :=
  ∀ n, P10553998803032855975.a n = A290091 n

end A290091

/-!
# A290092: Filter based on 2-digits of base-3 expansion: a(n) = A278222(A289814(n)).

The programs for A290092, the canonical program `A290092.P11702176090070994721` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290092 has offset 0).

The definition of A290092 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A289814, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A290092.P11702176090070994721

`A278222(A289814(n))`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A290092

/-- `A278222(A289814(n))` -/
def P11702176090070994721.Spec : Prop :=
  ∀ n, P11702176090070994721.a n = A290092 n

theorem P11702176090070994721.correct : P11702176090070994721.Spec := by
  intro n
  simp only [A290092]

end A290092

/-! ## A290092.P12405969384016757962

`A290091(A004488(n))`
-/

namespace A290092.P12405969384016757962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290091 (A004488 n).toNat

end

end A290092.P12405969384016757962

namespace A290092

/-- `A290091(A004488(n))` -/
def P12405969384016757962.Spec : Prop :=
  ∀ n, P12405969384016757962.a n = A290092 n

end A290092

/-! ## A290092.P8598562615649669080

`A291771(A274601(n+1))`
-/

namespace A290092.P8598562615649669080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291771 (A274601 (n + 1)).toNat

end

end A290092.P8598562615649669080

namespace A290092

/-- `A291771(A274601(n+1))` -/
def P8598562615649669080.Spec : Prop :=
  ∀ n, P8598562615649669080.a n = A290092 n

end A290092

/-! ## A290092.P15853910501958209819

`A278219(A332498(n))`
-/

namespace A290092.P15853910501958209819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278219 (A332498 n).toNat

end

end A290092.P15853910501958209819

namespace A290092

/-- `A278219(A332498(n))` -/
def P15853910501958209819.Spec : Prop :=
  ∀ n, P15853910501958209819.a n = A290092 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P15853910501958209819.correct : P15853910501958209819.Spec := by
  sequence_tactic Tactics.offset_window_closers [A290092] [A290092.P15853910501958209819.a, A290092.P11702176090070994721.a] []

end A290092

/-! ## A290092.P13492040185874343395

`A004736(A290093(n))`
-/

namespace A290092.P13492040185874343395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004736 (A290093 n).toNat

end

end A290092.P13492040185874343395

namespace A290092

/-- `A004736(A290093(n))` -/
def P13492040185874343395.Spec : Prop :=
  ∀ n, P13492040185874343395.a n = A290092 n

end A290092

/-!
# A290093: Compound filter (for base-3 digit runlengths): a(n) = P(A290091(n), A290092(n)), where P(n,k) is sequence A000027 used as a pairing function.

The programs for A290093, the canonical program `A290093.P8391015424067405115` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290093 has offset 0).

The definition of A290093 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A290091, A290092, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A290093.P8391015424067405115

`1/2*(2+(A290091(n)+A290092(n))²-A290091(n)-3*A290092(n))`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A290093

/-- `1/2*(2+(A290091(n)+A290092(n))²-A290091(n)-3*A290092(n))` -/
def P8391015424067405115.Spec : Prop :=
  ∀ n, P8391015424067405115.a n = (A290093 n : ℚ)

end A290093

/-!
# A290094: Lexicographically earliest infinite sequence such that a(i) = a(j) => A278222(A289813(i)) = A278222(A289813(j)) and A278222(A289814(i)) = A278222(A289814(j)) for all i, j >= 0.

The programs for A290094, there is no canonical definition to state claims against.
-/

/-! ## A290094.P13011246677499466912

`A387188(lt[A183567(n), A006530(3*n+2)])`
-/

namespace A290094.P13011246677499466912
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183567 (n + 10)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (3 * n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387188 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A290094.P13011246677499466912

/-!
# A290095: a(n) = A275725(A060126(n)); prime factorization encodings of cycle-polynomials computed for finite permutations listed in reversed colexicographic ordering.

The programs for A290095, there is no canonical definition to state claims against.
-/

/-! ## A290095.P11357826443138780224

`A275725(A060126(n))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A290095.P11357826443138780224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275725 (A060126 n).toNat

end

end A290095.P11357826443138780224

/-!
# A290096: Filter-sequence related to cycle-structure of permutations listed in table A055089: Least number with the same prime signature as A290095.

The programs for A290096, there is no canonical definition to state claims against.
-/

/-! ## A290096.P3817732475095217314

`A278225(A060126(n))`
-/

namespace A290096.P3817732475095217314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278225 (A060126 n).toNat

end

end A290096.P3817732475095217314

/-! ## A290096.P8805650120952921658

`A046523(A290095(n))`
-/

namespace A290096.P8805650120952921658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046523 (A290095 n).toNat

end

end A290096.P8805650120952921658

/-! ## A290096.P10935733574175530118

`A278523(lcm(2, A290095(n)))`
-/

namespace A290096.P10935733574175530118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278523 (Int.lcm 2 (A290095 n))

end

end A290096.P10935733574175530118

/-!
# A290097: Restricted growth sequence transform of A290096, related to cycle-structure of permutations listed in table A055089.

The programs for A290097, there is no canonical definition to state claims against.
-/

/-! ## A290097.P13731554836236157217

`A275727(A060119(n))+A035263(A048578(n))`
-/

namespace A290097.P13731554836236157217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275727 (A060119 n).toNat + A035263 (A048578 n).toNat

end

end A290097.P13731554836236157217

/-! ## A290097.P17834065746108663917

`A275727(A060119(n))+A000035(A045970(n+1))`
-/

namespace A290097.P17834065746108663917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275727 (A060119 n).toNat + A000035 (A045970 (n + 1)).toNat

end

end A290097.P17834065746108663917

/-! ## A290097.P1296526211074197921

`A275727(A060119(n))+A054977(A045969(n+1))`
-/

namespace A290097.P1296526211074197921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275727 (A060119 n).toNat + A054977 (A045969 (n + 1)).toNat

end

end A290097.P1296526211074197921

/-! ## A290097.P12134037439300447815

`A275727(A060119(n))+A000120(A000010(2^n))`
-/

namespace A290097.P12134037439300447815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275727 (A060119 n).toNat + A000120 (A000010 (2 ^ n)).toNat

end

end A290097.P12134037439300447815

/-!
# A290098: Characteristic function for A003658 (fundamental discriminants of real quadratic fields).

The programs for A290098, the canonical program `A290098.P17364170606712766621` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290098 has offset 1).

The definition of A290098 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A290098.P9469227219803952233

`A397787(1+n)%2`
-/

namespace A290098.P9469227219803952233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A397787 (1 + n)) 2

end

end A290098.P9469227219803952233

namespace A290098

/-- `A397787(1+n)%2` -/
def P9469227219803952233.Spec : Prop :=
  ∀ n, P9469227219803952233.a n = A290098 (n + 1)

end A290098

/-! ## A290098.P13532374058355780949

`Δ[fp[A003658(n+1)]]`
-/

namespace A290098.P13532374058355780949
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003658 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A290098.P13532374058355780949

namespace A290098

/-- `Δ[fp[A003658(n+1)]]` -/
def P13532374058355780949.Spec : Prop :=
  ∀ n, P13532374058355780949.a n = A290098 (n + 1)

end A290098

/-! ## A290098.P3739671939725032310

`char[A003658(1+n)-1]`
-/

namespace A290098.P3739671939725032310
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003658 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A290098.P3739671939725032310

namespace A290098

/-- `char[A003658(1+n)-1]` -/
def P3739671939725032310.Spec : Prop :=
  ∀ n, (P3739671939725032310.a n : ℤ) = A290098 (n + 1)

end A290098

/-! ## A290098.P10998401136772891715

`A000035(A397787(n+1))`
-/

namespace A290098.P10998401136772891715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A397787 (n + 1)).toNat

end

end A290098.P10998401136772891715

namespace A290098

/-- `A000035(A397787(n+1))` -/
def P10998401136772891715.Spec : Prop :=
  ∀ n, P10998401136772891715.a n = A290098 (n + 1)

end A290098

/-! ## A290098.P11557275009390281005

`and(A060576(n), A397787(n+1))`
-/

namespace A290098.P11557275009390281005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A060576 n) (A397787 (n + 1))

end

end A290098.P11557275009390281005

namespace A290098

/-- `and(A060576(n), A397787(n+1))` -/
def P11557275009390281005.Spec : Prop :=
  ∀ n, P11557275009390281005.a n = A290098 (n + 1)

end A290098

/-! ## A290098.P1892549286614044045

`and(A220838(n+1), A359590(n+1))`
-/

namespace A290098.P1892549286614044045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A220838 (n + 1)) (A359590 (n + 1))

end

end A290098.P1892549286614044045

namespace A290098

/-- `and(A220838(n+1), A359590(n+1))` -/
def P1892549286614044045.Spec : Prop :=
  ∀ n, P1892549286614044045.a n = A290098 (n + 1)

end A290098

/-! ## A290098.P4684970296143218811

`∑{d}[n+1, A008683(#)*A086669((n+1)/#)]`
-/

namespace A290098.P4684970296143218811
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008683 d * A086669 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A290098.P4684970296143218811

namespace A290098

/-- `∑{d}[n+1, A008683(#)*A086669((n+1)/#)]` -/
def P4684970296143218811.Spec : Prop :=
  ∀ n, P4684970296143218811.a n = A290098 (n + 1)

end A290098

/-! ## A290098.P17364170606712766621

`and(A000541(A063659(n+1)), A014695(n))`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A290098

/-- `and(A000541(A063659(n+1)), A014695(n))` -/
def P17364170606712766621.Spec : Prop :=
  ∀ n, P17364170606712766621.a n = A290098 (n + 1)

theorem P17364170606712766621.correct : P17364170606712766621.Spec := by
  intro n
  simp only [A290098, Nat.add_sub_cancel]

end A290098

/-! ## A290098.P11219761866108843969

`(A037449(n+1)-n)^-A067373(n+1)`
-/

namespace A290098.P11219761866108843969
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A037449 (n + 1) - (n : ℤ) : ℚ) ^ (-A067373 (n + 1) : ℤ)

end

end A290098.P11219761866108843969

namespace A290098

/-- `(A037449(n+1)-n)^-A067373(n+1)` -/
def P11219761866108843969.Spec : Prop :=
  ∀ n, P11219761866108843969.a n = (A290098 (n + 1) : ℚ)

end A290098

/-! ## A290098.P4548592902190669018

`char[A037449(n+1)-1]`
-/

namespace A290098.P4548592902190669018
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037449 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A290098.P4548592902190669018

namespace A290098

/-- `char[A037449(n+1)-1]` -/
def P4548592902190669018.Spec : Prop :=
  ∀ n, (P4548592902190669018.a n : ℤ) = A290098 (n + 1)

end A290098

/-! ## A290098.P11611088872883014062

`val(A002144(n+1), A002144(A037449(n+1)))`
-/

namespace A290098.P11611088872883014062
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A002144 (n + 1)).toNat (A002144 (A037449 (n + 1)).toNat).toNat

end

end A290098.P11611088872883014062

namespace A290098

/-- `val(A002144(n+1), A002144(A037449(n+1)))` -/
def P11611088872883014062.Spec : Prop :=
  ∀ n, (P11611088872883014062.a n : ℤ) = A290098 (n + 1)

end A290098

/-! ## A290098.P17739663226947513965

`val(A007500(n+1), A007500(A037449(n+1)))`
-/

namespace A290098.P17739663226947513965
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A007500 (n + 1)).toNat (A007500 (A037449 (n + 1)).toNat).toNat

end

end A290098.P17739663226947513965

namespace A290098

/-- `val(A007500(n+1), A007500(A037449(n+1)))` -/
def P17739663226947513965.Spec : Prop :=
  ∀ n, (P17739663226947513965.a n : ℤ) = A290098 (n + 1)

end A290098

/-! ## A290098.P4436661946067847707

`val(A065091(A037449(n+1)), A065091(n+1))`
-/

namespace A290098.P4436661946067847707
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A065091 (A037449 (n + 1)).toNat).toNat (A065091 (n + 1)).toNat

end

end A290098.P4436661946067847707

namespace A290098

/-- `val(A065091(A037449(n+1)), A065091(n+1))` -/
def P4436661946067847707.Spec : Prop :=
  ∀ n, (P4436661946067847707.a n : ℤ) = A290098 (n + 1)

end A290098

/-! ## A290098.P6737042601685257392

`and(A004119(n), A397787(n+1))`
-/

namespace A290098.P6737042601685257392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A004119 n) (A397787 (n + 1))

end

end A290098.P6737042601685257392

namespace A290098

/-- `and(A004119(n), A397787(n+1))` -/
def P6737042601685257392.Spec : Prop :=
  ∀ n, P6737042601685257392.a n = A290098 (n + 1)

end A290098

/-! ## A290098.P16053711166031823342

`and(A048578(n), A397787(n+1))`
-/

namespace A290098.P16053711166031823342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A048578 n) (A397787 (n + 1))

end

end A290098.P16053711166031823342

namespace A290098

/-- `and(A048578(n), A397787(n+1))` -/
def P16053711166031823342.Spec : Prop :=
  ∀ n, P16053711166031823342.a n = A290098 (n + 1)

end A290098

/-! ## A290098.P3447345054712573178

`and(A020737(n), A397787(n+1))`
-/

namespace A290098.P3447345054712573178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A020737 n) (A397787 (n + 1))

end

end A290098.P3447345054712573178

namespace A290098

/-- `and(A020737(n), A397787(n+1))` -/
def P3447345054712573178.Spec : Prop :=
  ∀ n, P3447345054712573178.a n = A290098 (n + 1)

end A290098

/-! ## A290098.P6600455513917950610

`and(A033622(n), A397787(n+1))`
-/

namespace A290098.P6600455513917950610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A033622 n) (A397787 (n + 1))

end

end A290098.P6600455513917950610

namespace A290098

/-- `and(A033622(n), A397787(n+1))` -/
def P6600455513917950610.Spec : Prop :=
  ∀ n, P6600455513917950610.a n = A290098 (n + 1)

end A290098

/-! ## A290098.P9390988134943178535

`and(A195744(n), A397787(n+1))`
-/

namespace A290098.P9390988134943178535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A195744 n) (A397787 (n + 1))

end

end A290098.P9390988134943178535

namespace A290098

/-- `and(A195744(n), A397787(n+1))` -/
def P9390988134943178535.Spec : Prop :=
  ∀ n, P9390988134943178535.a n = A290098 (n + 1)

end A290098

/-! ## A290098.P6746701736553084047

`and(A122041(n+1), A397787(n+1))`
-/

namespace A290098.P6746701736553084047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A122041 (n + 1)) (A397787 (n + 1))

end

end A290098.P6746701736553084047

namespace A290098

/-- `and(A122041(n+1), A397787(n+1))` -/
def P6746701736553084047.Spec : Prop :=
  ∀ n, P6746701736553084047.a n = A290098 (n + 1)

end A290098

/-! ## A290098.P17253644715167920157

`and(A159225(n+2), A397787(n+1))`
-/

namespace A290098.P17253644715167920157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A159225 (n + 2)) (A397787 (n + 1))

end

end A290098.P17253644715167920157

namespace A290098

/-- `and(A159225(n+2), A397787(n+1))` -/
def P17253644715167920157.Spec : Prop :=
  ∀ n, P17253644715167920157.a n = A290098 (n + 1)

end A290098

/-!
# A290099: Multiplicative with a(2^e) = (-1)^e and a(p^e) = prevprime(p)^e for odd primes p.

The programs for A290099, the canonical program `A290099.P10330388758104841072` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290099 has offset 1).

The definition of A290099 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A290099.P10330388758104841072

`(-1)^A007814(n+1)*A064989(n+1)`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A290099

/-- `(-1)^A007814(n+1)*A064989(n+1)` -/
def P10330388758104841072.Spec : Prop :=
  ∀ n, P10330388758104841072.a n = (A290099 (n + 1) : ℚ)

end A290099

/-! ## A290099.P8784461589300428107

`(-1)^val(n+1, 2)*A064989(n+1)`
-/

namespace A290099.P8784461589300428107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ SequenceMachineLib.valuation (n + 1) 2 * A064989 (n + 1)

end

end A290099.P8784461589300428107

namespace A290099

/-- `(-1)^val(n+1, 2)*A064989(n+1)` -/
def P8784461589300428107.Spec : Prop :=
  ∀ n, P8784461589300428107.a n = A290099 (n + 1)

end A290099

/-! ## A290099.P6517435763264186481

`A064989(lcm(4, n+1)/4)/(-1)^val(n+1, 2)`
-/

namespace A290099.P6517435763264186481
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A064989 (SequenceMachineLib.roundAway ((Nat.lcm 4 (n + 1) : ℚ) / 4)).toNat : ℚ) / ((-1) ^ SequenceMachineLib.valuation (n + 1) 2 : ℚ)

end

end A290099.P6517435763264186481

namespace A290099

/-- `A064989(lcm(4, n+1)/4)/(-1)^val(n+1, 2)` -/
def P6517435763264186481.Spec : Prop :=
  ∀ n, P6517435763264186481.a n = (A290099 (n + 1) : ℚ)

end A290099

/-! ## A290099.P12385863867398939789

`A064989((n+1)/gcd(n+1, 256))/(-1)^val(n+1, 2)`
-/

namespace A290099.P12385863867398939789
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A064989 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (Nat.gcd (n + 1) 256 : ℚ))).toNat : ℚ) / ((-1) ^ SequenceMachineLib.valuation (n + 1) 2 : ℚ)

end

end A290099.P12385863867398939789

namespace A290099

/-- `A064989((n+1)/gcd(n+1, 256))/(-1)^val(n+1, 2)` -/
def P12385863867398939789.Spec : Prop :=
  ∀ n, P12385863867398939789.a n = (A290099 (n + 1) : ℚ)

end A290099

/-! ## A290099.P12810784989902057261

`A064989((n+1)/2^val(n+1, 2))/(-1)^val(n+1, 2)`
-/

namespace A290099.P12810784989902057261
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A064989 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℚ))).toNat : ℚ) / ((-1) ^ SequenceMachineLib.valuation (n + 1) 2 : ℚ)

end

end A290099.P12810784989902057261

namespace A290099

/-- `A064989((n+1)/2^val(n+1, 2))/(-1)^val(n+1, 2)` -/
def P12810784989902057261.Spec : Prop :=
  ∀ n, P12810784989902057261.a n = (A290099 (n + 1) : ℚ)

end A290099

/-! ## A290099.P3122304425130833893

`(-1)^val(n+1, 2)*A064216(((n+1)/2^val(n+1, 2)+1)/2)`
-/

namespace A290099.P3122304425130833893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ SequenceMachineLib.valuation (n + 1) 2 * A064216 (SequenceMachineLib.roundAway (((n + 1 : ℚ) / (2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℚ) + 1) / 2)).toNat

end

end A290099.P3122304425130833893

namespace A290099

/-- `(-1)^val(n+1, 2)*A064216(((n+1)/2^val(n+1, 2)+1)/2)` -/
def P3122304425130833893.Spec : Prop :=
  ∀ n, P3122304425130833893.a n = A290099 (n + 1)

end A290099

/-! ## A290099.P16374957872671840435

`A064989(n+1)*A309873(n+1)`
-/

namespace A290099.P16374957872671840435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064989 (n + 1) * A309873 (n + 1)

end

end A290099.P16374957872671840435

namespace A290099

/-- `A064989(n+1)*A309873(n+1)` -/
def P16374957872671840435.Spec : Prop :=
  ∀ n, P16374957872671840435.a n = A290099 (n + 1)

end A290099

/-! ## A290099.P14811872917130234809

`A064989(n+1)/A008836(2^val(n+1, 2))`
-/

namespace A290099.P14811872917130234809
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A064989 (n + 1) : ℚ) / (A008836 (2 ^ SequenceMachineLib.valuation (n + 1) 2) : ℚ)

end

end A290099.P14811872917130234809

namespace A290099

/-- `A064989(n+1)/A008836(2^val(n+1, 2))` -/
def P14811872917130234809.Spec : Prop :=
  ∀ n, P14811872917130234809.a n = (A290099 (n + 1) : ℚ)

end A290099

/-! ## A290099.P7259314534984839586

`∑{d}[n+1, A309873(#)*A349127((n+1)/#)]`
-/

namespace A290099.P7259314534984839586
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A309873 d * A349127 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A290099.P7259314534984839586

namespace A290099

/-- `∑{d}[n+1, A309873(#)*A349127((n+1)/#)]` -/
def P7259314534984839586.Spec : Prop :=
  ∀ n, P7259314534984839586.a n = A290099 (n + 1)

end A290099

/-! ## A290099.P13867497247922949211

`A033999(A085058(n))*A064989(n+1)`
-/

namespace A290099.P13867497247922949211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 (A085058 n).toNat * A064989 (n + 1)

end

end A290099.P13867497247922949211

namespace A290099

/-- `A033999(A085058(n))*A064989(n+1)` -/
def P13867497247922949211.Spec : Prop :=
  ∀ n, P13867497247922949211.a n = A290099 (n + 1)

end A290099

/-! ## A290099.P13102646956804890723

`A049347(A135481(n))*A064989(n+1)`
-/

namespace A290099.P13102646956804890723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049347 (A135481 n).toNat * A064989 (n + 1)

end

end A290099.P13102646956804890723

namespace A290099

/-- `A049347(A135481(n))*A064989(n+1)` -/
def P13102646956804890723.Spec : Prop :=
  ∀ n, P13102646956804890723.a n = A290099 (n + 1)

end A290099

/-! ## A290099.P17427393177616474154

`A008836(A006519(n+1))*A064989(n+1)`
-/

namespace A290099.P17427393177616474154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008836 (A006519 (n + 1)).toNat * A064989 (n + 1)

end

end A290099.P17427393177616474154

namespace A290099

/-- `A008836(A006519(n+1))*A064989(n+1)` -/
def P17427393177616474154.Spec : Prop :=
  ∀ n, P17427393177616474154.a n = A290099 (n + 1)

end A290099

/-! ## A290099.P15778492228009271509

`A064989(n+1)/A008683(A001511(A001511(n+1)²))`
-/

namespace A290099.P15778492228009271509
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A064989 (n + 1) : ℚ) / (A008683 (A001511 (A001511 (n + 1) ^ 2).toNat).toNat : ℚ)

end

end A290099.P15778492228009271509

namespace A290099

/-- `A064989(n+1)/A008683(A001511(A001511(n+1)²))` -/
def P15778492228009271509.Spec : Prop :=
  ∀ n, P15778492228009271509.a n = (A290099 (n + 1) : ℚ)

end A290099

/-! ## A290099.P10245928756313823686

`A008836(n+1)*A064989(n+1)*A008836(A064989(n+1))`
-/

namespace A290099.P10245928756313823686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008836 (n + 1) * A064989 (n + 1) * A008836 (A064989 (n + 1)).toNat

end

end A290099.P10245928756313823686

namespace A290099

/-- `A008836(n+1)*A064989(n+1)*A008836(A064989(n+1))` -/
def P10245928756313823686.Spec : Prop :=
  ∀ n, P10245928756313823686.a n = A290099 (n + 1)

end A290099

/-! ## A290099.P8298932466020316742

`A242424(n+1)/(A105560(n+1)*A309873(n+1))`
-/

namespace A290099.P8298932466020316742
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A242424 (n + 1) : ℚ) / (A105560 (n + 1) * A309873 (n + 1) : ℚ)

end

end A290099.P8298932466020316742

namespace A290099

/-- `A242424(n+1)/(A105560(n+1)*A309873(n+1))` -/
def P8298932466020316742.Spec : Prop :=
  ∀ n, P8298932466020316742.a n = (A290099 (n + 1) : ℚ)

end A290099

