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
import Seq.B000.C033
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
import Seq.B000.C048
import Seq.B000.C051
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
import Seq.B001.C014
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
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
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
import Seq.Opaque.C018
import Seq.Opaque.C019
import Seq.Opaque.C021
import Seq.Opaque.C022
import Seq.Opaque.C023
import Seq.Opaque.C024
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A063400: Largest n-digit Carmichael numbers.

The programs for A063400, there is no canonical definition to state claims against.
-/

/-! ## A063400.P6963127441518138605

`A002997(A055553(3+n))`
-/

namespace A063400.P6963127441518138605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002997 (A055553 (3 + n)).toNat

end

end A063400.P6963127441518138605

/-!
# A063401: a(n) = a(n-1)*a(n-2)*a(n-3) with a(0)=1, a(1)=2, a(2)=2.

The programs for A063401, the canonical program `A063401.P17678042544295066128` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063401 has offset 0).

The definition of A063401 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)*a(n-2)*a(n-3)` (program `A063401.P17678042544295066128`, by `A063401.P17678042544295066128.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A063401.P17678042544295066128

`a(n-1)*a(n-2)*a(n-3)` with `a(0)=1, a(1)=2, a(2)=2`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A063401

/-- `a(n-1)*a(n-2)*a(n-3)` -/
def P17678042544295066128.Spec : Prop :=
  ∀ n, (P17678042544295066128.a n : ℤ) = A063401 n

theorem P17678042544295066128.correct : P17678042544295066128.Spec := by
  intro n
  simp only [A063401]

end A063401

/-! ## A063401.P18071218993372883949

`2^A000073(n+1)`
-/

namespace A063401.P18071218993372883949
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A000073 (n + 1) : ℤ)

end

end A063401.P18071218993372883949

namespace A063401

/-- `2^A000073(n+1)` -/
def P18071218993372883949.Spec : Prop :=
  ∀ n, P18071218993372883949.a n = (A063401 n : ℚ)

end A063401

/-! ## A063401.P17302825835511456143

`a(n-1)²/a(n-4)` with `a(0)=1, a(1)=2, a(2)=2, a(3)=4`
-/

namespace A063401.P17302825835511456143
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 2, 2, 4] fun n a =>
  a (n - 1) ^ 2 / a (n - 4)

end

end A063401.P17302825835511456143

namespace A063401

/-- `a(n-1)²/a(n-4)` -/
def P17302825835511456143.Spec : Prop :=
  ∀ n, P17302825835511456143.a n = (A063401 n : ℚ)

end A063401

/-! ## A063401.P15827988252140885622

`2^Δ[a(n-3)+a(n-2)+a(n-1)+1]` with `a(0)=0, a(1)=0, a(2)=1`
-/

namespace A063401.P15827988252140885622
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 1] fun n f1 =>
  f1 (n - 3) + (f1 (n - 2) + f1 (n - 1) + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((f1 (n + 1) : ℤ) - (f1 n : ℤ) : ℤ)

end

end A063401.P15827988252140885622

namespace A063401

/-- `2^Δ[a(n-3)+a(n-2)+a(n-1)+1]` -/
def P15827988252140885622.Spec : Prop :=
  ∀ n, P15827988252140885622.a n = (A063401 n : ℚ)

end A063401

/-! ## A063401.P7341601594014605822

`2^∑[A001590(n)]`
-/

namespace A063401.P7341601594014605822
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001590 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (∑ j ∈ Finset.range (n + 1), f1 j : ℤ)

end

end A063401.P7341601594014605822

namespace A063401

/-- `2^∑[A001590(n)]` -/
def P7341601594014605822.Spec : Prop :=
  ∀ n, P7341601594014605822.a n = (A063401 n : ℚ)

end A063401

/-!
# A063402: a(0)=0; a(1)=1; a(2)=2; a(n)= a(n-1) + a(n-2)*a(n-3).

The programs for A063402, the canonical program `A063402.P13626313927673439850` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063402 has offset 0).

The definition of A063402 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+a(n-2)*a(n-3)` (program `A063402.P13626313927673439850`, by `A063402.P13626313927673439850.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A063402.P13626313927673439850

`a(n-1)+a(n-2)*a(n-3)` with `a(0)=0, a(1)=1, a(2)=2`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A063402

/-- `a(n-1)+a(n-2)*a(n-3)` -/
def P13626313927673439850.Spec : Prop :=
  ∀ n, (P13626313927673439850.a n : ℤ) = A063402 n

theorem P13626313927673439850.correct : P13626313927673439850.Spec := by
  intro n
  simp only [A063402]

end A063402

/-! ## A063402.P13738307625986915167

`a(n-1)-floor(-a(n-3))*a(n-2)` with `a(0)=0, a(1)=1, a(2)=2`

`floor` is left out, it is the identity on integers.
-/

namespace A063402.P13738307625986915167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 2] fun n a =>
  a (n - 1) - (-a (n - 3)) * a (n - 2)

end

end A063402.P13738307625986915167

namespace A063402

/-- `a(n-1)-floor(-a(n-3))*a(n-2)` -/
def P13738307625986915167.Spec : Prop :=
  ∀ n, P13738307625986915167.a n = A063402 n

end A063402

/-! ## A063402.P17607725237763967439

`a(n-1)+a(n-3)/a(n-2)^(-1)` with `a(0)=0, a(1)=1, a(2)=2`
-/

namespace A063402.P17607725237763967439
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0, 1, 2] fun n a =>
  a (n - 1) + a (n - 3) / a (n - 2) ^ (-1 : ℤ)

end

end A063402.P17607725237763967439

namespace A063402

/-- `a(n-1)+a(n-3)/a(n-2)^(-1)` -/
def P17607725237763967439.Spec : Prop :=
  ∀ n, P17607725237763967439.a n = (A063402 n : ℚ)

end A063402

/-! ## A063402.P13799511184955032905

`a(n-3)*a(n-2)+a(A023443(n))` with `a(0)=0, a(1)=1, a(2)=2`
-/

namespace A063402.P13799511184955032905
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 2] fun n a =>
  a (n - 3) * a (n - 2) + a (A023443 n).toNat

end

end A063402.P13799511184955032905

namespace A063402

/-- `a(n-3)*a(n-2)+a(A023443(n))` -/
def P13799511184955032905.Spec : Prop :=
  ∀ n, (P13799511184955032905.a n : ℤ) = A063402 n

end A063402

/-!
# A063404: a(0)=1; a(1)=1; a(2)=1; a(n) = a(n-1) + (1 + a(n-2))*(1 + a(n-3)).

The programs for A063404, the canonical program `A063404.P11346250842822155209` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063404 has offset 0).

The definition of A063404 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+(1+a(n-2))*(1+a(n-3))` (program `A063404.P11346250842822155209`, by `A063404.P11346250842822155209.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A063404.P11346250842822155209

`a(n-1)+(1+a(n-2))*(1+a(n-3))` with `a(0)=1, a(1)=1, a(2)=1`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A063404

/-- `a(n-1)+(1+a(n-2))*(1+a(n-3))` -/
def P11346250842822155209.Spec : Prop :=
  ∀ n, (P11346250842822155209.a n : ℤ) = A063404 n

theorem P11346250842822155209.correct : P11346250842822155209.Spec := by
  intro n
  simp only [A063404]

end A063404

/-!
# A063405: T(n,m) for positive n,m is the first integer we get when iterating f starting with f(n/m), where function f on rationals is defined as f(p/q)=abs(p-q)/NextOddCollatz(p)(we assume p,q coprime), where NextOddCollatz(p) is the next odd number that is found in the Collatz trajectory of p. When no integer is reached by iteration, T(n,m)=0.

The programs for A063405, there is no canonical definition to state claims against.
-/

/-! ## A063405.P8834317827865997276

`A296354(n)%A050815(A146908(n+1))`
-/

namespace A063405.P8834317827865997276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A296354 n) (A050815 (A146908 (n + 1)).toNat)

end

end A063405.P8834317827865997276

/-! ## A063405.P11137060526322674018

`A252736(A276921(n)+A055496(n+1))`
-/

namespace A063405.P11137060526322674018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252736 (A276921 n + A055496 (n + 1)).toNat

end

end A063405.P11137060526322674018

/-!
# A063406: Number of cyclic subgroups of order 3 of general affine group AGL(n,2).

The programs for A063406, there is no canonical definition to state claims against.
-/

/-! ## A063406.P17259896509942287159

`(A063386(n+1)-1)/2`
-/

namespace A063406.P17259896509942287159
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A063386 (n + 1) - 1 : ℚ) / 2

end

end A063406.P17259896509942287159

/-! ## A063406.P16171846906618827265

`floor(A063386(n+1)/2)`
-/

namespace A063406.P16171846906618827265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A063386 (n + 1) : ℚ) / 2⌋

end

end A063406.P16171846906618827265

/-! ## A063406.P2715326668651399486

`floor((A063392(n+1)-6*A063412(n+1))/2)`
-/

namespace A063406.P2715326668651399486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A063392 (n + 1) - 6 * A063412 (n + 1) : ℚ) / 2⌋

end

end A063406.P2715326668651399486

/-!
# A063407: Number of cyclic subgroups of order 4 of general affine group AGL(n,2).

The programs for A063407, there is no canonical definition to state claims against.
-/

/-! ## A063407.P18172906660935264975

`(A063387(n+1)-A063385(n+1))/2`
-/

namespace A063407.P18172906660935264975
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A063387 (n + 1) - A063385 (n + 1) : ℚ) / 2

end

end A063407.P18172906660935264975

/-!
# A063408: Number of cyclic subgroups of order 5 of general affine group AGL(n,2).

The programs for A063408, there is no canonical definition to state claims against.
-/

/-! ## A063408.P1271799886453515212

`(A063388(n+1)-1)/4`
-/

namespace A063408.P1271799886453515212
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A063388 (n + 1) - 1 : ℚ) / 4

end

end A063408.P1271799886453515212

/-! ## A063408.P17153546946650831175

`floor(A063388(n+1)/4)`
-/

namespace A063408.P17153546946650831175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A063388 (n + 1) : ℚ) / 4⌋

end

end A063408.P17153546946650831175

/-! ## A063408.P15558457491629884130

`round(A063388(A187829(n+1))/4)`
-/

namespace A063408.P15558457491629884130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A063388 (A187829 (n + 1)).toNat : ℚ) / 4)

end

end A063408.P15558457491629884130

/-!
# A063409: Number of cyclic subgroups of order 6 of general affine group AGL(n,2).

The programs for A063409, there is no canonical definition to state claims against.
-/

/-! ## A063409.P125859511464455970

`(A063389(n+1)-A063386(n+1)-A063385(n+1)+1)/2`
-/

namespace A063409.P125859511464455970
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A063389 (n + 1) - A063386 (n + 1) - A063385 (n + 1) + 1 : ℚ) / 2

end

end A063409.P125859511464455970

/-!
# A063410: Number of cyclic subgroups of order 7 of general affine group AGL(n,2).

The programs for A063410, there is no canonical definition to state claims against.
-/

/-! ## A063410.P15125593238246336960

`(A063390(n+1)-1)/6`
-/

namespace A063410.P15125593238246336960
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A063390 (n + 1) - 1 : ℚ) / 6

end

end A063410.P15125593238246336960

/-! ## A063410.P18369967786768186635

`floor(A063390(n+1)/6)`
-/

namespace A063410.P18369967786768186635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A063390 (n + 1) : ℚ) / 6⌋

end

end A063410.P18369967786768186635

/-! ## A063410.P4258878222358887830

`round(A000035(gcd(2, n)²+n)+A063390(n+1)/6)`
-/

namespace A063410.P4258878222358887830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A000035 (Nat.gcd 2 n ^ 2 + n) : ℚ) + (A063390 (n + 1) : ℚ) / 6)

end

end A063410.P4258878222358887830

/-! ## A063410.P3015772920583566662

`round(A185284(A007989(n))+A063390(n+1)/6)`
-/

namespace A063410.P3015772920583566662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A185284 (A007989 n).toNat : ℚ) + (A063390 (n + 1) : ℚ) / 6)

end

end A063410.P3015772920583566662

/-! ## A063410.P2911258120468835075

`round(A162518(A119788(n+1))+A063390(n+1)/6)`
-/

namespace A063410.P2911258120468835075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A162518 (A119788 (n + 1)).toNat : ℚ) + (A063390 (n + 1) : ℚ) / 6)

end

end A063410.P2911258120468835075

/-!
# A063411: Number of cyclic subgroups of order 8 of general affine group AGL(n,2).

The programs for A063411, there is no canonical definition to state claims against.
-/

/-! ## A063411.P18430038999118458745

`(A063391(n+1)-A063387(n+1))/4`
-/

namespace A063411.P18430038999118458745
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A063391 (n + 1) - A063387 (n + 1) : ℚ) / 4

end

end A063411.P18430038999118458745

/-!
# A063412: Number of cyclic subgroups of order 9 of general affine group AGL(n,2).

The programs for A063412, there is no canonical definition to state claims against.
-/

/-! ## A063412.P18383517747456138161

`(A063392(n+1)-A063386(n+1))/6`
-/

namespace A063412.P18383517747456138161
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A063392 (n + 1) - A063386 (n + 1) : ℚ) / 6

end

end A063412.P18383517747456138161

/-!
# A063413: Number of cyclic subgroups of order 10 of general affine group AGL(n,2).

The programs for A063413, there is no canonical definition to state claims against.
-/

/-! ## A063413.P10745517016076420214

`(A063393(n+1)-A063388(n+1)-A063385(n+1)+1)/4`
-/

namespace A063413.P10745517016076420214
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A063393 (n + 1) - A063388 (n + 1) - A063385 (n + 1) + 1 : ℚ) / 4

end

end A063413.P10745517016076420214

/-! ## A063413.P13368907034678033977

`(A063388(n+1)-1)/4*A243148(A050351(n))`
-/

namespace A063413.P13368907034678033977
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A063388 (n + 1) - 1 : ℚ) / 4 * (A243148 (A050351 n).toNat : ℚ)

end

end A063413.P13368907034678033977

/-!
# A063414: Number of digits in prime(n)! (A039716).

The programs for A063414, there is no canonical definition to state claims against.
-/

/-! ## A063414.P9777656922257236183

`A034886(Δ[A007504(n)])`
-/

namespace A063414.P9777656922257236183
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034886 (f1 (n + 1) - f1 n).toNat

end

end A063414.P9777656922257236183

/-!
# A063415: Triangle of coefficients of di-Boustrophedon transform (see A063179) read by rows: Let the original sequence be (U0,U1,...) and the transformed sequence (V0,V2,...), then Vn is a linear combination of U0,...,Un. T(n,m) is the coefficient that goes with Um to get Vn.

The programs for A063415, there is no canonical definition to state claims against.
-/

/-! ## A063415.P2209328463799511332

`A260999(A154829(n))`
-/

namespace A063415.P2209328463799511332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260999 (A154829 n).toNat

end

end A063415.P2209328463799511332

/-! ## A063415.P6376501613096654313

`A120835(ceil(sqrt(A290319(n))))`
-/

namespace A063415.P6376501613096654313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120835 ⌈Real.sqrt (A290319 n : ℝ)⌉.toNat

end

end A063415.P6376501613096654313

/-!
# A063416: Multiples of 7 whose sum of digits is equal to 7.

The programs for A063416, there is no canonical definition to state claims against.
-/

/-! ## A063416.P16936759960266809021

`7*A088409(n+1)`
-/

namespace A063416.P16936759960266809021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  7 * A088409 (n + 1)

end

end A063416.P16936759960266809021

/-! ## A063416.P2043007446369738871

`∩[A052221(n+1), A062713(n+1)]`
-/

namespace A063416.P2043007446369738871
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052221 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062713 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A063416.P2043007446369738871

/-! ## A063416.P14229202037856859741

`∩[A052221(n+1), A216994(n+1)]`
-/

namespace A063416.P14229202037856859741
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052221 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216994 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A063416.P14229202037856859741

/-! ## A063416.P16507124925307266769

`∩[A062713(n+1), A216994(n+1)]`
-/

namespace A063416.P16507124925307266769
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062713 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216994 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A063416.P16507124925307266769

/-! ## A063416.P15090139811750122160

`∩[A052221(n+1), A085370(n+1)]`
-/

namespace A063416.P15090139811750122160
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052221 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085370 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A063416.P15090139811750122160

/-! ## A063416.P13625289586468373679

`∩[A052222(n+1)-1, A085370(n+1)]`
-/

namespace A063416.P13625289586468373679
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052222 (n + 1) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085370 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A063416.P13625289586468373679

/-! ## A063416.P4256417076823026884

`∩[A052221(n+1), A061823(n+1)]`
-/

namespace A063416.P4256417076823026884
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052221 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061823 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A063416.P4256417076823026884

/-! ## A063416.P778911203571163277

`∩[A062713(n+1), A217009(n+1)]`
-/

namespace A063416.P778911203571163277
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062713 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217009 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A063416.P778911203571163277

/-! ## A063416.P13792187741324520776

`∩[A052221(n+1), A139607(n)]`
-/

namespace A063416.P13792187741324520776
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052221 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139607 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A063416.P13792187741324520776

/-! ## A063416.P6305186359633816296

`∩[A052221(n+1), A285829(n+1)]`
-/

namespace A063416.P6305186359633816296
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052221 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285829 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A063416.P6305186359633816296

/-!
# A063417: Ninth column (k=8) of septinomial array A063265.

The programs for A063417, the canonical program `A063417.P10050316708152496824` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063417 has offset 0).

The definition of A063417 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A063417.P10050316708152496824

`ogf((5-9x+5x^2+5x^3-9x^4+5x^5-x^6)/(1-9x+36x^2-84x^3+126x^4-126x^5+84x^6-36x^7+9x^8-x^9))`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A063417

/-- `ogf((5-9x+5x^2+5x^3-9x^4+5x^5-x^6)/(1-9x+36x^2-84x^3+126x^4-126x^5+84x^6-36x^7+9x^8-x^9))` -/
def P10050316708152496824.Spec : Prop :=
  ∀ n, P10050316708152496824.a n = A063417 n

theorem P10050316708152496824.correct : P10050316708152496824.Spec := by
  intro n
  simp only [A063417]

end A063417

/-! ## A063417.P10160159957997708122

`∑[∑[C(7+n, 6)-2]]`
-/

namespace A063417.P10160159957997708122
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (7 + n) 6 : ℤ) - 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063417.P10160159957997708122

namespace A063417

/-- `∑[∑[C(7+n, 6)-2]]` -/
def P10160159957997708122.Spec : Prop :=
  ∀ n, P10160159957997708122.a n = A063417 n

end A063417

/-! ## A063417.P7430183789709922069

`C(n+9, 8)-(n+2)²`
-/

namespace A063417.P7430183789709922069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (n + 9) 8 : ℤ) - ((n + 2) ^ 2 : ℤ)

end

end A063417.P7430183789709922069

namespace A063417

/-- `C(n+9, 8)-(n+2)²` -/
def P7430183789709922069.Spec : Prop :=
  ∀ n, P7430183789709922069.a n = A063417 n

end A063417

/-! ## A063417.P5113857663764034638

`∑[∑[A166810(1+n)]]`
-/

namespace A063417.P5113857663764034638
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166810 (1 + n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063417.P5113857663764034638

namespace A063417

/-- `∑[∑[A166810(1+n)]]` -/
def P5113857663764034638.Spec : Prop :=
  ∀ n, P5113857663764034638.a n = A063417 n

end A063417

/-! ## A063417.P5810411280548086367

`∑[A062990(n)+∑[n]]`
-/

namespace A063417.P5810411280548086367
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062990 n + ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063417.P5810411280548086367

namespace A063417

/-- `∑[A062990(n)+∑[n]]` -/
def P5810411280548086367.Spec : Prop :=
  ∀ n, P5810411280548086367.a n = A063417 n

end A063417

/-! ## A063417.P11108528227347722624

`∑[A063267(n)-(n+1)]`
-/

namespace A063417.P11108528227347722624
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063267 n - (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063417.P11108528227347722624

namespace A063417

/-- `∑[A063267(n)-(n+1)]` -/
def P11108528227347722624.Spec : Prop :=
  ∀ n, P11108528227347722624.a n = A063417 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11108528227347722624.correct : P11108528227347722624.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A063417, Nat.add_sub_cancel, A063417.P11108528227347722624.f1, A063417.P11108528227347722624.a, A063417.P10050316708152496824.a, A063267, A063267.P2132716338067731552.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 9 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [5, -9, 5, 5, -9, 5, -1] [1, -9, 36, -84, 126, -126, 84, -36, 9, -1] [1] [1, -9, 36, -84, 126, -126, 84, -36, 9, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [6, -15, 20, -15, 6, -1] [1, -8, 28, -56, 70, -56, 28, -8, 1] [1] [1, -8, 28, -56, 70, -56, 28, -8, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A063417

/-! ## A063417.P3459885742067700148

`∑[A063262(n)+(n+1)²]`
-/

namespace A063417.P3459885742067700148
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063262 n + ((n + 1) ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063417.P3459885742067700148

namespace A063417

/-- `∑[A063262(n)+(n+1)²]` -/
def P3459885742067700148.Spec : Prop :=
  ∀ n, P3459885742067700148.a n = A063417 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3459885742067700148.correct : P3459885742067700148.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A063417, Nat.add_sub_cancel, A063417.P3459885742067700148.f1, A063417.P3459885742067700148.a, A063417.P10050316708152496824.a, A063262, A063262.P4003622536112169503.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 9 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [5, -9, 5, 5, -9, 5, -1] [1, -9, 36, -84, 126, -126, 84, -36, 9, -1] [1] [1, -9, 36, -84, 126, -126, 84, -36, 9, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [4, -5, 0, 5, -4, 1] [1, -8, 28, -56, 70, -56, 28, -8, 1] [1] [1, -8, 28, -56, 70, -56, 28, -8, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A063417

/-! ## A063417.P13882183577979854645

`∑[A166812(n+1)-Δ[n²]]`
-/

namespace A063417.P13882183577979854645
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166812 (n + 1) - ((f2 (n + 1) : ℤ) - (f2 n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063417.P13882183577979854645

namespace A063417

/-- `∑[A166812(n+1)-Δ[n²]]` -/
def P13882183577979854645.Spec : Prop :=
  ∀ n, P13882183577979854645.a n = A063417 n

end A063417

/-! ## A063417.P8905679101062927986

`A063262(n)+A000581(n+8)`
-/

namespace A063417.P8905679101062927986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063262 n + A000581 (n + 8)

end

end A063417.P8905679101062927986

namespace A063417

/-- `A063262(n)+A000581(n+8)` -/
def P8905679101062927986.Spec : Prop :=
  ∀ n, P8905679101062927986.a n = A063417 n

end A063417

/-! ## A063417.P11668458446315319112

`∑[∑[A124089(n+7)-1]]`
-/

namespace A063417.P11668458446315319112
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124089 (n + 7) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063417.P11668458446315319112

namespace A063417

/-- `∑[∑[A124089(n+7)-1]]` -/
def P11668458446315319112.Spec : Prop :=
  ∀ n, P11668458446315319112.a n = A063417 n

end A063417

/-! ## A063417.P2945750280301771661

`Δ[A035927(n)]-(n+2)²`
-/

namespace A063417.P2945750280301771661
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035927 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - ((n + 2) ^ 2 : ℤ)

end

end A063417.P2945750280301771661

namespace A063417

/-- `Δ[A035927(n)]-(n+2)²` -/
def P2945750280301771661.Spec : Prop :=
  ∀ n, P2945750280301771661.a n = A063417 n

end A063417

/-! ## A063417.P6847110617104375674

`∑[∑[A062989(n+1)+n]]`
-/

namespace A063417.P6847110617104375674
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062989 (n + 1) + (n : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063417.P6847110617104375674

namespace A063417

/-- `∑[∑[A062989(n+1)+n]]` -/
def P6847110617104375674.Spec : Prop :=
  ∀ n, P6847110617104375674.a n = A063417 n

end A063417

/-! ## A063417.P12006381885335631464

`A000581(n+9)-(n+2)²`
-/

namespace A063417.P12006381885335631464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000581 (n + 9) - ((n + 2) ^ 2 : ℤ)

end

end A063417.P12006381885335631464

namespace A063417

/-- `A000581(n+9)-(n+2)²` -/
def P12006381885335631464.Spec : Prop :=
  ∀ n, P12006381885335631464.a n = A063417 n

end A063417

/-! ## A063417.P5195587914384726804

`Δ[A000582(n+9)]-(n+2)²`
-/

namespace A063417.P5195587914384726804
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000582 (n + 9)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - ((n + 2) ^ 2 : ℤ)

end

end A063417.P5195587914384726804

namespace A063417

/-- `Δ[A000582(n+9)]-(n+2)²` -/
def P5195587914384726804.Spec : Prop :=
  ∀ n, P5195587914384726804.a n = A063417 n

end A063417

/-! ## A063417.P18203527077458896885

`∑[A000580(n+8)-(2*n+3)]`
-/

namespace A063417.P18203527077458896885
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000580 (n + 8) - (2 * n + 3 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063417.P18203527077458896885

namespace A063417

/-- `∑[A000580(n+8)-(2*n+3)]` -/
def P18203527077458896885.Spec : Prop :=
  ∀ n, P18203527077458896885.a n = A063417 n

end A063417

/-! ## A063417.P15789207587262148453

`A165618(n+1)-(n+1)*(n+3)`
-/

namespace A063417.P15789207587262148453
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165618 (n + 1) - ((n + 1) * (n + 3) : ℤ)

end

end A063417.P15789207587262148453

namespace A063417

/-- `A165618(n+1)-(n+1)*(n+3)` -/
def P15789207587262148453.Spec : Prop :=
  ∀ n, P15789207587262148453.a n = A063417 n

end A063417

/-!
# A063418: Tenth column (k=9) of septinomial array A063265.

The programs for A063418, the canonical program `A063418.P17253173608487360547` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063418 has offset 0).

The definition of A063418 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A063418.P17253173608487360547

`ogf((4-3x-10x^2+25x^3-24x^4+11x^5-2x^6)/(1-10x+45x^2-120x^3+210x^4-252x^5+210x^6-120x^7+45x^8-10x^9+x^10))`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A063418

/-- `ogf((4-3x-10x^2+25x^3-24x^4+11x^5-2x^6)/(1-10x+45x^2-120x^3+210x^4-252x^5+210x^6-120x^7+45x^8-10x^9+x^10))` -/
def P17253173608487360547.Spec : Prop :=
  ∀ n, P17253173608487360547.a n = A063418 n

theorem P17253173608487360547.correct : P17253173608487360547.Spec := by
  intro n
  simp only [A063418]

end A063418

/-! ## A063418.P3031915557263829765

`∑[A063417(n)-∑[n+1]]`
-/

namespace A063418.P3031915557263829765
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063417 n - ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063418.P3031915557263829765

namespace A063418

/-- `∑[A063417(n)-∑[n+1]]` -/
def P3031915557263829765.Spec : Prop :=
  ∀ n, P3031915557263829765.a n = A063418 n

end A063418

/-! ## A063418.P16149997082567197318

`A063263(n)+A000582(n+9)`
-/

namespace A063418.P16149997082567197318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063263 n + A000582 (n + 9)

end

end A063418.P16149997082567197318

namespace A063418

/-- `A063263(n)+A000582(n+9)` -/
def P16149997082567197318.Spec : Prop :=
  ∀ n, P16149997082567197318.a n = A063418 n

end A063418

/-! ## A063418.P4081352377144677892

`∑[∑[A063262(n)+A002378(n)]]`
-/

namespace A063418.P4081352377144677892
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063262 n + A002378 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063418.P4081352377144677892

namespace A063418

/-- `∑[∑[A063262(n)+A002378(n)]]` -/
def P4081352377144677892.Spec : Prop :=
  ∀ n, P4081352377144677892.a n = A063418 n

end A063418

/-! ## A063418.P11936968869140855175

`∑[∑[A062990(n)-A080956(n)]]`
-/

namespace A063418.P11936968869140855175
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062990 n - A080956 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063418.P11936968869140855175

namespace A063418

/-- `∑[∑[A062990(n)-A080956(n)]]` -/
def P11936968869140855175.Spec : Prop :=
  ∀ n, P11936968869140855175.a n = A063418 n

end A063418

/-! ## A063418.P12738419996148557763

`A063263(n)+∑[A000581(n+8)]`
-/

namespace A063418.P12738419996148557763
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000581 (n + 8)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063263 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063418.P12738419996148557763

namespace A063418

/-- `A063263(n)+∑[A000581(n+8)]` -/
def P12738419996148557763.Spec : Prop :=
  ∀ n, P12738419996148557763.a n = A063418 n

end A063418

/-! ## A063418.P2245977949580841584

`A063263(n)+∑[∑[A000580(n+7)]]`
-/

namespace A063418.P2245977949580841584
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000580 (n + 7)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063263 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063418.P2245977949580841584

namespace A063418

/-- `A063263(n)+∑[∑[A000580(n+7)]]` -/
def P2245977949580841584.Spec : Prop :=
  ∀ n, P2245977949580841584.a n = A063418 n

end A063418

/-! ## A063418.P5551698419444822064

`Δ[A001287(n)-A001296(n+1)]`
-/

namespace A063418.P5551698419444822064
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001287 (n + 10) - A001296 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A063418.P5551698419444822064

namespace A063418

/-- `Δ[A001287(n)-A001296(n+1)]` -/
def P5551698419444822064.Spec : Prop :=
  ∀ n, P5551698419444822064.a n = A063418 n

end A063418

/-! ## A063418.P5580562507415511228

`A000582(n+10)-Δ[A001296(n+1)]`
-/

namespace A063418.P5580562507415511228
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001296 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000582 (n + 10) - (f1 (n + 1) - f1 n)

end

end A063418.P5580562507415511228

namespace A063418

/-- `A000582(n+10)-Δ[A001296(n+1)]` -/
def P5580562507415511228.Spec : Prop :=
  ∀ n, P5580562507415511228.a n = A063418 n

end A063418

/-!
# A063419: Central sextinomial coefficients.

The programs for A063419, there is no canonical definition to state claims against.
-/

/-! ## A063419.P14744223175779926696

`A018901(2*n)`
-/

namespace A063419.P14744223175779926696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018901 (2 * n)

end

end A063419.P14744223175779926696

/-! ## A063419.P11812881707389827070

`record[A018901(A014681(n))]`
-/

namespace A063419.P11812881707389827070
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018901 (A014681 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A063419.P11812881707389827070

/-! ## A063419.P10354488105573615417

`record[A018901(A110090(n))]`
-/

namespace A063419.P10354488105573615417
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018901 (A110090 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A063419.P10354488105573615417

/-! ## A063419.P14895562968226920956

`record[A018901(Δ[A110660(n)])]`
-/

namespace A063419.P14895562968226920956
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110660 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018901 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A063419.P14895562968226920956

/-! ## A063419.P9396145022038227326

`record[A018901(n)/A033999(n)]`
-/

namespace A063419.P9396145022038227326
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A018901 n : ℚ) / (A033999 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A063419.P9396145022038227326

/-! ## A063419.P4601086575732568648

`record[A018901(n)/A018901(A001511(n+1))]`
-/

namespace A063419.P4601086575732568648
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A018901 n : ℚ) / (A018901 (A001511 (n + 1)).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A063419.P4601086575732568648

/-!
# A063424: a(1) = 10, a(n) = concatenation of two closest factors of a(n-1) whose product equals a(n-1) or if a(n-1) is a prime then the concatenation of 1 and a(n-1).

The programs for A063424, there is no canonical definition to state claims against.
-/

/-! ## A063424.P13070211605692028666

`record[A037276(a(floor(n/2)))]` with `a(0)=10, a(1)=1, a(2)=10`
-/

namespace A063424.P13070211605692028666
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [10, 1, 10] fun n f1 =>
  A037276 (f1 ⌊(n : ℚ) / 2⌋.toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A063424.P13070211605692028666

/-!
# A063425: Unattainable numbers: integers not expressible as k + product of nonzero digits of k (A063114).

The programs for A063425, the canonical program `A063425.P10763160283365763615` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063425 has offset 1).

The definition of A063425 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2071 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A063425.P5078232992515091239

`comp[A063114(n+1)-1]+1`
-/

namespace A063425.P5078232992515091239
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063114 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A063425.P5078232992515091239

namespace A063425

/-- `comp[A063114(n+1)-1]+1` -/
def P5078232992515091239.Spec : Prop :=
  ∀ n, (P5078232992515091239.a n : ℤ) = A063425 (n + 1)

end A063425

/-! ## A063425.P14025850443720045981

`comp[A051801(n+1)+n]+1`
-/

namespace A063425.P14025850443720045981
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051801 (n + 1) + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A063425.P14025850443720045981

namespace A063425

/-- `comp[A051801(n+1)+n]+1` -/
def P14025850443720045981.Spec : Prop :=
  ∀ n, (P14025850443720045981.a n : ℤ) = A063425 (n + 1)

end A063425

/-! ## A063425.P10763160283365763615

`A028310(comp[A051801(n)+n])`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A063425

/-- `A028310(comp[A051801(n)+n])` -/
def P10763160283365763615.Spec : Prop :=
  ∀ n, P10763160283365763615.a n = A063425 (n + 1)

theorem P10763160283365763615.correct : P10763160283365763615.Spec := by
  intro n
  simp only [A063425, Nat.add_sub_cancel]

end A063425

/-! ## A063425.P12140989358282076354

`lt[A096972(n+1), 1]+1`
-/

namespace A063425.P12140989358282076354
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096972 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A063425.P12140989358282076354

namespace A063425

/-- `lt[A096972(n+1), 1]+1` -/
def P12140989358282076354.Spec : Prop :=
  ∀ n, (P12140989358282076354.a n : ℤ) = A063425 (n + 1)

end A063425

/-!
# A063427: a(n) is the smallest positive integer k such that n*k/(n+k) is an integer.

The programs for A063427, there is no canonical definition to state claims against.
-/

/-! ## A063427.P14368172819363326935

`(n+2)*A063428(n+2)/(n+2-A063428(n+2))`
-/

namespace A063427.P14368172819363326935
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 2 : ℤ) * A063428 (n + 2) : ℚ) / ((n + 2 : ℤ) - A063428 (n + 2) : ℚ)

end

end A063427.P14368172819363326935

/-! ## A063427.P7724594070805025975

`A063718(n+2)-(2+n)`
-/

namespace A063427.P7724594070805025975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063718 (n + 2) - (2 + n : ℤ)

end

end A063427.P7724594070805025975

/-! ## A063427.P1018898137954901995

`A063648(2+n)-2*(n+2)`
-/

namespace A063427.P1018898137954901995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063648 (2 + n) - (2 * (n + 2) : ℤ)

end

end A063427.P1018898137954901995

/-! ## A063427.P16933177986595230798

`A082986(n+1)%A063718(n+2)`
-/

namespace A063427.P16933177986595230798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A082986 (n + 1)) (A063718 (n + 2))

end

end A063427.P16933177986595230798

/-! ## A063427.P4664282759921709378

`A179824(n+2)%A063718(n+2)`
-/

namespace A063427.P4664282759921709378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A179824 (n + 2)) (A063718 (n + 2))

end

end A063427.P4664282759921709378

/-! ## A063427.P16659360267836966564

`A218993(n+2)²*A219094(n+2)-(n+2)`
-/

namespace A063427.P16659360267836966564
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218993 (n + 2) ^ 2 * A219094 (n + 2) - (n + 2 : ℤ)

end

end A063427.P16659360267836966564

/-! ## A063427.P5060205886015170009

`A063428(n+2)+A063428(n+2)²/A063717(n+2)`
-/

namespace A063427.P5060205886015170009
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A063428 (n + 2) : ℚ) + (A063428 (n + 2) ^ 2 : ℚ) / (A063717 (n + 2) : ℚ)

end

end A063427.P5060205886015170009

/-! ## A063427.P17305132367396784940

`A127730(∑[A063647(n+1)]+2)`
-/

namespace A063427.P17305132367396784940
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063647 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127730 (∑ j ∈ Finset.range (n + 1), f1 j + 2).toNat

end

end A063427.P17305132367396784940

/-! ## A063427.P8777941368696995807

`record[A127730(n+2)]%A063718(n+2)`
-/

namespace A063427.P8777941368696995807
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127730 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) (A063718 (n + 2))

end

end A063427.P8777941368696995807

/-! ## A063427.P7160949631176776035

`A140271((n+2)²)-(n+2)`
-/

namespace A063427.P7160949631176776035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140271 ((n + 2) ^ 2) - (n + 2 : ℤ)

end

end A063427.P7160949631176776035

/-!
# A063428: a(n) is the smallest positive integer of the form n*k/(n+k).

The programs for A063428, there is no canonical definition to state claims against.
-/

/-! ## A063428.P3408588493479367412

`2*(n+2)-A063649(n+2)`
-/

namespace A063428.P3408588493479367412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * (n + 2) : ℤ) - A063649 (n + 2)

end

end A063428.P3408588493479367412

/-! ## A063428.P1285190681961538141

`(n+2)*A063427(n+2)/(n+2+A063427(n+2))`
-/

namespace A063428.P1285190681961538141
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 2 : ℤ) * A063427 (n + 2) : ℚ) / ((n + 2 : ℤ) + A063427 (n + 2) : ℚ)

end

end A063428.P1285190681961538141

/-! ## A063428.P4320997841706012144

`2-A063717(n+2)+n`
-/

namespace A063428.P4320997841706012144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A063717 (n + 2) + (n : ℤ)

end

end A063428.P4320997841706012144

/-! ## A063428.P6186356596996714018

`n+2-(n+2)²/A063718(n+2)`
-/

namespace A063428.P6186356596996714018
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℚ) - ((n + 2) ^ 2 : ℚ) / (A063718 (n + 2) : ℚ)

end

end A063428.P6186356596996714018

/-! ## A063428.P15155825906044477243

`A004277(n+2)%A063649(n+2)`
-/

namespace A063428.P15155825906044477243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A004277 (n + 2)) (A063649 (n + 2))

end

end A063428.P15155825906044477243

/-! ## A063428.P15144782978435473540

`A005843(n+2)%A063649(n+2)`
-/

namespace A063428.P15144782978435473540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A005843 (n + 2)) (A063649 (n + 2))

end

end A063428.P15144782978435473540

/-! ## A063428.P9765225603954575858

`A004275(n+3)%A063649(n+2)`
-/

namespace A063428.P9765225603954575858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A004275 (n + 3)) (A063649 (n + 2))

end

end A063428.P9765225603954575858

/-! ## A063428.P11395831760661755897

`A020705(2*n)%A063649(n+2)`
-/

namespace A063428.P11395831760661755897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A020705 (2 * n)) (A063649 (n + 2))

end

end A063428.P11395831760661755897

/-! ## A063428.P8183947439544823182

`A020705(n)-A063649(n+2)+n`
-/

namespace A063428.P8183947439544823182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020705 n - A063649 (n + 2) + (n : ℤ)

end

end A063428.P8183947439544823182

/-! ## A063428.P3070462943517937560

`Δ[A002378(n)]+2-A063649(n+2)`
-/

namespace A063428.P3070462943517937560
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002378 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + (2 - A063649 (n + 2))

end

end A063428.P3070462943517937560

/-! ## A063428.P666097880951140971

`Δ[A002378(n+1)]%A063649(n+2)`
-/

namespace A063428.P666097880951140971
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002378 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) (A063649 (n + 2))

end

end A063428.P666097880951140971

/-! ## A063428.P15566343819063755771

`A063648(n+2)-(A063649(n+2)+A063427(n+2))`
-/

namespace A063428.P15566343819063755771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063648 (n + 2) - (A063649 (n + 2) + A063427 (n + 2))

end

end A063428.P15566343819063755771

/-! ## A063428.P8068653161658464147

`A063718(n+2)%(A063717(n+2)+A063427(n+2))`
-/

namespace A063428.P8068653161658464147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A063718 (n + 2)) (A063717 (n + 2) + A063427 (n + 2))

end

end A063428.P8068653161658464147

/-! ## A063428.P14132454666469871704

`A191973(∑[A146564(n+1)+1]+1)`
-/

namespace A063428.P14132454666469871704
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146564 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191973 (∑ j ∈ Finset.range (n + 1), f1 j + 1).toNat

end

end A063428.P14132454666469871704

/-! ## A063428.P5610308935033457837

`A004736(A063717(n+2)+∑[n])`
-/

namespace A063428.P5610308935033457837
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004736 (A063717 (n + 2) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)).toNat

end

end A063428.P5610308935033457837

/-! ## A063428.P10936391749215523073

`A060794(A140651(n+2))`
-/

namespace A063428.P10936391749215523073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060794 (A140651 (n + 2)).toNat

end

end A063428.P10936391749215523073

/-!
# A063431: Square array read by antidiagonals of n written in base k (n,k>0).

The programs for A063431, there is no canonical definition to state claims against.
-/

/-! ## A063431.P2025178064006888557

`A181143(A285280(n+3))*A214676(n+1)`
-/

namespace A063431.P2025178064006888557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181143 (A285280 (n + 3)).toNat * A214676 (n + 1)

end

end A063431.P2025178064006888557

/-! ## A063431.P8518990248760676727

`or(A028590(A000045(2*(n+1))), A214676(n+1))`
-/

namespace A063431.P8518990248760676727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A028590 (A000045 (2 * (n + 1))).toNat) (A214676 (n + 1))

end

end A063431.P8518990248760676727

/-!
# A063432: Triangle read by rows in which k-th entry in row n is representation of n in base k, for 1 <= k <= n.

The programs for A063432, there is no canonical definition to state claims against.
-/

/-! ## A063432.P15170542286226966620

`A082492(∑[char[∑[n]]]²-n)`
-/

namespace A063432.P15170542286226966620
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082492 ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 - n)

end

end A063432.P15170542286226966620

/-!
# A063435: Number of 'Reverse and Add!' operations that have to be applied to the n-th term of A063434 in order to obtain a term in the trajectory of 10577.

The programs for A063435, there is no canonical definition to state claims against.
-/

/-! ## A063435.P18145710640521351605

`A055642(C(n, A395506(n+1)))`
-/

namespace A063435.P18145710640521351605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 (Nat.choose n (A395506 (n + 1)).toNat)

end

end A063435.P18145710640521351605

/-! ## A063435.P4728780097043429027

`A145460(floor(A000720(n+1)/A380891(n+3)))`
-/

namespace A063435.P4728780097043429027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145460 ⌊(A000720 (n + 1) : ℚ) / (A380891 (n + 3) : ℚ)⌋.toNat

end

end A063435.P4728780097043429027

/-! ## A063435.P15971006649572393920

`∏{e}[A096852(A032742(1+n)), #]`
-/

namespace A063435.P15971006649572393920
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096852 (A032742 (1 + n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A063435.P15971006649572393920

/-! ## A063435.P4758744883809311724

`A112706(C(floor(n/2), A360655(n+2)))`
-/

namespace A063435.P4758744883809311724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112706 (Nat.choose ⌊(n : ℚ) / 2⌋.toNat (A360655 (n + 2)).toNat)

end

end A063435.P4758744883809311724

/-! ## A063435.P14383421139397276425

`gcd(char[2*n+47]+1, A088153(A224218(n+1)))`
-/

namespace A063435.P14383421139397276425
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 47

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (((if ∃ j, f1 j = n then 1 else 0) + 1 : ℕ) : ℤ) (A088153 (A224218 (n + 1)).toNat)

end

end A063435.P14383421139397276425

/-! ## A063435.P10949364145476173875

`A360702(C(A360692(n), A360655(n+2)))`
-/

namespace A063435.P10949364145476173875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360702 (Nat.choose (A360692 n).toNat (A360655 (n + 2)).toNat)

end

end A063435.P10949364145476173875

/-! ## A063435.P3683798108619710594

`A167964(n*A069859(n+3)+1)`
-/

namespace A063435.P3683798108619710594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167964 ((n : ℤ) * A069859 (n + 3) + 1).toNat

end

end A063435.P3683798108619710594

/-! ## A063435.P1823815555933043045

`A167964(n+1)^(2-A167964(A068398(n)+1))`
-/

namespace A063435.P1823815555933043045
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167964 (n + 1) : ℚ) ^ (2 - A167964 (A068398 n + 1).toNat : ℤ)

end

end A063435.P1823815555933043045

/-! ## A063435.P12680479692946769155

`A244227(A007310((n+2)²))`
-/

namespace A063435.P12680479692946769155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244227 (A007310 ((n + 2) ^ 2)).toNat

end

end A063435.P12680479692946769155

/-!
# A063436: Write 1, 2, 3, 4, ... counterclockwise in a hexagonal spiral around 0 starting left down, then a(n) is the sequence found by reading from 0 in the vertical upward direction.

The programs for A063436, the canonical program `A063436.P6856054806736193048` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063436 has offset 0).

The definition of A063436 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A063436.P6856054806736193048

`n*(12*n+3)`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A063436

/-- `n*(12*n+3)` -/
def P6856054806736193048.Spec : Prop :=
  ∀ n, (P6856054806736193048.a n : ℤ) = A063436 n

theorem P6856054806736193048.correct : P6856054806736193048.Spec := by
  intro n
  simp only [A063436]

end A063436

/-! ## A063436.P11436562566871536577

`ogf((15x+9x^2)/(1-3x+3x^2-x^3))`
-/

namespace A063436.P11436562566871536577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 15, 9] [1, -3, 3, -1] n

end

end A063436.P11436562566871536577

namespace A063436

/-- `ogf((15x+9x^2)/(1-3x+3x^2-x^3))` -/
def P11436562566871536577.Spec : Prop :=
  ∀ n, P11436562566871536577.a n = A063436 n

/-- Found by the tactic `generating_function`. -/
theorem P11436562566871536577.correct : P11436562566871536577.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A063436, Nat.add_sub_cancel, A063436.P11436562566871536577.a, A063436.P6856054806736193048.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A063436

/-! ## A063436.P13260928714464360792

`A272399(n+1)-A003154(n+1)`
-/

namespace A063436.P13260928714464360792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272399 (n + 1) - A003154 (n + 1)

end

end A063436.P13260928714464360792

namespace A063436

/-- `A272399(n+1)-A003154(n+1)` -/
def P13260928714464360792.Spec : Prop :=
  ∀ n, P13260928714464360792.a n = A063436 n

/-- Found by the tactic `unfold_references`. -/
theorem P13260928714464360792.correct : P13260928714464360792.Spec := by
  intro n
  simp only [A063436, Nat.add_sub_cancel, A063436.P13260928714464360792.a, A063436.P6856054806736193048.a, A003154, A003154.P12292724974289202885.a, A272399, A272399.P2318681285467334701.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A063436

/-! ## A063436.P9768884631194832596

`∑[24+a(n-1)]` with `a(0)=0, a(1)=15`
-/

namespace A063436.P9768884631194832596
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 15] fun n f1 =>
  24 + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063436.P9768884631194832596

namespace A063436

/-- `∑[24+a(n-1)]` -/
def P9768884631194832596.Spec : Prop :=
  ∀ n, (P9768884631194832596.a n : ℤ) = A063436 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9768884631194832596.correct : P9768884631194832596.Spec := by
  sequence_tactic Tactics.keepers_merged [A063436] [A063436.P9768884631194832596.f1, A063436.P9768884631194832596.a, A063436.P6856054806736193048.a] []

end A063436

/-! ## A063436.P12403572640541226303

`∑[ogf((15x+9x^2)/(1-2x+x^2))]`
-/

namespace A063436.P12403572640541226303
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 15, 9] [1, -2, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063436.P12403572640541226303

namespace A063436

/-- `∑[ogf((15x+9x^2)/(1-2x+x^2))]` -/
def P12403572640541226303.Spec : Prop :=
  ∀ n, P12403572640541226303.a n = A063436 n

/-- Found by the tactic `keepers_merged`. -/
theorem P12403572640541226303.correct : P12403572640541226303.Spec := by
  sequence_tactic Tactics.keepers_merged [A063436] [A063436.P12403572640541226303.f1, A063436.P12403572640541226303.a, A063436.P6856054806736193048.a] []

end A063436

/-! ## A063436.P6168465861511757784

`abs(3*n*Δ[C(2*n, 2)])`
-/

namespace A063436.P6168465861511757784
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 * n) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |3 * ((n : ℤ) * ((f1 (n + 1) : ℤ) - (f1 n : ℤ)))|

end

end A063436.P6168465861511757784

namespace A063436

/-- `abs(3*n*Δ[C(2*n, 2)])` -/
def P6168465861511757784.Spec : Prop :=
  ∀ n, P6168465861511757784.a n = A063436 n

end A063436

/-! ## A063436.P5504207444812166009

`3*(3-∑[a(n-1)-8])` with `a(0)=3`
-/

namespace A063436.P5504207444812166009
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [3] fun n f1 =>
  f1 (n - 1) - 8

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (3 - ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A063436.P5504207444812166009

namespace A063436

/-- `3*(3-∑[a(n-1)-8])` -/
def P5504207444812166009.Spec : Prop :=
  ∀ n, P5504207444812166009.a n = A063436 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5504207444812166009.correct : P5504207444812166009.Spec := by
  sequence_tactic Tactics.keepers_merged [A063436] [A063436.P5504207444812166009.f1, A063436.P5504207444812166009.a, A063436.P6856054806736193048.a] []

end A063436

/-! ## A063436.P6502682136896991479

`Δ[lcm(2, (n-1)*(2*n)²)]-n`
-/

namespace A063436.P6502682136896991479
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 2 (((n : ℤ) - 1) * ((2 * n) ^ 2 : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - (n : ℤ)

end

end A063436.P6502682136896991479

namespace A063436

/-- `Δ[lcm(2, (n-1)*(2*n)²)]-n` -/
def P6502682136896991479.Spec : Prop :=
  ∀ n, P6502682136896991479.a n = A063436 n

end A063436

/-! ## A063436.P14484734909574381570

`Δ[(n-1)*(2*n)²-C(n, 2)]`
-/

namespace A063436.P14484734909574381570
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) * ((2 * n) ^ 2 : ℤ) - (Nat.choose n 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A063436.P14484734909574381570

namespace A063436

/-- `Δ[(n-1)*(2*n)²-C(n, 2)]` -/
def P14484734909574381570.Spec : Prop :=
  ∀ n, P14484734909574381570.a n = A063436 n

/-- Found by the tactic `unfold_references`. -/
theorem P14484734909574381570.correct : P14484734909574381570.Spec := by
  intro n
  simp only [A063436, Nat.add_sub_cancel, A063436.P14484734909574381570.f1, A063436.P14484734909574381570.a, A063436.P6856054806736193048.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A063436

/-! ## A063436.P4353409219535437051

`Δ[(n-1)*(2*n)²]-gcd(n, 2*n)`
-/

namespace A063436.P4353409219535437051
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) * ((2 * n) ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - (Nat.gcd n (2 * n) : ℤ)

end

end A063436.P4353409219535437051

namespace A063436

/-- `Δ[(n-1)*(2*n)²]-gcd(n, 2*n)` -/
def P4353409219535437051.Spec : Prop :=
  ∀ n, P4353409219535437051.a n = A063436 n

/-- Found by the tactic `unfold_norm_num`. -/
theorem P4353409219535437051.correct : P4353409219535437051.Spec := by
  intro n
  simp only [A063436, Nat.add_sub_cancel, A063436.P4353409219535437051.f1, A063436.P4353409219535437051.a, A063436.P6856054806736193048.a, SequenceMachineLib.memo_apply]
  try norm_num [Nat.choose_two_right, Nat.factorial]
  try ring_nf

end A063436

/-! ## A063436.P9315811869739179388

`A244805(n+1)-1`
-/

namespace A063436.P9315811869739179388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244805 (n + 1) - 1

end

end A063436.P9315811869739179388

namespace A063436

/-- `A244805(n+1)-1` -/
def P9315811869739179388.Spec : Prop :=
  ∀ n, P9315811869739179388.a n = A063436 n

/-- Found by the tactic `unfold_references`. -/
theorem P9315811869739179388.correct : P9315811869739179388.Spec := by
  intro n
  simp only [A063436, Nat.add_sub_cancel, A063436.P9315811869739179388.a, A063436.P6856054806736193048.a, A244805, A244805.P654540247455590507.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A063436

/-! ## A063436.P6443339819249658777

`(A381424(n)-1)/2`
-/

namespace A063436.P6443339819249658777
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A381424 n - 1 : ℚ) / 2

end

end A063436.P6443339819249658777

namespace A063436

/-- `(A381424(n)-1)/2` -/
def P6443339819249658777.Spec : Prop :=
  ∀ n, P6443339819249658777.a n = (A063436 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P6443339819249658777.correct : P6443339819249658777.Spec := by
  intro n
  simp only [A063436, Nat.add_sub_cancel, A063436.P6443339819249658777.a, A063436.P6856054806736193048.a, A381424, A381424.P8520062412915218701.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A063436

/-! ## A063436.P1166835136783582648

`A068628(n+1)/4`
-/

namespace A063436.P1166835136783582648
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A068628 (n + 1) : ℚ) / 4

end

end A063436.P1166835136783582648

namespace A063436

/-- `A068628(n+1)/4` -/
def P1166835136783582648.Spec : Prop :=
  ∀ n, P1166835136783582648.a n = (A063436 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P1166835136783582648.correct : P1166835136783582648.Spec := by
  intro n
  simp only [A063436, Nat.add_sub_cancel, A063436.P1166835136783582648.a, A063436.P6856054806736193048.a, A068628, A068628.P15942527218144271604.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A063436

/-! ## A063436.P7634604191731261823

`3*A033585(n)/2`
-/

namespace A063436.P7634604191731261823
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 * A033585 n : ℚ) / 2

end

end A063436.P7634604191731261823

namespace A063436

/-- `3*A033585(n)/2` -/
def P7634604191731261823.Spec : Prop :=
  ∀ n, P7634604191731261823.a n = (A063436 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P7634604191731261823.correct : P7634604191731261823.Spec := by
  intro n
  simp only [A063436, Nat.add_sub_cancel, A063436.P7634604191731261823.a, A063436.P6856054806736193048.a, A033585, A033585.P9867637388797284521.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A063436

/-! ## A063436.P9700158296930944350

`A179741(n)+1-n`
-/

namespace A063436.P9700158296930944350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179741 n + (1 - (n : ℤ))

end

end A063436.P9700158296930944350

namespace A063436

/-- `A179741(n)+1-n` -/
def P9700158296930944350.Spec : Prop :=
  ∀ n, P9700158296930944350.a n = A063436 n

/-- Found by the tactic `unfold_references`. -/
theorem P9700158296930944350.correct : P9700158296930944350.Spec := by
  intro n
  simp only [A063436, Nat.add_sub_cancel, A063436.P9700158296930944350.a, A063436.P6856054806736193048.a, A179741, A179741.P3894650603299352832.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A063436

/-! ## A063436.P12823260927897141507

`A194454(n)-1+n`
-/

namespace A063436.P12823260927897141507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194454 n - 1 + (n : ℤ)

end

end A063436.P12823260927897141507

namespace A063436

/-- `A194454(n)-1+n` -/
def P12823260927897141507.Spec : Prop :=
  ∀ n, P12823260927897141507.a n = A063436 n

/-- Found by the tactic `unfold_references`. -/
theorem P12823260927897141507.correct : P12823260927897141507.Spec := by
  intro n
  simp only [A063436, Nat.add_sub_cancel, A063436.P12823260927897141507.a, A063436.P6856054806736193048.a, A194454, A194454.P11085170661089486753.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A063436

/-! ## A063436.P6318122817043374031

`A381390(n)-(n+1)`
-/

namespace A063436.P6318122817043374031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381390 n - (n + 1 : ℤ)

end

end A063436.P6318122817043374031

namespace A063436

/-- `A381390(n)-(n+1)` -/
def P6318122817043374031.Spec : Prop :=
  ∀ n, P6318122817043374031.a n = A063436 n

/-- Found by the tactic `unfold_references`. -/
theorem P6318122817043374031.correct : P6318122817043374031.Spec := by
  intro n
  simp only [A063436, Nat.add_sub_cancel, A063436.P6318122817043374031.a, A063436.P6856054806736193048.a, A381390, A381390.P5706993922574982670.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A063436

/-! ## A063436.P2291590175688731326

`2*A049453(n)+n`
-/

namespace A063436.P2291590175688731326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A049453 n + (n : ℤ)

end

end A063436.P2291590175688731326

namespace A063436

/-- `2*A049453(n)+n` -/
def P2291590175688731326.Spec : Prop :=
  ∀ n, P2291590175688731326.a n = A063436 n

/-- Found by the tactic `unfold_references`. -/
theorem P2291590175688731326.correct : P2291590175688731326.Spec := by
  intro n
  simp only [A063436, Nat.add_sub_cancel, A063436.P2291590175688731326.a, A063436.P6856054806736193048.a, A049453, A049453.P17699736680454431626.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A063436

/-! ## A063436.P5442488316651961576

`A396289(n)+2*n`
-/

namespace A063436.P5442488316651961576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396289 n + (2 * n : ℤ)

end

end A063436.P5442488316651961576

namespace A063436

/-- `A396289(n)+2*n` -/
def P5442488316651961576.Spec : Prop :=
  ∀ n, P5442488316651961576.a n = A063436 n

/-- Found by the tactic `unfold_references`. -/
theorem P5442488316651961576.correct : P5442488316651961576.Spec := by
  intro n
  simp only [A063436, Nat.add_sub_cancel, A063436.P5442488316651961576.a, A063436.P6856054806736193048.a, A396289, A396289.P3873563288867245151.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A063436

/-! ## A063436.P773773847766015700

`2*A033580(n)-n`
-/

namespace A063436.P773773847766015700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A033580 n - (n : ℤ)

end

end A063436.P773773847766015700

namespace A063436

/-- `2*A033580(n)-n` -/
def P773773847766015700.Spec : Prop :=
  ∀ n, P773773847766015700.a n = A063436 n

/-- Found by the tactic `unfold_references`. -/
theorem P773773847766015700.correct : P773773847766015700.Spec := by
  intro n
  simp only [A063436, Nat.add_sub_cancel, A063436.P773773847766015700.a, A063436.P6856054806736193048.a, A033580, A033580.P10508890947649140634.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A063436

/-!
# A063438: a(n) = floor((n+1)*Pi) - floor(n*Pi).

The programs for A063438, the canonical program `A063438.P16780072889950511457` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063438 has offset 1).

The definition of A063438 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor((n+2)*π)-floor((n+1)*π)` (program `A063438.P16780072889950511457`, by `A063438.P16780072889950511457.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A063438.P16780072889950511457

`floor((n+2)*π)-floor((n+1)*π)`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A063438

/-- `floor((n+2)*π)-floor((n+1)*π)` -/
def P16780072889950511457.Spec : Prop :=
  ∀ n, P16780072889950511457.a n = A063438 (n + 1)

theorem P16780072889950511457.correct : P16780072889950511457.Spec := by
  intro n
  simp only [A063438, Nat.add_sub_cancel]

end A063438

/-!
# A063439: a(n) = phi(n)^phi(n).

The programs for A063439, the canonical program `A063439.P4897053312309804090` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063439 has offset 1).

The definition of A063439 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A063439.anchor (n : ℕ) : (A063439 (n + 1) : ℚ) = (A000010 (n + 1) : ℚ) ^ (A000010 (n + 1) : ℤ)` in `Proof.A063.A063439`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A063439.P4897053312309804090

`A000010(n+1)^A000010(n+1)`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A063439

/-- `A000010(n+1)^A000010(n+1)` -/
def P4897053312309804090.Spec : Prop :=
  ∀ n, P4897053312309804090.a n = (A063439 (n + 1) : ℚ)

end A063439

/-! ## A063439.P11998048332425107342

`((n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1])^((n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1])`
-/

namespace A063439.P11998048332425107342
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f2 n), ((p : ℤ) - 1) : ℤ) : ℚ) : ℝ) ^ ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f3 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f4 n), ((p : ℤ) - 1) : ℤ) : ℚ) : ℝ)

end

end A063439.P11998048332425107342

namespace A063439

/-- `((n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1])^((n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1])` -/
def P11998048332425107342.Spec : Prop :=
  ∀ n, P11998048332425107342.a n = (A063439 (n + 1) : ℝ)

end A063439

/-! ## A063439.P10484981623773299137

`A000312(n+1-∑{#}[n, 1-floor(1/gcd(n+1, #))])`
-/

namespace A063439.P10484981623773299137
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000312 ((n + 1 : ℤ) - ∑ k ∈ Finset.range (f1 n + 1), (1 - ⌊1 / (Nat.gcd (n + 1) k : ℚ)⌋)).toNat

end

end A063439.P10484981623773299137

namespace A063439

/-- `A000312(n+1-∑{#}[n, 1-floor(1/gcd(n+1, #))])` -/
def P10484981623773299137.Spec : Prop :=
  ∀ n, P10484981623773299137.a n = A063439 (n + 1)

end A063439

/-! ## A063439.P5989928760671702467

`A057075(∑{#}[(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1], #])`
-/

namespace A063439.P5989928760671702467
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f2 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f3 n), ((p : ℤ) - 1) : ℤ) : ℚ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057075 (∑ k ∈ Finset.range (SequenceMachineLib.roundAway (f1 n) + 1).toNat, k)

end

end A063439.P5989928760671702467

namespace A063439

/-- `A057075(∑{#}[(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1], #])` -/
def P5989928760671702467.Spec : Prop :=
  ∀ n, P5989928760671702467.a n = A063439 (n + 1)

end A063439

/-! ## A063439.P5569275845331121356

`((n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1])^Δ[A002088(n)]`
-/

namespace A063439.P5569275845331121356
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002088 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f2 n), ((p : ℤ) - 1) : ℤ) : ℚ)) ^ (f3 (n + 1) - f3 n : ℤ)

end

end A063439.P5569275845331121356

namespace A063439

/-- `((n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1])^Δ[A002088(n)]` -/
def P5569275845331121356.Spec : Prop :=
  ∀ n, P5569275845331121356.a n = (A063439 (n + 1) : ℚ)

end A063439

/-! ## A063439.P4044110819242087280

`((n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1])^Δ[A005728(n)]`
-/

namespace A063439.P4044110819242087280
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005728 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f2 n), ((p : ℤ) - 1) : ℤ) : ℚ)) ^ (f3 (n + 1) - f3 n : ℤ)

end

end A063439.P4044110819242087280

namespace A063439

/-- `((n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1])^Δ[A005728(n)]` -/
def P4044110819242087280.Spec : Prop :=
  ∀ n, P4044110819242087280.a n = (A063439 (n + 1) : ℚ)

end A063439

/-! ## A063439.P8191069683215771694

`((n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1])^A000010(n+1)`
-/

namespace A063439.P8191069683215771694
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f2 n), ((p : ℤ) - 1) : ℤ) : ℚ)) ^ (A000010 (n + 1) : ℤ)

end

end A063439.P8191069683215771694

namespace A063439

/-- `((n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1])^A000010(n+1)` -/
def P8191069683215771694.Spec : Prop :=
  ∀ n, P8191069683215771694.a n = (A063439 (n + 1) : ℚ)

end A063439

/-! ## A063439.P4528835604095265315

`((n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1])^A349137(Δ[n²])`
-/

namespace A063439.P4528835604095265315
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f2 n), ((p : ℤ) - 1) : ℤ) : ℚ)) ^ (A349137 ((f3 (n + 1) : ℤ) - (f3 n : ℤ)).toNat : ℤ)

end

end A063439.P4528835604095265315

namespace A063439

/-- `((n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1])^A349137(Δ[n²])` -/
def P4528835604095265315.Spec : Prop :=
  ∀ n, P4528835604095265315.a n = (A063439 (n + 1) : ℚ)

end A063439

/-! ## A063439.P13732445605564849156

`((n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1])^(A109606(n+1)+1)`
-/

namespace A063439.P13732445605564849156
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f2 n), ((p : ℤ) - 1) : ℤ) : ℚ)) ^ (A109606 (n + 1) + 1 : ℤ)

end

end A063439.P13732445605564849156

namespace A063439

/-- `((n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1])^(A109606(n+1)+1)` -/
def P13732445605564849156.Spec : Prop :=
  ∀ n, P13732445605564849156.a n = (A063439 (n + 1) : ℚ)

end A063439

/-! ## A063439.P13896480981635683435

`A112953(A048848(n+1))`
-/

namespace A063439.P13896480981635683435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112953 (A048848 (n + 1)).toNat

end

end A063439.P13896480981635683435

namespace A063439

/-- `A112953(A048848(n+1))` -/
def P13896480981635683435.Spec : Prop :=
  ∀ n, P13896480981635683435.a n = A063439 (n + 1)

end A063439

/-!
# A063440: Number of divisors of n-th triangular number.

The programs for A063440, the canonical program `A063440.P18217187952549154344` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063440 has offset 1).

The definition of A063440 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A063440.P18217187952549154344

`A000005((n+1)*(n+2)/2)`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A063440

/-- `A000005((n+1)*(n+2)/2)` -/
def P18217187952549154344.Spec : Prop :=
  ∀ n, P18217187952549154344.a n = A063440 (n + 1)

theorem P18217187952549154344.correct : P18217187952549154344.Spec := by
  intro n
  simp only [A063440, Nat.add_sub_cancel]

end A063440

/-! ## A063440.P13085685242511734947

`A133950(n+1)+A133949(n+1)`
-/

namespace A063440.P13085685242511734947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133950 (n + 1) + A133949 (n + 1)

end

end A063440.P13085685242511734947

namespace A063440

/-- `A133950(n+1)+A133949(n+1)` -/
def P13085685242511734947.Spec : Prop :=
  ∀ n, P13085685242511734947.a n = A063440 (n + 1)

end A063440

/-! ## A063440.P2914289714026151303

`A320111(n+1)*A320111(n+2)`
-/

namespace A063440.P2914289714026151303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320111 (n + 1) * A320111 (n + 2)

end

end A063440.P2914289714026151303

namespace A063440

/-- `A320111(n+1)*A320111(n+2)` -/
def P2914289714026151303.Spec : Prop :=
  ∀ n, P2914289714026151303.a n = A063440 (n + 1)

end A063440

/-! ## A063440.P17355650829570711981

`∏{e}[∑[1+n], #+1]`
-/

namespace A063440.P17355650829570711981
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1)

end

end A063440.P17355650829570711981

namespace A063440

/-- `∏{e}[∑[1+n], #+1]` -/
def P17355650829570711981.Spec : Prop :=
  ∀ n, (P17355650829570711981.a n : ℤ) = A063440 (n + 1)

end A063440

/-! ## A063440.P7364221482684062451

`∑{d}[∑[n+1], ceil(acot(#))]`
-/

namespace A063440.P7364221482684062451
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), ⌈SequenceMachineLib.acot (d : ℝ)⌉

end

end A063440.P7364221482684062451

namespace A063440

/-- `∑{d}[∑[n+1], ceil(acot(#))]` -/
def P7364221482684062451.Spec : Prop :=
  ∀ n, P7364221482684062451.a n = A063440 (n + 1)

end A063440

/-! ## A063440.P7574681493599531632

`∑{d}[C(n+2, 2), C(#, #)]`
-/

namespace A063440.P7574681493599531632
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 2) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), Nat.choose d d

end

end A063440.P7574681493599531632

namespace A063440

/-- `∑{d}[C(n+2, 2), C(#, #)]` -/
def P7574681493599531632.Spec : Prop :=
  ∀ n, (P7574681493599531632.a n : ℤ) = A063440 (n + 1)

end A063440

/-! ## A063440.P4833610307095201492

`∑{d}[∑[n+1], ceil(1/#)]`
-/

namespace A063440.P4833610307095201492
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), ⌈1 / (d : ℚ)⌉

end

end A063440.P4833610307095201492

namespace A063440

/-- `∑{d}[∑[n+1], ceil(1/#)]` -/
def P4833610307095201492.Spec : Prop :=
  ∀ n, P4833610307095201492.a n = A063440 (n + 1)

end A063440

/-! ## A063440.P2982241189642248239

`2^∑{e}[∑[n+1], log2(#+1)]`
-/

namespace A063440.P2982241189642248239
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (2 : ℝ) ^ (∑ p ∈ Nat.primeFactors (f1 n), Real.logb 2 (Nat.factorization (f1 n) p + 1 : ℝ))

end

end A063440.P2982241189642248239

namespace A063440

/-- `2^∑{e}[∑[n+1], log2(#+1)]` -/
def P2982241189642248239.Spec : Prop :=
  ∀ n, P2982241189642248239.a n = (A063440 (n + 1) : ℝ)

end A063440

/-! ## A063440.P1322705114120385043

`round(sqrt(∏{e}[C(n+2, 2), #+1]²+1))`
-/

namespace A063440.P1322705114120385043
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 2) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (((∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1)) ^ 2 + 1 : ℕ) : ℝ))

end

end A063440.P1322705114120385043

namespace A063440

/-- `round(sqrt(∏{e}[C(n+2, 2), #+1]²+1))` -/
def P1322705114120385043.Spec : Prop :=
  ∀ n, P1322705114120385043.a n = A063440 (n + 1)

end A063440

/-! ## A063440.P1527318491971812247

`∏{e}[C(n+2, 2), #+1]%(2*n+3)`
-/

namespace A063440.P1527318491971812247
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 2) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1)) % (2 * n + 3)

end

end A063440.P1527318491971812247

namespace A063440

/-- `∏{e}[C(n+2, 2), #+1]%(2*n+3)` -/
def P1527318491971812247.Spec : Prop :=
  ∀ n, (P1527318491971812247.a n : ℤ) = A063440 (n + 1)

end A063440

/-! ## A063440.P16685234839542516444

`A069799(A069799(∏{e}[C(n+2, 2), #+1]))`
-/

namespace A063440.P16685234839542516444
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 2) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069799 (A069799 (∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1))).toNat

end

end A063440.P16685234839542516444

namespace A063440

/-- `A069799(A069799(∏{e}[C(n+2, 2), #+1]))` -/
def P16685234839542516444.Spec : Prop :=
  ∀ n, P16685234839542516444.a n = A063440 (n + 1)

end A063440

/-! ## A063440.P2125848547404269773

`A000005(C(n+2, 2))`
-/

namespace A063440.P2125848547404269773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (Nat.choose (n + 2) 2)

end

end A063440.P2125848547404269773

namespace A063440

/-- `A000005(C(n+2, 2))` -/
def P2125848547404269773.Spec : Prop :=
  ∀ n, P2125848547404269773.a n = A063440 (n + 1)

end A063440

/-! ## A063440.P10446119600877960403

`2-A378216(∑[n+1])`
-/

namespace A063440.P10446119600877960403
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A378216 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A063440.P10446119600877960403

namespace A063440

/-- `2-A378216(∑[n+1])` -/
def P10446119600877960403.Spec : Prop :=
  ∀ n, P10446119600877960403.a n = A063440 (n + 1)

end A063440

/-! ## A063440.P16323233059639991891

`A035149(A278253(n+1))`
-/

namespace A063440.P16323233059639991891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035149 (A278253 (n + 1)).toNat

end

end A063440.P16323233059639991891

namespace A063440

/-- `A035149(A278253(n+1))` -/
def P16323233059639991891.Spec : Prop :=
  ∀ n, P16323233059639991891.a n = A063440 (n + 1)

end A063440

/-! ## A063440.P16710324222871046722

`A320111(A257942(n))`
-/

namespace A063440.P16710324222871046722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320111 (A257942 n).toNat

end

end A063440.P16710324222871046722

namespace A063440

/-- `A320111(A257942(n))` -/
def P16710324222871046722.Spec : Prop :=
  ∀ n, P16710324222871046722.a n = A063440 (n + 1)

end A063440

/-! ## A063440.P3794616899807503716

`A320111(∑[2*(n+1)])`
-/

namespace A063440.P3794616899807503716
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320111 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A063440.P3794616899807503716

namespace A063440

/-- `A320111(∑[2*(n+1)])` -/
def P3794616899807503716.Spec : Prop :=
  ∀ n, P3794616899807503716.a n = A063440 (n + 1)

end A063440

/-! ## A063440.P3005902902684214530

`A338117((n+1)*(n+2))+1`
-/

namespace A063440.P3005902902684214530
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338117 ((n + 1) * (n + 2)) + 1

end

end A063440.P3005902902684214530

namespace A063440

/-- `A338117((n+1)*(n+2))+1` -/
def P3005902902684214530.Spec : Prop :=
  ∀ n, P3005902902684214530.a n = A063440 (n + 1)

end A063440

/-! ## A063440.P6737508126394861320

`A143235(A266725(n+1))`
-/

namespace A063440.P6737508126394861320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143235 (A266725 (n + 1)).toNat

end

end A063440.P6737508126394861320

namespace A063440

/-- `A143235(A266725(n+1))` -/
def P6737508126394861320.Spec : Prop :=
  ∀ n, P6737508126394861320.a n = A063440 (n + 1)

end A063440

/-! ## A063440.P10449878941346148940

`abs(A329484(∑[n+1]))`
-/

namespace A063440.P10449878941346148940
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A329484 (∑ j ∈ Finset.range (n + 1), f1 j)|

end

end A063440.P10449878941346148940

namespace A063440

/-- `abs(A329484(∑[n+1]))` -/
def P10449878941346148940.Spec : Prop :=
  ∀ n, P10449878941346148940.a n = A063440 (n + 1)

end A063440

/-! ## A063440.P3900543889992363666

`sqrt(A035116(∑[n+1]))`
-/

namespace A063440.P3900543889992363666
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A035116 (∑ j ∈ Finset.range (n + 1), f1 j) : ℝ)

end

end A063440.P3900543889992363666

namespace A063440

/-- `sqrt(A035116(∑[n+1]))` -/
def P3900543889992363666.Spec : Prop :=
  ∀ n, P3900543889992363666.a n = (A063440 (n + 1) : ℝ)

end A063440

/-!
# A063441: a(n) = sigma(n) * mu(n).

The programs for A063441, the canonical program `A063441.P8144974622723550703` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063441 has offset 1).

The definition of A063441 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000203(n+1)*A008683(n+1)` (program `A063441.P8144974622723550703`, by `A063441.P8144974622723550703.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A063441.P4976161504861554910

`∑{d}[n+1, #*A008683(n+1)]`
-/

namespace A063441.P4976161504861554910
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d : ℤ) * A008683 (n + 1)

end

end A063441.P4976161504861554910

namespace A063441

/-- `∑{d}[n+1, #*A008683(n+1)]` -/
def P4976161504861554910.Spec : Prop :=
  ∀ n, P4976161504861554910.a n = A063441 (n + 1)

end A063441

/-! ## A063441.P8144974622723550703

`A000203(n+1)*A008683(n+1)`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A063441

/-- `A000203(n+1)*A008683(n+1)` -/
def P8144974622723550703.Spec : Prop :=
  ∀ n, P8144974622723550703.a n = A063441 (n + 1)

theorem P8144974622723550703.correct : P8144974622723550703.Spec := by
  intro n
  simp only [A063441, Nat.add_sub_cancel]

end A063441

/-! ## A063441.P1274178768153399366

`A003959(n+1)*A008683(n+1)`
-/

namespace A063441.P1274178768153399366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003959 (n + 1) * A008683 (n + 1)

end

end A063441.P1274178768153399366

namespace A063441

/-- `A003959(n+1)*A008683(n+1)` -/
def P1274178768153399366.Spec : Prop :=
  ∀ n, P1274178768153399366.a n = A063441 (n + 1)

end A063441

/-! ## A063441.P2644821606825952943

`A048250(n+1)*A008683(n+1)`
-/

namespace A063441.P2644821606825952943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048250 (n + 1) * A008683 (n + 1)

end

end A063441.P2644821606825952943

namespace A063441

/-- `A048250(n+1)*A008683(n+1)` -/
def P2644821606825952943.Spec : Prop :=
  ∀ n, P2644821606825952943.a n = A063441 (n + 1)

end A063441

/-! ## A063441.P18156744478630015669

`2^∑{p}[n+1, log2(#+1)]*∏{e}[n+1, -#!]%2`
-/

namespace A063441.P18156744478630015669
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (2 : ℝ) ^ (∑ p ∈ Nat.primeFactors (f1 n), Real.logb 2 (p + 1 : ℝ)) * (Int.tmod (∏ p ∈ Nat.primeFactors (f2 n), (-(Nat.factorial (Nat.factorization (f2 n) p) : ℤ))) 2 : ℝ)

end

end A063441.P18156744478630015669

namespace A063441

/-- `2^∑{p}[n+1, log2(#+1)]*∏{e}[n+1, -#!]%2` -/
def P18156744478630015669.Spec : Prop :=
  ∀ n, P18156744478630015669.a n = (A063441 (n + 1) : ℝ)

end A063441

/-! ## A063441.P13662307172896631913

`round(∏{e}[n+1, -#^-2])*∑{d}[∏{p}[n+1, #], (n+1)/#]`
-/

namespace A063441.P13662307172896631913
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f3 n), p

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.roundAway (∏ p ∈ Nat.primeFactors (f1 n), (-((Nat.factorization (f1 n) p : ℚ) ^ (-2 : ℤ)))) : ℚ) * (∑ d ∈ Nat.divisors (f2 n), (n + 1 : ℚ) / (d : ℚ))

end

end A063441.P13662307172896631913

namespace A063441

/-- `round(∏{e}[n+1, -#^-2])*∑{d}[∏{p}[n+1, #], (n+1)/#]` -/
def P13662307172896631913.Spec : Prop :=
  ∀ n, P13662307172896631913.a n = (A063441 (n + 1) : ℚ)

end A063441

/-! ## A063441.P781684872596967894

`round(1/∏{e}[n+1, -#²])*A000203(n+1)`
-/

namespace A063441.P781684872596967894
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (1 / ((∏ p ∈ Nat.primeFactors (f1 n), (-(Nat.factorization (f1 n) p ^ 2 : ℤ)) : ℤ) : ℚ)) * A000203 (n + 1)

end

end A063441.P781684872596967894

namespace A063441

/-- `round(1/∏{e}[n+1, -#²])*A000203(n+1)` -/
def P781684872596967894.Spec : Prop :=
  ∀ n, P781684872596967894.a n = A063441 (n + 1)

end A063441

/-! ## A063441.P10034430927123269251

`A008683(n+1)*Δ[A160664(n)]`
-/

namespace A063441.P10034430927123269251
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160664 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (n + 1) * (f1 (n + 1) - f1 n)

end

end A063441.P10034430927123269251

namespace A063441

/-- `A008683(n+1)*Δ[A160664(n)]` -/
def P10034430927123269251.Spec : Prop :=
  ∀ n, P10034430927123269251.a n = A063441 (n + 1)

end A063441

/-! ## A063441.P13325046632695025700

`A000113(n+1)*A008683(n+1)`
-/

namespace A063441.P13325046632695025700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000113 (n + 1) * A008683 (n + 1)

end

end A063441.P13325046632695025700

namespace A063441

/-- `A000113(n+1)*A008683(n+1)` -/
def P13325046632695025700.Spec : Prop :=
  ∀ n, P13325046632695025700.a n = A063441 (n + 1)

end A063441

/-! ## A063441.P823352851936524260

`A001615(n+1)*A008683(n+1)`
-/

namespace A063441.P823352851936524260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001615 (n + 1) * A008683 (n + 1)

end

end A063441.P823352851936524260

namespace A063441

/-- `A001615(n+1)*A008683(n+1)` -/
def P823352851936524260.Spec : Prop :=
  ∀ n, P823352851936524260.a n = A063441 (n + 1)

end A063441

/-! ## A063441.P5527388602067553179

`A008473(n+1)*A008683(n+1)`
-/

namespace A063441.P5527388602067553179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008473 (n + 1) * A008683 (n + 1)

end

end A063441.P5527388602067553179

namespace A063441

/-- `A008473(n+1)*A008683(n+1)` -/
def P5527388602067553179.Spec : Prop :=
  ∀ n, P5527388602067553179.a n = A063441 (n + 1)

end A063441

/-! ## A063441.P15547633826315564298

`A008683(n+1)*A033634(n+1)`
-/

namespace A063441.P15547633826315564298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (n + 1) * A033634 (n + 1)

end

end A063441.P15547633826315564298

namespace A063441

/-- `A008683(n+1)*A033634(n+1)` -/
def P15547633826315564298.Spec : Prop :=
  ∀ n, P15547633826315564298.a n = A063441 (n + 1)

end A063441

/-! ## A063441.P15492589442067348624

`A008683(n+1)*A034448(n+1)`
-/

namespace A063441.P15492589442067348624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (n + 1) * A034448 (n + 1)

end

end A063441.P15492589442067348624

namespace A063441

/-- `A008683(n+1)*A034448(n+1)` -/
def P15492589442067348624.Spec : Prop :=
  ∀ n, P15492589442067348624.a n = A063441 (n + 1)

end A063441

/-! ## A063441.P2539690857271984390

`A008683(n+1)*A046897(n+1)`
-/

namespace A063441.P2539690857271984390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (n + 1) * A046897 (n + 1)

end

end A063441.P2539690857271984390

namespace A063441

/-- `A008683(n+1)*A046897(n+1)` -/
def P2539690857271984390.Spec : Prop :=
  ∀ n, P2539690857271984390.a n = A063441 (n + 1)

end A063441

/-! ## A063441.P13211671801383261586

`A008966(n+1)*A046692(n+1)`
-/

namespace A063441.P13211671801383261586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008966 (n + 1) * A046692 (n + 1)

end

end A063441.P13211671801383261586

namespace A063441

/-- `A008966(n+1)*A046692(n+1)` -/
def P13211671801383261586.Spec : Prop :=
  ∀ n, P13211671801383261586.a n = A063441 (n + 1)

end A063441

/-! ## A063441.P9034561200725708745

`A008683(n+1)*A049417(n+1)`
-/

namespace A063441.P9034561200725708745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (n + 1) * A049417 (n + 1)

end

end A063441.P9034561200725708745

namespace A063441

/-- `A008683(n+1)*A049417(n+1)` -/
def P9034561200725708745.Spec : Prop :=
  ∀ n, P9034561200725708745.a n = A063441 (n + 1)

end A063441

/-! ## A063441.P4352632617352013549

`A008683(n+1)*A049418(n+1)`
-/

namespace A063441.P4352632617352013549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (n + 1) * A049418 (n + 1)

end

end A063441.P4352632617352013549

namespace A063441

/-- `A008683(n+1)*A049418(n+1)` -/
def P4352632617352013549.Spec : Prop :=
  ∀ n, P4352632617352013549.a n = A063441 (n + 1)

end A063441

/-! ## A063441.P13033739917772676801

`A008683(n+1)*A051378(n+1)`
-/

namespace A063441.P13033739917772676801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (n + 1) * A051378 (n + 1)

end

end A063441.P13033739917772676801

namespace A063441

/-- `A008683(n+1)*A051378(n+1)` -/
def P13033739917772676801.Spec : Prop :=
  ∀ n, P13033739917772676801.a n = A063441 (n + 1)

end A063441

/-! ## A063441.P9516627799315961244

`A008683(n+1)*A069088(n+1)`
-/

namespace A063441.P9516627799315961244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (n + 1) * A069088 (n + 1)

end

end A063441.P9516627799315961244

namespace A063441

/-- `A008683(n+1)*A069088(n+1)` -/
def P9516627799315961244.Spec : Prop :=
  ∀ n, P9516627799315961244.a n = A063441 (n + 1)

end A063441

/-! ## A063441.P14163533838422323531

`A008683(n+1)*A069184(n+1)`
-/

namespace A063441.P14163533838422323531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (n + 1) * A069184 (n + 1)

end

end A063441.P14163533838422323531

namespace A063441

/-- `A008683(n+1)*A069184(n+1)` -/
def P14163533838422323531.Spec : Prop :=
  ∀ n, P14163533838422323531.a n = A063441 (n + 1)

end A063441

/-!
# A063442: Primes of the form p*q+4 where p and q are consecutive primes.

The programs for A063442, there is no canonical definition to state claims against.
-/

/-! ## A063442.P10536617118833102180

`A006094(A074926(1+n))+4`
-/

namespace A063442.P10536617118833102180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006094 (A074926 (1 + n)).toNat + 4

end

end A063442.P10536617118833102180

/-! ## A063442.P1731676436907395658

`p?[p?[xor(1, n)+1]*p?[2*n+1]+4]`
-/

namespace A063442.P1731676436907395658
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n + 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n) * f3 (SequenceMachineLib.nth (fun j => (f3 j).Prime) n) + 4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A063442.P1731676436907395658

/-! ## A063442.P18126514796584939096

`p?[A023523(n+1)+3]`
-/

namespace A063442.P18126514796584939096
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023523 (n + 1) + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A063442.P18126514796584939096

/-! ## A063442.P504417260307213538

`p?[A006094(n+1)+4]`
-/

namespace A063442.P504417260307213538
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006094 (n + 1) + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A063442.P504417260307213538

/-! ## A063442.P6141707425448014886

`p?[A023515(n+1)+5]`
-/

namespace A063442.P6141707425448014886
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023515 (n + 1) + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A063442.P6141707425448014886

/-!
# A063443: Number of ways to tile an n X n square with 1 X 1 and 2 X 2 tiles.

The programs for A063443, there is no canonical definition to state claims against.
-/

/-! ## A063443.P9910749557877350767

`A245013(∑[4*n])`
-/

namespace A063443.P9910749557877350767
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245013 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A063443.P9910749557877350767

/-! ## A063443.P2609243625462546275

`A141483(2*n)`
-/

namespace A063443.P2609243625462546275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141483 (2 * n)

end

end A063443.P2609243625462546275

/-! ## A063443.P14875212148883275752

`A228267(A349417(n))`
-/

namespace A063443.P14875212148883275752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228267 (A349417 n).toNat

end

end A063443.P14875212148883275752

/-!
# A063444: Smallest number such that GCD of EulerPhi of 2 consecutive integer equals 2n.

The programs for A063444, there is no canonical definition to state claims against.
-/

/-! ## A063444.P1875824848162909400

`∑[A119894((n-1)*a(n-1)/floor(n/2))]` with `a(0)=3, a(1)=9, a(2)=1, a(3)=2`
-/

namespace A063444.P1875824848162909400
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [3, 9, 1, 2] fun n f1 =>
  A119894 (SequenceMachineLib.roundAway (((n : ℤ) - 1 : ℚ) * ((f1 (n - 1) : ℚ) / (⌊(n : ℚ) / 2⌋ : ℚ)))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063444.P1875824848162909400

/-!
# A063445: Moebius transform of f(x) = EulerPhi(x^2) function (A002618).

The programs for A063445, the canonical program `A063445.P7921033992825817960` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063445 has offset 1).

The definition of A063445 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A063445.P7921033992825817960

`∑{d}[n+1, A000010(#²)*A008683((n+1)/#)]`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A063445

/-- `∑{d}[n+1, A000010(#²)*A008683((n+1)/#)]` -/
def P7921033992825817960.Spec : Prop :=
  ∀ n, P7921033992825817960.a n = A063445 (n + 1)

theorem P7921033992825817960.correct : P7921033992825817960.Spec := by
  intro n
  simp only [A063445, Nat.add_sub_cancel]

end A063445

/-! ## A063445.P2096309813950216031

`∑{d}[n+1, A002618(#)*A008683((n+1)/#)]`
-/

namespace A063445.P2096309813950216031
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A002618 d * A008683 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A063445.P2096309813950216031

namespace A063445

/-- `∑{d}[n+1, A002618(#)*A008683((n+1)/#)]` -/
def P2096309813950216031.Spec : Prop :=
  ∀ n, P2096309813950216031.a n = A063445 (n + 1)

end A063445

/-! ## A063445.P5327526778249709129

`∑{d}[n+1, A000290(#)*A046692((n+1)/#)]`
-/

namespace A063445.P5327526778249709129
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000290 d * A046692 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A063445.P5327526778249709129

namespace A063445

/-- `∑{d}[n+1, A000290(#)*A046692((n+1)/#)]` -/
def P5327526778249709129.Spec : Prop :=
  ∀ n, P5327526778249709129.a n = A063445 (n + 1)

end A063445

/-! ## A063445.P8080712492342588708

`∑{d}[n+1, A007434(#)*A055615((n+1)/#)]`
-/

namespace A063445.P8080712492342588708
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A007434 d * A055615 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A063445.P8080712492342588708

namespace A063445

/-- `∑{d}[n+1, A007434(#)*A055615((n+1)/#)]` -/
def P8080712492342588708.Spec : Prop :=
  ∀ n, P8080712492342588708.a n = A063445 (n + 1)

end A063445

/-! ## A063445.P5027649940616317829

`∑{d}[n+1, A007427(#)*A057660((n+1)/#)]`
-/

namespace A063445.P5027649940616317829
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A007427 d * A057660 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A063445.P5027649940616317829

namespace A063445

/-- `∑{d}[n+1, A007427(#)*A057660((n+1)/#)]` -/
def P5027649940616317829.Spec : Prop :=
  ∀ n, P5027649940616317829.a n = A063445 (n + 1)

end A063445

/-! ## A063445.P13829333942800160968

`∑{d}[n+1, A020478(#)*A053825((n+1)/#)]`
-/

namespace A063445.P13829333942800160968
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A020478 d * A053825 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A063445.P13829333942800160968

namespace A063445

/-- `∑{d}[n+1, A020478(#)*A053825((n+1)/#)]` -/
def P13829333942800160968.Spec : Prop :=
  ∀ n, P13829333942800160968.a n = A063445 (n + 1)

end A063445

/-! ## A063445.P8178191175142478955

`∑{d}[n+1, A023900(#)*A321322((n+1)/#)]`
-/

namespace A063445.P8178191175142478955
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A023900 d * A321322 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A063445.P8178191175142478955

namespace A063445

/-- `∑{d}[n+1, A023900(#)*A321322((n+1)/#)]` -/
def P8178191175142478955.Spec : Prop :=
  ∀ n, P8178191175142478955.a n = A063445 (n + 1)

end A063445

/-! ## A063445.P16246504422921810664

`∑{d}[n+1, A034714(#)*A328254((n+1)/#)]`
-/

namespace A063445.P16246504422921810664
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A034714 d * A328254 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A063445.P16246504422921810664

namespace A063445

/-- `∑{d}[n+1, A034714(#)*A328254((n+1)/#)]` -/
def P16246504422921810664.Spec : Prop :=
  ∀ n, P16246504422921810664.a n = A063445 (n + 1)

end A063445

/-! ## A063445.P11007228328921038762

`∑{d}[n+1, A064987(#)*A327960((n+1)/#)]`
-/

namespace A063445.P11007228328921038762
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A064987 d * A327960 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A063445.P11007228328921038762

namespace A063445

/-- `∑{d}[n+1, A064987(#)*A327960((n+1)/#)]` -/
def P11007228328921038762.Spec : Prop :=
  ∀ n, P11007228328921038762.a n = A063445 (n + 1)

end A063445

/-! ## A063445.P13178610863397324460

`∑{d}[n+1, A069097(#)*A328722((n+1)/#)]`
-/

namespace A063445.P13178610863397324460
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A069097 d * A328722 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A063445.P13178610863397324460

namespace A063445

/-- `∑{d}[n+1, A069097(#)*A328722((n+1)/#)]` -/
def P13178610863397324460.Spec : Prop :=
  ∀ n, P13178610863397324460.a n = A063445 (n + 1)

end A063445

/-! ## A063445.P10015941006573783517

`∑{d}[n+1, A078747(#)*A327274((n+1)/#)]`
-/

namespace A063445.P10015941006573783517
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A078747 d * A327274 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A063445.P10015941006573783517

namespace A063445

/-- `∑{d}[n+1, A078747(#)*A327274((n+1)/#)]` -/
def P10015941006573783517.Spec : Prop :=
  ∀ n, P10015941006573783517.a n = A063445 (n + 1)

end A063445

/-! ## A063445.P15313767583616748930

`∑{d}[n+1, A158523(#)*A254520((n+1)/#)]`
-/

namespace A063445.P15313767583616748930
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A158523 d * A254520 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A063445.P15313767583616748930

namespace A063445

/-- `∑{d}[n+1, A158523(#)*A254520((n+1)/#)]` -/
def P15313767583616748930.Spec : Prop :=
  ∀ n, P15313767583616748930.a n = A063445 (n + 1)

end A063445

/-! ## A063445.P15658954739620834901

`∑{d}[n+1, A140697(#)*A298473((n+1)/#)]`
-/

namespace A063445.P15658954739620834901
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A140697 d * A298473 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A063445.P15658954739620834901

namespace A063445

/-- `∑{d}[n+1, A140697(#)*A298473((n+1)/#)]` -/
def P15658954739620834901.Spec : Prop :=
  ∀ n, P15658954739620834901.a n = A063445 (n + 1)

end A063445

/-! ## A063445.P4985444932321183090

`∑{d}[n+1, A101035(#)*A341772((n+1)/#)]`
-/

namespace A063445.P4985444932321183090
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A101035 d * A341772 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A063445.P4985444932321183090

namespace A063445

/-- `∑{d}[n+1, A101035(#)*A341772((n+1)/#)]` -/
def P4985444932321183090.Spec : Prop :=
  ∀ n, P4985444932321183090.a n = A063445 (n + 1)

end A063445

/-! ## A063445.P3411965615955956183

`∑{d}[n+1, A308422(#)*A326938((n+1)/#)]`
-/

namespace A063445.P3411965615955956183
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A308422 d * A326938 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A063445.P3411965615955956183

namespace A063445

/-- `∑{d}[n+1, A308422(#)*A326938((n+1)/#)]` -/
def P3411965615955956183.Spec : Prop :=
  ∀ n, P3411965615955956183.a n = A063445 (n + 1)

end A063445

/-! ## A063445.P18303552982945090723

`∑{d}[n+1, A328271(#)*A347090((n+1)/#)]`
-/

namespace A063445.P18303552982945090723
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A328271 d * A347090 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A063445.P18303552982945090723

namespace A063445

/-- `∑{d}[n+1, A328271(#)*A347090((n+1)/#)]` -/
def P18303552982945090723.Spec : Prop :=
  ∀ n, P18303552982945090723.a n = A063445 (n + 1)

end A063445

/-! ## A063445.P6901725874515354847

`∑{d}[n+1, A338164(#)*A351654((n+1)/#)]`
-/

namespace A063445.P6901725874515354847
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A338164 d * A351654 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A063445.P6901725874515354847

namespace A063445

/-- `∑{d}[n+1, A338164(#)*A351654((n+1)/#)]` -/
def P6901725874515354847.Spec : Prop :=
  ∀ n, P6901725874515354847.a n = A063445 (n + 1)

end A063445

/-! ## A063445.P3769039572759200200

`∑{#}[n, A008683(gcd(n+1, #+1))*(n+1)/gcd(n+1, #+1)]`
-/

namespace A063445.P3769039572759200200
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (A008683 (Nat.gcd (n + 1) (k + 1)) : ℚ) * ((n + 1 : ℚ) / (Nat.gcd (n + 1) (k + 1) : ℚ))

end

end A063445.P3769039572759200200

namespace A063445

/-- `∑{#}[n, A008683(gcd(n+1, #+1))*(n+1)/gcd(n+1, #+1)]` -/
def P3769039572759200200.Spec : Prop :=
  ∀ n, P3769039572759200200.a n = (A063445 (n + 1) : ℚ)

end A063445

/-! ## A063445.P9375420551707725411

`A130107((n+1)²)`
-/

namespace A063445.P9375420551707725411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130107 ((n + 1) ^ 2)

end

end A063445.P9375420551707725411

namespace A063445

/-- `A130107((n+1)²)` -/
def P9375420551707725411.Spec : Prop :=
  ∀ n, P9375420551707725411.a n = A063445 (n + 1)

end A063445

/-!
# A063446: Integers m such that d(m+1) = 2*d(m), where d(m) = A000005(m).

The programs for A063446, the canonical program `A063446.P12120454612501902942` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063446 has offset 1).

The definition of A063446 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4747 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A063446.P12120454612501902942

`eq[2*A000005(n+1), A000005(n+2)]+1`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A063446

/-- `eq[2*A000005(n+1), A000005(n+2)]+1` -/
def P12120454612501902942.Spec : Prop :=
  ∀ n, (P12120454612501902942.a n : ℤ) = A063446 (n + 1)

theorem P12120454612501902942.correct : P12120454612501902942.Spec := by
  intro n
  simp only [A063446, Nat.add_sub_cancel]

end A063446

/-! ## A063446.P399462004566581322

`eq[A000005(n+1), A051950(n+2)]+1`
-/

namespace A063446.P399462004566581322
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051950 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A063446.P399462004566581322

namespace A063446

/-- `eq[A000005(n+1), A051950(n+2)]+1` -/
def P399462004566581322.Spec : Prop :=
  ∀ n, (P399462004566581322.a n : ℤ) = A063446 (n + 1)

end A063446

/-! ## A063446.P3062474940662492204

`eq[A062011(n+1), A145154(n)]`
-/

namespace A063446.P3062474940662492204
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062011 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145154 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A063446.P3062474940662492204

namespace A063446

/-- `eq[A062011(n+1), A145154(n)]` -/
def P3062474940662492204.Spec : Prop :=
  ∀ n, (P3062474940662492204.a n : ℤ) = A063446 (n + 1)

end A063446

/-! ## A063446.P12697306682360404412

`eq[A114003(n+1)+1, A145154(n)]`
-/

namespace A063446.P12697306682360404412
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114003 (n + 1) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145154 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A063446.P12697306682360404412

namespace A063446

/-- `eq[A114003(n+1)+1, A145154(n)]` -/
def P12697306682360404412.Spec : Prop :=
  ∀ n, (P12697306682360404412.a n : ℤ) = A063446 (n + 1)

end A063446

/-! ## A063446.P10461644476620995012

`eq[2*A000005(n+1), A145154(n)]`
-/

namespace A063446.P10461644476620995012
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000005 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145154 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A063446.P10461644476620995012

namespace A063446

/-- `eq[2*A000005(n+1), A145154(n)]` -/
def P10461644476620995012.Spec : Prop :=
  ∀ n, (P10461644476620995012.a n : ℤ) = A063446 (n + 1)

end A063446

/-! ## A063446.P7498199496304377844

`eq[2*A145154(n), A145154(n+1)]`
-/

namespace A063446.P7498199496304377844
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A145154 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145154 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A063446.P7498199496304377844

namespace A063446

/-- `eq[2*A145154(n), A145154(n+1)]` -/
def P7498199496304377844.Spec : Prop :=
  ∀ n, (P7498199496304377844.a n : ℤ) = A063446 (n + 1)

end A063446

/-! ## A063446.P5339298291011184483

`eq[A000005(n+1)², A063123(n+1)]+1`
-/

namespace A063446.P5339298291011184483
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1) ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063123 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A063446.P5339298291011184483

namespace A063446

/-- `eq[A000005(n+1)², A063123(n+1)]+1` -/
def P5339298291011184483.Spec : Prop :=
  ∀ n, (P5339298291011184483.a n : ℤ) = A063446 (n + 1)

end A063446

/-! ## A063446.P17909949605411749798

`eq[A025480(A145154(n+1)), A145154(n)]`
-/

namespace A063446.P17909949605411749798
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025480 (A145154 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145154 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A063446.P17909949605411749798

namespace A063446

/-- `eq[A025480(A145154(n+1)), A145154(n)]` -/
def P17909949605411749798.Spec : Prop :=
  ∀ n, (P17909949605411749798.a n : ℤ) = A063446 (n + 1)

end A063446

/-! ## A063446.P1147364842239450894

`eq[A338506(A028310(n))², A338506(n+1)]`
-/

namespace A063446.P1147364842239450894
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338506 (A028310 n).toNat ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338506 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A063446.P1147364842239450894

namespace A063446

/-- `eq[A338506(A028310(n))², A338506(n+1)]` -/
def P1147364842239450894.Spec : Prop :=
  ∀ n, (P1147364842239450894.a n : ℤ) = A063446 (n + 1)

end A063446

/-! ## A063446.P5723213379316760927

`eq[2*A000005(A028310(n)), A000005(n+1)]`
-/

namespace A063446.P5723213379316760927
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000005 (A028310 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A063446.P5723213379316760927

namespace A063446

/-- `eq[2*A000005(A028310(n)), A000005(n+1)]` -/
def P5723213379316760927.Spec : Prop :=
  ∀ n, (P5723213379316760927.a n : ℤ) = A063446 (n + 1)

end A063446

/-! ## A063446.P1810069954093766056

`A028310(eq[2*A341062(n+1), A096737(n+1)])`
-/

namespace A063446.P1810069954093766056
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A341062 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096737 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A063446.P1810069954093766056

namespace A063446

/-- `A028310(eq[2*A341062(n+1), A096737(n+1)])` -/
def P1810069954093766056.Spec : Prop :=
  ∀ n, P1810069954093766056.a n = A063446 (n + 1)

end A063446

/-!
# A063449: Numbers k for which d(k+1) > 2*d(k), where d(j) = A000005(j).

The programs for A063449, the canonical program `A063449.P15389851829037356267` is in `Seq.B005.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063449 has offset 1).

The definition of A063449 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5451 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A063449.P15389851829037356267

`lt[A000005(n+1), A051950(n+2)]+1`

The canonical program, it is in `Seq.B005.C000`.
-/

namespace A063449

/-- `lt[A000005(n+1), A051950(n+2)]+1` -/
def P15389851829037356267.Spec : Prop :=
  ∀ n, (P15389851829037356267.a n : ℤ) = A063449 (n + 1)

theorem P15389851829037356267.correct : P15389851829037356267.Spec := by
  intro n
  simp only [A063449, Nat.add_sub_cancel]

end A063449

/-! ## A063449.P8475366086146938195

`lt[∏{e}[n, #+1], Δ[∏{e}[n, #+1]]]`
-/

namespace A063449.P8475366086146938195
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), (Nat.factorization (f2 n) p + 1)

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f5 n), (Nat.factorization (f5 n) p + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f4 (n + 1) : ℤ) - (f4 n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f3 j) n

end

end A063449.P8475366086146938195

namespace A063449

/-- `lt[∏{e}[n, #+1], Δ[∏{e}[n, #+1]]]` -/
def P8475366086146938195.Spec : Prop :=
  ∀ n, (P8475366086146938195.a n : ℤ) = A063449 (n + 1)

end A063449

/-! ## A063449.P14699697505036920766

`lt[2, ratio[A000005(n+1)]]+1`
-/

namespace A063449.P14699697505036920766
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1)

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f3 (n + 1) : ℚ) / (f3 n : ℚ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℚ) < f2 j) n + 1

end

end A063449.P14699697505036920766

namespace A063449

/-- `lt[2, ratio[A000005(n+1)]]+1` -/
def P14699697505036920766.Spec : Prop :=
  ∀ n, (P14699697505036920766.a n : ℤ) = A063449 (n + 1)

end A063449

/-! ## A063449.P11794987067004582487

`lt[A056924(n+1), Δ[∏{e}[n, #+1]]]`
-/

namespace A063449.P11794987067004582487
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056924 (n + 1)

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f4 n), (Nat.factorization (f4 n) p + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f3 (n + 1) : ℤ) - (f3 n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A063449.P11794987067004582487

namespace A063449

/-- `lt[A056924(n+1), Δ[∏{e}[n, #+1]]]` -/
def P11794987067004582487.Spec : Prop :=
  ∀ n, (P11794987067004582487.a n : ℤ) = A063449 (n + 1)

end A063449

/-! ## A063449.P12839076921807548448

`lt[A032741(n), A072670(n)]`
-/

namespace A063449.P12839076921807548448
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032741 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072670 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A063449.P12839076921807548448

namespace A063449

/-- `lt[A032741(n), A072670(n)]` -/
def P12839076921807548448.Spec : Prop :=
  ∀ n, (P12839076921807548448.a n : ℤ) = A063449 (n + 1)

end A063449

/-! ## A063449.P3452516621056425758

`lt[A319410(n), A070824(n+1)]`
-/

namespace A063449.P3452516621056425758
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319410 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070824 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A063449.P3452516621056425758

namespace A063449

/-- `lt[A319410(n), A070824(n+1)]` -/
def P3452516621056425758.Spec : Prop :=
  ∀ n, (P3452516621056425758.a n : ℤ) = A063449 (n + 1)

end A063449

/-! ## A063449.P12278569060389885839

`lt[A032741(n)+1, A038548(n+1)]`
-/

namespace A063449.P12278569060389885839
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032741 n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038548 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A063449.P12278569060389885839

namespace A063449

/-- `lt[A032741(n)+1, A038548(n+1)]` -/
def P12278569060389885839.Spec : Prop :=
  ∀ n, (P12278569060389885839.a n : ℤ) = A063449 (n + 1)

end A063449

/-! ## A063449.P16091317252582529671

`lt[A319410(n)+2, A000005(n+1)]`
-/

namespace A063449.P16091317252582529671
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319410 n + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A063449.P16091317252582529671

namespace A063449

/-- `lt[A319410(n)+2, A000005(n+1)]` -/
def P16091317252582529671.Spec : Prop :=
  ∀ n, (P16091317252582529671.a n : ℤ) = A063449 (n + 1)

end A063449

/-! ## A063449.P13126844065105391287

`lt[2*A032741(n), A070824(n+1)]`
-/

namespace A063449.P13126844065105391287
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A032741 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070824 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A063449.P13126844065105391287

namespace A063449

/-- `lt[2*A032741(n), A070824(n+1)]` -/
def P13126844065105391287.Spec : Prop :=
  ∀ n, (P13126844065105391287.a n : ℤ) = A063449 (n + 1)

end A063449

/-! ## A063449.P15542616487226613580

`lt[2*A032741(n), A161840(n+1)]`
-/

namespace A063449.P15542616487226613580
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A032741 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161840 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A063449.P15542616487226613580

namespace A063449

/-- `lt[2*A032741(n), A161840(n+1)]` -/
def P15542616487226613580.Spec : Prop :=
  ∀ n, (P15542616487226613580.a n : ℤ) = A063449 (n + 1)

end A063449

/-! ## A063449.P17158619315982880813

`eq[0, C(A145154(n), A114003(n+1))]`
-/

namespace A063449.P17158619315982880813
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A145154 n).toNat (A114003 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A063449.P17158619315982880813

namespace A063449

/-- `eq[0, C(A145154(n), A114003(n+1))]` -/
def P17158619315982880813.Spec : Prop :=
  ∀ n, (P17158619315982880813.a n : ℤ) = A063449 (n + 1)

end A063449

/-! ## A063449.P14545277268619091520

`lt[A032741(n), A000005(n+1)/2-1]`
-/

namespace A063449.P14545277268619091520
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032741 n

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000005 (n + 1) : ℚ) / 2 - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℚ) < f2 j) n

end

end A063449.P14545277268619091520

namespace A063449

/-- `lt[A032741(n), A000005(n+1)/2-1]` -/
def P14545277268619091520.Spec : Prop :=
  ∀ n, (P14545277268619091520.a n : ℤ) = A063449 (n + 1)

end A063449

/-! ## A063449.P3691581028970801240

`lt[A000005(A028310(n)), A038548(n+1)]`
-/

namespace A063449.P3691581028970801240
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A028310 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038548 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A063449.P3691581028970801240

namespace A063449

/-- `lt[A000005(A028310(n)), A038548(n+1)]` -/
def P3691581028970801240.Spec : Prop :=
  ∀ n, (P3691581028970801240.a n : ℤ) = A063449 (n + 1)

end A063449

/-! ## A063449.P13971199460079988000

`lt[A032741(n), A004524(A032741(n+1))]`
-/

namespace A063449.P13971199460079988000
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032741 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004524 (A032741 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A063449.P13971199460079988000

namespace A063449

/-- `lt[A032741(n), A004524(A032741(n+1))]` -/
def P13971199460079988000.Spec : Prop :=
  ∀ n, (P13971199460079988000.a n : ℤ) = A063449 (n + 1)

end A063449

/-! ## A063449.P16856068282248605058

`lt[A000005(A028310(n)), A072670(n)+1]`
-/

namespace A063449.P16856068282248605058
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A028310 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072670 n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A063449.P16856068282248605058

namespace A063449

/-- `lt[A000005(A028310(n)), A072670(n)+1]` -/
def P16856068282248605058.Spec : Prop :=
  ∀ n, (P16856068282248605058.a n : ℤ) = A063449 (n + 1)

end A063449

/-! ## A063449.P10779039356562486820

`lt[2*A000005(A028310(n)), A000005(n+1)]`
-/

namespace A063449.P10779039356562486820
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000005 (A028310 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A063449.P10779039356562486820

namespace A063449

/-- `lt[2*A000005(A028310(n)), A000005(n+1)]` -/
def P10779039356562486820.Spec : Prop :=
  ∀ n, (P10779039356562486820.a n : ℤ) = A063449 (n + 1)

end A063449

/-! ## A063449.P6472645888827861965

`lt[A032741(n), A002265(2*(A000005(n+1)-3)+4)]`
-/

namespace A063449.P6472645888827861965
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032741 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 (2 * (A000005 (n + 1) - 3) + 4).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A063449.P6472645888827861965

namespace A063449

/-- `lt[A032741(n), A002265(2*(A000005(n+1)-3)+4)]` -/
def P6472645888827861965.Spec : Prop :=
  ∀ n, (P6472645888827861965.a n : ℤ) = A063449 (n + 1)

end A063449

/-! ## A063449.P3290045295865176262

`lt[A000005(A233583(n+1)), A341062(n+1)]`
-/

namespace A063449.P3290045295865176262
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A233583 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341062 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A063449.P3290045295865176262

namespace A063449

/-- `lt[A000005(A233583(n+1)), A341062(n+1)]` -/
def P3290045295865176262.Spec : Prop :=
  ∀ n, (P3290045295865176262.a n : ℤ) = A063449 (n + 1)

end A063449

/-! ## A063449.P14203424529827997235

`lt[2*A000005(A233583(n+1)), A000005(n+1)]`
-/

namespace A063449.P14203424529827997235
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000005 (A233583 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A063449.P14203424529827997235

namespace A063449

/-- `lt[2*A000005(A233583(n+1)), A000005(n+1)]` -/
def P14203424529827997235.Spec : Prop :=
  ∀ n, (P14203424529827997235.a n : ℤ) = A063449 (n + 1)

end A063449

/-!
# A063450: Numbers k such that d(k+1) < 2*d(k), where d() is the number of divisors function A000005.

The programs for A063450, the canonical program `A063450.P12247619196585758918` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063450 has offset 1).

The definition of A063450 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6349 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A063450.P10653368360179411855

`lt[A051950(n+2), A000005(n+1)]+1`
-/

namespace A063450.P10653368360179411855
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051950 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A063450.P10653368360179411855

namespace A063450

/-- `lt[A051950(n+2), A000005(n+1)]+1` -/
def P10653368360179411855.Spec : Prop :=
  ∀ n, (P10653368360179411855.a n : ℤ) = A063450 (n + 1)

end A063450

/-! ## A063450.P16614855793611936540

`lt[A000005(n+2)/2, A000005(n+1)]+1`
-/

namespace A063450.P16614855793611936540
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000005 (n + 2) : ℚ) / 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℚ)) n + 1

end

end A063450.P16614855793611936540

namespace A063450

/-- `lt[A000005(n+2)/2, A000005(n+1)]+1` -/
def P16614855793611936540.Spec : Prop :=
  ∀ n, (P16614855793611936540.a n : ℤ) = A063450 (n + 1)

end A063450

/-! ## A063450.P847896212143347249

`lt[ratio[A000005(n+1)], 2]+1`
-/

namespace A063450.P847896212143347249
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℚ) / (f2 n : ℚ)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f3 j : ℚ)) n + 1

end

end A063450.P847896212143347249

namespace A063450

/-- `lt[ratio[A000005(n+1)], 2]+1` -/
def P847896212143347249.Spec : Prop :=
  ∀ n, (P847896212143347249.a n : ℤ) = A063450 (n + 1)

end A063450

/-! ## A063450.P16807228126759959496

`lt[2*A000005(n+1), A145154(n)]`
-/

namespace A063450.P16807228126759959496
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000005 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145154 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A063450.P16807228126759959496

namespace A063450

/-- `lt[2*A000005(n+1), A145154(n)]` -/
def P16807228126759959496.Spec : Prop :=
  ∀ n, (P16807228126759959496.a n : ℤ) = A063450 (n + 1)

end A063450

/-! ## A063450.P9118748490900907716

`lt[A014601(A000005(n+1)), A145154(n)]`
-/

namespace A063450.P9118748490900907716
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014601 (A000005 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145154 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A063450.P9118748490900907716

namespace A063450

/-- `lt[A014601(A000005(n+1)), A145154(n)]` -/
def P9118748490900907716.Spec : Prop :=
  ∀ n, (P9118748490900907716.a n : ℤ) = A063450 (n + 1)

end A063450

/-! ## A063450.P12247619196585758918

`lt[A070824(n+1), A319410(n)]`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A063450

/-- `lt[A070824(n+1), A319410(n)]` -/
def P12247619196585758918.Spec : Prop :=
  ∀ n, (P12247619196585758918.a n : ℤ) = A063450 (n + 1)

theorem P12247619196585758918.correct : P12247619196585758918.Spec := by
  intro n
  simp only [A063450, Nat.add_sub_cancel]

end A063450

/-! ## A063450.P14299234066787338448

`lt[A341062(n+1), A038548(n+1)]`
-/

namespace A063450.P14299234066787338448
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341062 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038548 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A063450.P14299234066787338448

namespace A063450

/-- `lt[A341062(n+1), A038548(n+1)]` -/
def P14299234066787338448.Spec : Prop :=
  ∀ n, (P14299234066787338448.a n : ℤ) = A063450 (n + 1)

end A063450

/-! ## A063450.P4524864356065265713

`lt[A070824(n+1), 2*A032741(n)]`
-/

namespace A063450.P4524864356065265713
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070824 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A032741 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A063450.P4524864356065265713

namespace A063450

/-- `lt[A070824(n+1), 2*A032741(n)]` -/
def P4524864356065265713.Spec : Prop :=
  ∀ n, (P4524864356065265713.a n : ℤ) = A063450 (n + 1)

end A063450

/-! ## A063450.P15240441519010110750

`lt[2*A341062(n+1), A000005(n+1)]`
-/

namespace A063450.P15240441519010110750
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A341062 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A063450.P15240441519010110750

namespace A063450

/-- `lt[2*A341062(n+1), A000005(n+1)]` -/
def P15240441519010110750.Spec : Prop :=
  ∀ n, (P15240441519010110750.a n : ℤ) = A063450 (n + 1)

end A063450

/-! ## A063450.P18414466373232229896

`lt[A004524(A032741(n+1)), A032741(n)]`
-/

namespace A063450.P18414466373232229896
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004524 (A032741 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032741 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A063450.P18414466373232229896

namespace A063450

/-- `lt[A004524(A032741(n+1)), A032741(n)]` -/
def P18414466373232229896.Spec : Prop :=
  ∀ n, (P18414466373232229896.a n : ℤ) = A063450 (n + 1)

end A063450

/-! ## A063450.P9876886136571786691

`lt[A145154(n+1), A004277(A145154(n))]`
-/

namespace A063450.P9876886136571786691
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145154 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A145154 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A063450.P9876886136571786691

namespace A063450

/-- `lt[A145154(n+1), A004277(A145154(n))]` -/
def P9876886136571786691.Spec : Prop :=
  ∀ n, (P9876886136571786691.a n : ℤ) = A063450 (n + 1)

end A063450

/-! ## A063450.P11785256136483667332

`eq[A062011(n+1)%A145154(n), A062011(n+1)]`
-/

namespace A063450.P11785256136483667332
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A062011 (n + 1)) (A145154 n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062011 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A063450.P11785256136483667332

namespace A063450

/-- `eq[A062011(n+1)%A145154(n), A062011(n+1)]` -/
def P11785256136483667332.Spec : Prop :=
  ∀ n, (P11785256136483667332.a n : ℤ) = A063450 (n + 1)

end A063450

/-! ## A063450.P7173664506576931775

`lt[∏{d}[n+1, #], ∏{d}[n, #²]]`
-/

namespace A063450.P7173664506576931775
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f2 n), d

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f4 n), d ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f3 j) n

end

end A063450.P7173664506576931775

namespace A063450

/-- `lt[∏{d}[n+1, #], ∏{d}[n, #²]]` -/
def P7173664506576931775.Spec : Prop :=
  ∀ n, (P7173664506576931775.a n : ℤ) = A063450 (n + 1)

end A063450

/-! ## A063450.P1113723246971980611

`lt[A007955(n+2), A007955(n+1)²]+1`
-/

namespace A063450.P1113723246971980611
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007955 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007955 (n + 1) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A063450.P1113723246971980611

namespace A063450

/-- `lt[A007955(n+2), A007955(n+1)²]+1` -/
def P1113723246971980611.Spec : Prop :=
  ∀ n, (P1113723246971980611.a n : ℤ) = A063450 (n + 1)

end A063450

/-!
# A063451: Numbers k such that k*sigma(k) - 1 is a prime.

The programs for A063451, there is no canonical definition to state claims against.
-/

/-! ## A063451.P14385478979051427791

`eq[1, A231820(A064987(n+1))]+1`
-/

namespace A063451.P14385478979051427791
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231820 (A064987 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A063451.P14385478979051427791

/-!
# A063452: Numbers k such that k - mu(k) is prime.

The programs for A063452, the canonical program `A063452.P14687915122549968710` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063452 has offset 1).

The definition of A063452 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A063452.P14687915122549968710

`or(2, A062304(1+n)-1)`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A063452

/-- `or(2, A062304(1+n)-1)` -/
def P14687915122549968710.Spec : Prop :=
  ∀ n, P14687915122549968710.a n = A063452 (n + 1)

theorem P14687915122549968710.correct : P14687915122549968710.Spec := by
  intro n
  simp only [A063452, Nat.add_sub_cancel]

end A063452

/-! ## A063452.P14080023643070139262

`eq[1, A001222(n+2-A008683(n+2))]+2`
-/

namespace A063452.P14080023643070139262
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 ((n + 2 : ℤ) - A008683 (n + 2)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 2

end

end A063452.P14080023643070139262

namespace A063452

/-- `eq[1, A001222(n+2-A008683(n+2))]+2` -/
def P14080023643070139262.Spec : Prop :=
  ∀ n, (P14080023643070139262.a n : ℤ) = A063452 (n + 1)

end A063452

/-! ## A063452.P17281515808060074511

`eq[2, A000005(n+2-A008683(n+2))]+2`
-/

namespace A063452.P17281515808060074511
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 ((n + 2 : ℤ) - A008683 (n + 2)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 2

end

end A063452.P17281515808060074511

namespace A063452

/-- `eq[2, A000005(n+2-A008683(n+2))]+2` -/
def P17281515808060074511.Spec : Prop :=
  ∀ n, (P17281515808060074511.a n : ℤ) = A063452 (n + 1)

end A063452

/-! ## A063452.P10458893930211102549

`A050469(A062304(n+1))`
-/

namespace A063452.P10458893930211102549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050469 (A062304 (n + 1)).toNat

end

end A063452.P10458893930211102549

namespace A063452

/-- `A050469(A062304(n+1))` -/
def P10458893930211102549.Spec : Prop :=
  ∀ n, P10458893930211102549.a n = A063452 (n + 1)

end A063452

/-! ## A063452.P11608109402696426133

`A004442(or(2, A062304(n+1)))`
-/

namespace A063452.P11608109402696426133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004442 (Int.lor 2 (A062304 (n + 1))).toNat

end

end A063452.P11608109402696426133

namespace A063452

/-- `A004442(or(2, A062304(n+1)))` -/
def P11608109402696426133.Spec : Prop :=
  ∀ n, P11608109402696426133.a n = A063452 (n + 1)

end A063452

/-! ## A063452.P3288455086212968409

`2*A004525(p?[n+1-A008683(n+1)])`
-/

namespace A063452.P3288455086212968409
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A008683 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A004525 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A063452.P3288455086212968409

namespace A063452

/-- `2*A004525(p?[n+1-A008683(n+1)])` -/
def P3288455086212968409.Spec : Prop :=
  ∀ n, P3288455086212968409.a n = A063452 (n + 1)

end A063452

/-!
# A063453: Multiplicative with a(p^e) = 1 - p^3.

The programs for A063453, the canonical program `A063453.P809833321245021193` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063453 has offset 1).

The definition of A063453 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A063453.P809833321245021193

`∑{d}[n+1, A008683(#)*#^3]`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A063453

/-- `∑{d}[n+1, A008683(#)*#^3]` -/
def P809833321245021193.Spec : Prop :=
  ∀ n, P809833321245021193.a n = A063453 (n + 1)

theorem P809833321245021193.correct : P809833321245021193.Spec := by
  intro n
  simp only [A063453, Nat.add_sub_cancel]

end A063453

/-! ## A063453.P7272092198875575783

`∏{p}[n+1, 1-#^3]`
-/

namespace A063453.P7272092198875575783
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), (1 - (p ^ 3 : ℤ))

end

end A063453.P7272092198875575783

namespace A063453

/-- `∏{p}[n+1, 1-#^3]` -/
def P7272092198875575783.Spec : Prop :=
  ∀ n, P7272092198875575783.a n = A063453 (n + 1)

end A063453

/-! ## A063453.P2942818129488452241

`∑{d}[1+n, A334659(#)]`
-/

namespace A063453.P2942818129488452241
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A334659 d

end

end A063453.P2942818129488452241

namespace A063453

/-- `∑{d}[1+n, A334659(#)]` -/
def P2942818129488452241.Spec : Prop :=
  ∀ n, P2942818129488452241.a n = A063453 (n + 1)

end A063453

/-! ## A063453.P17345248365440937263

`∑{d}[n+1, #*A334657(#)]`
-/

namespace A063453.P17345248365440937263
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d : ℤ) * A334657 d

end

end A063453.P17345248365440937263

namespace A063453

/-- `∑{d}[n+1, #*A334657(#)]` -/
def P17345248365440937263.Spec : Prop :=
  ∀ n, P17345248365440937263.a n = A063453 (n + 1)

end A063453

/-! ## A063453.P6376099321351706447

`A023900(n+1)*A367866(n+1)`
-/

namespace A063453.P6376099321351706447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023900 (n + 1) * A367866 (n + 1)

end

end A063453.P6376099321351706447

namespace A063453

/-- `A023900(n+1)*A367866(n+1)` -/
def P6376099321351706447.Spec : Prop :=
  ∀ n, P6376099321351706447.a n = A063453 (n + 1)

end A063453

/-! ## A063453.P2988748435352924611

`∑{d}[n+1, A000005(#)*A053825((n+1)/#)]`
-/

namespace A063453.P2988748435352924611
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000005 d * A053825 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A063453.P2988748435352924611

namespace A063453

/-- `∑{d}[n+1, A000005(#)*A053825((n+1)/#)]` -/
def P2988748435352924611.Spec : Prop :=
  ∀ n, P2988748435352924611.a n = A063453 (n + 1)

end A063453

/-! ## A063453.P12492458215836997841

`∑{d}[n+1, A001511(#)*A359531((n+1)/#)]`
-/

namespace A063453.P12492458215836997841
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A001511 d * A359531 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A063453.P12492458215836997841

namespace A063453

/-- `∑{d}[n+1, A001511(#)*A359531((n+1)/#)]` -/
def P12492458215836997841.Spec : Prop :=
  ∀ n, P12492458215836997841.a n = A063453 (n + 1)

end A063453

/-! ## A063453.P6663280647175941778

`∑{d}[n+1, A034444(#)*A328640((n+1)/#)]`
-/

namespace A063453.P6663280647175941778
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A034444 d * A328640 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A063453.P6663280647175941778

namespace A063453

/-- `∑{d}[n+1, A034444(#)*A328640((n+1)/#)]` -/
def P6663280647175941778.Spec : Prop :=
  ∀ n, P6663280647175941778.a n = A063453 (n + 1)

end A063453

/-! ## A063453.P4726699530550908241

`∑{d}[n+1, A189393(#)*A189922((n+1)/#)]`
-/

namespace A063453.P4726699530550908241
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A189393 d * A189922 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A063453.P4726699530550908241

namespace A063453

/-- `∑{d}[n+1, A189393(#)*A189922((n+1)/#)]` -/
def P4726699530550908241.Spec : Prop :=
  ∀ n, P4726699530550908241.a n = A063453 (n + 1)

end A063453

/-! ## A063453.P16572663360984215215

`∑{d}[n+1, A068970(#)*A334660((n+1)/#)]`
-/

namespace A063453.P16572663360984215215
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A068970 d * A334660 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A063453.P16572663360984215215

namespace A063453

/-- `∑{d}[n+1, A068970(#)*A334660((n+1)/#)]` -/
def P16572663360984215215.Spec : Prop :=
  ∀ n, P16572663360984215215.a n = A063453 (n + 1)

end A063453

/-! ## A063453.P6354180621615084283

`∑{d}[A007947(n+1)², #*A023900(n+1)]`
-/

namespace A063453.P6354180621615084283
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (n + 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, (d : ℤ) * A023900 (n + 1)

end

end A063453.P6354180621615084283

namespace A063453

/-- `∑{d}[A007947(n+1)², #*A023900(n+1)]` -/
def P6354180621615084283.Spec : Prop :=
  ∀ n, P6354180621615084283.a n = A063453 (n + 1)

end A063453

/-! ## A063453.P10987428177620294053

`A000203(A007947(n+1)²)*A023900(n+1)`
-/

namespace A063453.P10987428177620294053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A007947 (n + 1) ^ 2).toNat * A023900 (n + 1)

end

end A063453.P10987428177620294053

namespace A063453

/-- `A000203(A007947(n+1)²)*A023900(n+1)` -/
def P10987428177620294053.Spec : Prop :=
  ∀ n, P10987428177620294053.a n = A063453 (n + 1)

end A063453

/-!
# A063454: Number of solutions to x^3 + y^3 = z^3 mod n.

The programs for A063454, there is no canonical definition to state claims against.
-/

/-! ## A063454.P4336547053711585630

`A288104(A187829(n+1))`
-/

namespace A063454.P4336547053711585630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288104 (A187829 (n + 1)).toNat

end

end A063454.P4336547053711585630

/-! ## A063454.P4600589338636856326

`A056926(A288104(n+1)²)`
-/

namespace A063454.P4600589338636856326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056926 (A288104 (n + 1) ^ 2).toNat

end

end A063454.P4600589338636856326

/-! ## A063454.P1979674062365729575

`A157271(2*A288104(n+1))`
-/

namespace A063454.P1979674062365729575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157271 (2 * A288104 (n + 1)).toNat

end

end A063454.P1979674062365729575

/-! ## A063454.P4789118578674142549

`A106617(16*A288104(n+1))`
-/

namespace A063454.P4789118578674142549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106617 (16 * A288104 (n + 1)).toNat

end

end A063454.P4789118578674142549

/-! ## A063454.P16043992469405469351

`A288104(n+1)%A119300(n+1)`
-/

namespace A063454.P16043992469405469351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A288104 (n + 1)) (A119300 (n + 1))

end

end A063454.P16043992469405469351

/-!
# A063457: a(n) = floor(a(n-1)*(Pi-1)); a(1) = 1.

The programs for A063457, the canonical program `A063457.P10658367742645819765` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063457 has offset 1).

The definition of A063457 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(a(n-1)*(π-1))` (program `A063457.P10658367742645819765`, by `A063457.P10658367742645819765.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A063457.P10658367742645819765

`floor(a(n-1)*(π-1))` with `a(0)=1`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A063457

/-- `floor(a(n-1)*(π-1))` -/
def P10658367742645819765.Spec : Prop :=
  ∀ n, P10658367742645819765.a n = A063457 (n + 1)

theorem P10658367742645819765.correct : P10658367742645819765.Spec := by
  intro n
  simp only [A063457, Nat.add_sub_cancel]

end A063457

/-! ## A063457.P5209089439483015567

`-ceil((1-π)*a(n-1))` with `a(0)=1`
-/

namespace A063457.P5209089439483015567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  -⌈(1 - Real.pi) * (a (n - 1) : ℝ)⌉

end

end A063457.P5209089439483015567

namespace A063457

/-- `-ceil((1-π)*a(n-1))` -/
def P5209089439483015567.Spec : Prop :=
  ∀ n, P5209089439483015567.a n = A063457 (n + 1)

end A063457

/-! ## A063457.P13513378830282874214

`floor(2*a(n-1)*acos(0))-a(n-1)` with `a(0)=1`
-/

namespace A063457.P13513378830282874214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌊2 * ((a (n - 1) : ℝ) * Real.arccos (0 : ℝ))⌋ - a (n - 1)

end

end A063457.P13513378830282874214

namespace A063457

/-- `floor(2*a(n-1)*acos(0))-a(n-1)` -/
def P13513378830282874214.Spec : Prop :=
  ∀ n, P13513378830282874214.a n = A063457 (n + 1)

end A063457

/-! ## A063457.P17527846069830239475

`floor(2*a(n-1)*asin(1))-a(n-1)` with `a(0)=1`
-/

namespace A063457.P17527846069830239475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌊(2 * a (n - 1) : ℝ) * Real.arcsin (1 : ℝ)⌋ - a (n - 1)

end

end A063457.P17527846069830239475

namespace A063457

/-- `floor(2*a(n-1)*asin(1))-a(n-1)` -/
def P17527846069830239475.Spec : Prop :=
  ∀ n, P17527846069830239475.a n = A063457 (n + 1)

end A063457

/-!
# A063458: a(n) = floor(a(n-1)^(Pi-1)); a(1) = 2.

The programs for A063458, the canonical program `A063458.P17405332967880915097` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063458 has offset 1).

The definition of A063458 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(a(n-1)^(π-1))` (program `A063458.P17405332967880915097`, by `A063458.P17405332967880915097.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A063458.P17405332967880915097

`floor(a(n-1)^(π-1))` with `a(0)=2`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A063458

/-- `floor(a(n-1)^(π-1))` -/
def P17405332967880915097.Spec : Prop :=
  ∀ n, P17405332967880915097.a n = A063458 (n + 1)

theorem P17405332967880915097.correct : P17405332967880915097.Spec := by
  intro n
  simp only [A063458, Nat.add_sub_cancel]

end A063458

/-!
# A063459: A Beatty sequence: a(n) = floor(n*(Pi - 1)).

The programs for A063459, the canonical program `A063459.P17423234819915296512` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063459 has offset 0).

The definition of A063459 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A063459.P12500997570778053555

`floor(n*(π-1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A063459.P12500997570778053555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) * (Real.pi - 1)⌋

end

end A063459.P12500997570778053555

namespace A063459

/-- `floor(n*(π-1))` -/
def P12500997570778053555.Spec : Prop :=
  ∀ n, P12500997570778053555.a n = A063459 n

end A063459

/-! ## A063459.P17423234819915296512

`A022844(n)-n`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A063459

/-- `A022844(n)-n` -/
def P17423234819915296512.Spec : Prop :=
  ∀ n, P17423234819915296512.a n = A063459 n

theorem P17423234819915296512.correct : P17423234819915296512.Spec := by
  intro n
  simp only [A063459]

end A063459

/-! ## A063459.P17783736420390796262

`∑[runs[ceil(n/π)]-1]`
-/

namespace A063459.P17783736420390796262
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℝ) / Real.pi⌉

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n : ℕ) : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063459.P17783736420390796262

namespace A063459

/-- `∑[runs[ceil(n/π)]-1]` -/
def P17783736420390796262.Spec : Prop :=
  ∀ n, P17783736420390796262.a n = A063459 n

end A063459

/-! ## A063459.P148491013602349604

`floor(2*n*acos(0))-n`
-/

namespace A063459.P148491013602349604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 * n : ℝ) * Real.arccos (0 : ℝ)⌋ - (n : ℤ)

end

end A063459.P148491013602349604

namespace A063459

/-- `floor(2*n*acos(0))-n` -/
def P148491013602349604.Spec : Prop :=
  ∀ n, P148491013602349604.a n = A063459 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P148491013602349604.correct : P148491013602349604.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063459] [A063459.P148491013602349604.a, A063459.P17423234819915296512.a] [A022844, A022844.P11976428228251050705.a]

end A063459

/-! ## A063459.P13815875392970363105

`floor(2*n*asin(1))-n`
-/

namespace A063459.P13815875392970363105
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 * n : ℝ) * Real.arcsin (1 : ℝ)⌋ - (n : ℤ)

end

end A063459.P13815875392970363105

namespace A063459

/-- `floor(2*n*asin(1))-n` -/
def P13815875392970363105.Spec : Prop :=
  ∀ n, P13815875392970363105.a n = A063459 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13815875392970363105.correct : P13815875392970363105.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063459] [A063459.P13815875392970363105.a, A063459.P17423234819915296512.a] [A022844, A022844.P11976428228251050705.a]

end A063459

/-! ## A063459.P2109933262208042216

`floor(4*n*atan(1))-n`
-/

namespace A063459.P2109933262208042216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(4 * n : ℝ) * Real.arctan (1 : ℝ)⌋ - (n : ℤ)

end

end A063459.P2109933262208042216

namespace A063459

/-- `floor(4*n*atan(1))-n` -/
def P2109933262208042216.Spec : Prop :=
  ∀ n, P2109933262208042216.a n = A063459 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2109933262208042216.correct : P2109933262208042216.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063459] [A063459.P2109933262208042216.a, A063459.P17423234819915296512.a] [A022844, A022844.P11976428228251050705.a]

end A063459

/-! ## A063459.P14444455217135391429

`ceil(2*n*atan(2*n)-n)`
-/

namespace A063459.P14444455217135391429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(2 * n : ℝ) * Real.arctan (2 * n : ℝ) - (n : ℝ)⌉

end

end A063459.P14444455217135391429

namespace A063459

/-- `ceil(2*n*atan(2*n)-n)` -/
def P14444455217135391429.Spec : Prop :=
  ∀ n, P14444455217135391429.a n = A063459 n

end A063459

/-! ## A063459.P5779529091667821134

`A187320(n)+n`
-/

namespace A063459.P5779529091667821134
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187320 n + (n : ℤ)

end

end A063459.P5779529091667821134

namespace A063459

/-- `A187320(n)+n` -/
def P5779529091667821134.Spec : Prop :=
  ∀ n, P5779529091667821134.a n = A063459 n

end A063459

/-! ## A063459.P14229224162439464206

`4*n-A195125(n)`
-/

namespace A063459.P14229224162439464206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 * n : ℤ) - A195125 n

end

end A063459.P14229224162439464206

namespace A063459

/-- `4*n-A195125(n)` -/
def P14229224162439464206.Spec : Prop :=
  ∀ n, P14229224162439464206.a n = A063459 n

end A063459

/-! ## A063459.P6575330556344713479

`comp[A186544(n+1)]+n`
-/

namespace A063459.P6575330556344713479
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186544 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + n

end

end A063459.P6575330556344713479

namespace A063459

/-- `comp[A186544(n+1)]+n` -/
def P6575330556344713479.Spec : Prop :=
  ∀ n, (P6575330556344713479.a n : ℤ) = A063459 n

end A063459

/-! ## A063459.P8967595268438795526

`A004084(n+1)-(n+1)`
-/

namespace A063459.P8967595268438795526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004084 (n + 1) - (n + 1 : ℤ)

end

end A063459.P8967595268438795526

namespace A063459

/-- `A004084(n+1)-(n+1)` -/
def P8967595268438795526.Spec : Prop :=
  ∀ n, P8967595268438795526.a n = A063459 n

end A063459

/-! ## A063459.P17305235118964577126

`comp[A063460(n+1)]`
-/

namespace A063459.P17305235118964577126
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063460 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A063459.P17305235118964577126

namespace A063459

/-- `comp[A063460(n+1)]` -/
def P17305235118964577126.Spec : Prop :=
  ∀ n, (P17305235118964577126.a n : ℤ) = A063459 n

end A063459

/-! ## A063459.P9685736526478211584

`A140758(2*n)-n`
-/

namespace A063459.P9685736526478211584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140758 (2 * n) - (n : ℤ)

end

end A063459.P9685736526478211584

namespace A063459

/-- `A140758(2*n)-n` -/
def P9685736526478211584.Spec : Prop :=
  ∀ n, P9685736526478211584.a n = A063459 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9685736526478211584.correct : P9685736526478211584.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063459] [A063459.P9685736526478211584.a, A063459.P17423234819915296512.a] [A022844, A022844.P11976428228251050705.a, A140758, A140758.P12448805622776760400.a]

end A063459

/-! ## A063459.P16542239194713376008

`A028310(A121381(n)-n)-1`
-/

namespace A063459.P16542239194713376008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (A121381 n - (n : ℤ)).toNat - 1

end

end A063459.P16542239194713376008

namespace A063459

/-- `A028310(A121381(n)-n)-1` -/
def P16542239194713376008.Spec : Prop :=
  ∀ n, P16542239194713376008.a n = A063459 n

end A063459

/-! ## A063459.P8043708410086154613

`A274399(3*n)-n`
-/

namespace A063459.P8043708410086154613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274399 (3 * n) - (n : ℤ)

end

end A063459.P8043708410086154613

namespace A063459

/-- `A274399(3*n)-n` -/
def P8043708410086154613.Spec : Prop :=
  ∀ n, P8043708410086154613.a n = A063459 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8043708410086154613.correct : P8043708410086154613.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063459] [A063459.P8043708410086154613.a, A063459.P17423234819915296512.a] [A022844, A022844.P11976428228251050705.a, A274399, A274399.P16597808757634837479.a]

end A063459

/-! ## A063459.P8066937431659517321

`A004524(A132222(2*n))-n`
-/

namespace A063459.P8066937431659517321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004524 (A132222 (2 * n)).toNat - (n : ℤ)

end

end A063459.P8066937431659517321

namespace A063459

/-- `A004524(A132222(2*n))-n` -/
def P8066937431659517321.Spec : Prop :=
  ∀ n, P8066937431659517321.a n = A063459 n

end A063459

/-! ## A063459.P6107743108203176018

`A065033(A004082(n+1))-(n+1)`
-/

namespace A063459.P6107743108203176018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 (A004082 (n + 1)).toNat - (n + 1 : ℤ)

end

end A063459.P6107743108203176018

namespace A063459

/-- `A065033(A004082(n+1))-(n+1)` -/
def P6107743108203176018.Spec : Prop :=
  ∀ n, P6107743108203176018.a n = A063459 n

end A063459

/-! ## A063459.P14494982915931927731

`A002265(A038130(2*n))-n`
-/

namespace A063459.P14494982915931927731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 (A038130 (2 * n)).toNat - (n : ℤ)

end

end A063459.P14494982915931927731

namespace A063459

/-- `A002265(A038130(2*n))-n` -/
def P14494982915931927731.Spec : Prop :=
  ∀ n, P14494982915931927731.a n = A063459 n

end A063459

/-! ## A063459.P7738247081372361426

`lt[2, 3^cot(n+1)]-n`
-/

namespace A063459.P7738247081372361426
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (3 : ℝ) ^ (Real.cot (n + 1 : ℝ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℝ) < f2 j) n : ℤ) - (n : ℤ)

end

end A063459.P7738247081372361426

namespace A063459

/-- `lt[2, 3^cot(n+1)]-n` -/
def P7738247081372361426.Spec : Prop :=
  ∀ n, P7738247081372361426.a n = A063459 n

end A063459

/-! ## A063459.P7436431321613496843

`round(log(A077919(2*n)))`
-/

namespace A063459.P7436431321613496843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.log (A077919 (2 * n) : ℝ))

end

end A063459.P7436431321613496843

namespace A063459

/-- `round(log(A077919(2*n)))` -/
def P7436431321613496843.Spec : Prop :=
  ∀ n, P7436431321613496843.a n = A063459 n

end A063459

/-!
# A063460: A Beatty sequence: a(n) = floor(n * (Pi-1)/(Pi-2)).

The programs for A063460, the canonical program `A063460.P16489546421653422742` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063460 has offset 1).

The definition of A063460 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor((n+1)*(π-1)/(π-2))` (program `A063460.P16489546421653422742`, by `A063460.P16489546421653422742.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A063460.P16489546421653422742

`floor((n+1)*(π-1)/(π-2))`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A063460

/-- `floor((n+1)*(π-1)/(π-2))` -/
def P16489546421653422742.Spec : Prop :=
  ∀ n, P16489546421653422742.a n = A063460 (n + 1)

theorem P16489546421653422742.correct : P16489546421653422742.Spec := by
  intro n
  simp only [A063460, Nat.add_sub_cancel]

end A063460

/-! ## A063460.P16167924354294507582

`comp[∑[runs[ceil(n/π)]]-1-n]`
-/

namespace A063460.P16167924354294507582
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℝ) / Real.pi⌉

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - 1 - (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A063460.P16167924354294507582

namespace A063460

/-- `comp[∑[runs[ceil(n/π)]]-1-n]` -/
def P16167924354294507582.Spec : Prop :=
  ∀ n, (P16167924354294507582.a n : ℤ) = A063460 (n + 1)

end A063460

/-! ## A063460.P1211490939970236907

`comp[A063459(n)]`
-/

namespace A063460.P1211490939970236907
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063459 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A063460.P1211490939970236907

namespace A063460

/-- `comp[A063459(n)]` -/
def P1211490939970236907.Spec : Prop :=
  ∀ n, (P1211490939970236907.a n : ℤ) = A063460 (n + 1)

end A063460

/-! ## A063460.P15535246774662730250

`comp[A187320(n)+n]`
-/

namespace A063460.P15535246774662730250
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187320 n + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A063460.P15535246774662730250

namespace A063460

/-- `comp[A187320(n)+n]` -/
def P15535246774662730250.Spec : Prop :=
  ∀ n, (P15535246774662730250.a n : ℤ) = A063460 (n + 1)

end A063460

/-! ## A063460.P16433454074184003184

`comp[A022844(n)-n]`
-/

namespace A063460.P16433454074184003184
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022844 n - (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A063460.P16433454074184003184

namespace A063460

/-- `comp[A022844(n)-n]` -/
def P16433454074184003184.Spec : Prop :=
  ∀ n, (P16433454074184003184.a n : ℤ) = A063460 (n + 1)

end A063460

/-! ## A063460.P13642349344628740272

`comp[A184591(n+1)]+1`
-/

namespace A063460.P13642349344628740272
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184591 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A063460.P13642349344628740272

namespace A063460

/-- `comp[A184591(n+1)]+1` -/
def P13642349344628740272.Spec : Prop :=
  ∀ n, (P13642349344628740272.a n : ℤ) = A063460 (n + 1)

end A063460

/-! ## A063460.P16644243477025651804

`comp[A023443(floor((π-2)*n)+n)]+1`
-/

namespace A063460.P16644243477025651804
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (⌊(Real.pi - 2) * (n : ℝ)⌋ + (n : ℤ)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A063460.P16644243477025651804

namespace A063460

/-- `comp[A023443(floor((π-2)*n)+n)]+1` -/
def P16644243477025651804.Spec : Prop :=
  ∀ n, (P16644243477025651804.a n : ℤ) = A063460 (n + 1)

end A063460

/-! ## A063460.P1593493635362551318

`A140106(A108589(n+1)+n+3)`
-/

namespace A063460.P1593493635362551318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140106 (A108589 (n + 1) + (n + 3 : ℤ)).toNat

end

end A063460.P1593493635362551318

namespace A063460

/-- `A140106(A108589(n+1)+n+3)` -/
def P1593493635362551318.Spec : Prop :=
  ∀ n, P1593493635362551318.a n = A063460 (n + 1)

end A063460

/-! ## A063460.P6413095895889887885

`ceil(log(A158797(n)))+1`
-/

namespace A063460.P6413095895889887885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.log (A158797 n : ℝ)⌉ + 1

end

end A063460.P6413095895889887885

namespace A063460

/-- `ceil(log(A158797(n)))+1` -/
def P6413095895889887885.Spec : Prop :=
  ∀ n, P6413095895889887885.a n = A063460 (n + 1)

end A063460

/-! ## A063460.P5782237981016962260

`ceil(log(∑[A299164(2*(n+1))]))`
-/

namespace A063460.P5782237981016962260
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299164 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.log ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℝ)⌉

end

end A063460.P5782237981016962260

namespace A063460

/-- `ceil(log(∑[A299164(2*(n+1))]))` -/
def P5782237981016962260.Spec : Prop :=
  ∀ n, P5782237981016962260.a n = A063460 (n + 1)

end A063460

/-! ## A063460.P2184977511601184043

`∑[A014695(A181318(n))]`
-/

namespace A063460.P2184977511601184043
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014695 (A181318 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063460.P2184977511601184043

namespace A063460

/-- `∑[A014695(A181318(n))]` -/
def P2184977511601184043.Spec : Prop :=
  ∀ n, P2184977511601184043.a n = A063460 (n + 1)

end A063460

/-! ## A063460.P7199047949758989694

`∑[A014695(A051724(n)²)]`
-/

namespace A063460.P7199047949758989694
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014695 (A051724 n ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063460.P7199047949758989694

namespace A063460

/-- `∑[A014695(A051724(n)²)]` -/
def P7199047949758989694.Spec : Prop :=
  ∀ n, P7199047949758989694.a n = A063460 (n + 1)

end A063460

/-! ## A063460.P8886150613650765154

`∑[2-A240351(n²)]`
-/

namespace A063460.P8886150613650765154
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A240351 (n ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063460.P8886150613650765154

namespace A063460

/-- `∑[2-A240351(n²)]` -/
def P8886150613650765154.Spec : Prop :=
  ∀ n, P8886150613650765154.a n = A063460 (n + 1)

end A063460

/-!
# A063461: Primes of the form k^2 + prime(k) + 1.

The programs for A063461, there is no canonical definition to state claims against.
-/

/-! ## A063461.P2417815547348098876

`p?[A004232(n+1)+1]`
-/

namespace A063461.P2417815547348098876
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004232 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A063461.P2417815547348098876

/-! ## A063461.P11516254061590853051

`p?[A078916(n+1)+n²]`
-/

namespace A063461.P11516254061590853051
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078916 (n + 1) + (n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A063461.P11516254061590853051

/-! ## A063461.P3448166670937745945

`p?[A299763(n+1)+n²]`
-/

namespace A063461.P3448166670937745945
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299763 (n + 1) + (n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A063461.P3448166670937745945

/-! ## A063461.P17644194616535199418

`p?[A008864(n+1)+(n+1)²]`
-/

namespace A063461.P17644194616535199418
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008864 (n + 1) + ((n + 1) ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A063461.P17644194616535199418

/-! ## A063461.P465000185989355680

`p?[comp[A018252(n+1)]+n²+1]`
-/

namespace A063461.P465000185989355680
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n + (n ^ 2 + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A063461.P465000185989355680

/-! ## A063461.P7720869012165787994

`p?[(n+1)²+A000040(n+1)+1]`
-/

namespace A063461.P7720869012165787994
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) + (A000040 (n + 1) + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A063461.P7720869012165787994

/-! ## A063461.P13705406663247838448

`p?[(n+1)²+A040976(n+1)+3]`
-/

namespace A063461.P13705406663247838448
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) + (A040976 (n + 1) + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A063461.P13705406663247838448

/-! ## A063461.P6207265499282852261

`p?[(n+1)²+p?[A167171(n+1)]+1]`
-/

namespace A063461.P6207265499282852261
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167171 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) + (f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n) + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A063461.P6207265499282852261

/-! ## A063461.P9151819098350270875

`p?[A000203(A008578(n+1))+n²]`
-/

namespace A063461.P9151819098350270875
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A008578 (n + 1)).toNat + (n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A063461.P9151819098350270875

/-! ## A063461.P1192578383439051218

`p?[A069894(n)+A000040(2*n+1)]`
-/

namespace A063461.P1192578383439051218
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069894 n + A000040 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A063461.P1192578383439051218

/-!
# A063462: a(n) = n * last digit of n.

The programs for A063462, the canonical program `A063462.P14791275031351594588` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063462 has offset 0).

The definition of A063462 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A063462.P14791275031351594588

`n%10*n`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A063462

/-- `n%10*n` -/
def P14791275031351594588.Spec : Prop :=
  ∀ n, (P14791275031351594588.a n : ℤ) = A063462 n

theorem P14791275031351594588.correct : P14791275031351594588.Spec := by
  intro n
  simp only [A063462]

end A063462

/-! ## A063462.P27741709343998481

`n*A010879(n)`
-/

namespace A063462.P27741709343998481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A010879 n

end

end A063462.P27741709343998481

namespace A063462

/-- `n*A010879(n)` -/
def P27741709343998481.Spec : Prop :=
  ∀ n, P27741709343998481.a n = A063462 n

/-- Found by the tactic `unfold_references`. -/
theorem P27741709343998481.correct : P27741709343998481.Spec := by
  intro n
  simp only [A063462, Nat.add_sub_cancel, A063462.P27741709343998481.a, A063462.P14791275031351594588.a, A010879, A010879.P10561743211919002802.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A063462

/-! ## A063462.P245676904057373561

`(n-10*floor(n/10))*n`
-/

namespace A063462.P245676904057373561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 10 * ⌊(n : ℚ) / 10⌋) * (n : ℤ)

end

end A063462.P245676904057373561

namespace A063462

/-- `(n-10*floor(n/10))*n` -/
def P245676904057373561.Spec : Prop :=
  ∀ n, P245676904057373561.a n = A063462 n

end A063462

/-! ## A063462.P11830092747593571393

`n*A010889(n)-n`
-/

namespace A063462.P11830092747593571393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A010889 n - (n : ℤ)

end

end A063462.P11830092747593571393

namespace A063462

/-- `n*A010889(n)-n` -/
def P11830092747593571393.Spec : Prop :=
  ∀ n, P11830092747593571393.a n = A063462 n

/-- Found by the tactic `unfold_references`. -/
theorem P11830092747593571393.correct : P11830092747593571393.Spec := by
  intro n
  simp only [A063462, Nat.add_sub_cancel, A063462.P11830092747593571393.a, A063462.P14791275031351594588.a, A010889, A010889.P1573864007865661006.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A063462

/-! ## A063462.P16365789374249558423

`n²%A396948(n+3)`
-/

namespace A063462.P16365789374249558423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n ^ 2 : ℤ) (A396948 (n + 3))

end

end A063462.P16365789374249558423

namespace A063462

/-- `n²%A396948(n+3)` -/
def P16365789374249558423.Spec : Prop :=
  ∀ n, P16365789374249558423.a n = A063462 n

end A063462

/-! ## A063462.P14386302148180050088

`n²-n*A169932(n)`
-/

namespace A063462.P14386302148180050088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - (n : ℤ) * A169932 n

end

end A063462.P14386302148180050088

namespace A063462

/-- `n²-n*A169932(n)` -/
def P14386302148180050088.Spec : Prop :=
  ∀ n, P14386302148180050088.a n = A063462 n

/-- Found by the tactic `unfold_references`. -/
theorem P14386302148180050088.correct : P14386302148180050088.Spec := by
  intro n
  simp only [A063462, Nat.add_sub_cancel, A063462.P14386302148180050088.a, A063462.P14791275031351594588.a, A169932, A169932.P13000639427075025417.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A063462

/-! ## A063462.P2913768834953879956

`n²%A008706(A005843(n))`
-/

namespace A063462.P2913768834953879956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n ^ 2 : ℤ) (A008706 (A005843 n).toNat)

end

end A063462.P2913768834953879956

namespace A063462

/-- `n²%A008706(A005843(n))` -/
def P2913768834953879956.Spec : Prop :=
  ∀ n, P2913768834953879956.a n = A063462 n

end A063462

/-! ## A063462.P220526593278116676

`∑[A004273(n)]%A184418(A008574(n))`
-/

namespace A063462.P220526593278116676
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ j ∈ Finset.range (n + 1), f1 j) (A184418 (A008574 n).toNat)

end

end A063462.P220526593278116676

namespace A063462

/-- `∑[A004273(n)]%A184418(A008574(n))` -/
def P220526593278116676.Spec : Prop :=
  ∀ n, P220526593278116676.a n = A063462 n

end A063462

/-! ## A063462.P3931707557910302721

`(n^2)%A005843(A008706(n))`
-/

namespace A063462.P3931707557910302721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n ^ 2 : ℤ) (A005843 (A008706 n).toNat)

end

end A063462.P3931707557910302721

namespace A063462

/-- `(n^2)%A005843(A008706(n))` -/
def P3931707557910302721.Spec : Prop :=
  ∀ n, P3931707557910302721.a n = A063462 n

end A063462

/-!
# A063463: Squarefree numbers arising in A024110.

The programs for A063463, there is no canonical definition to state claims against.
-/

/-! ## A063463.P9853946106132185471

`A024110(A254960(2*n+1)+A001222(2*n+5))`
-/

namespace A063463.P9853946106132185471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024110 (A254960 (2 * n + 1) + A001222 (2 * n + 5)).toNat

end

end A063463.P9853946106132185471

/-!
# A063464: Numbers k such that omega(k) = omega(k+2), where omega(k) is the number of distinct prime divisors of k.

The programs for A063464, the canonical program `A063464.P10174242227482092936` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063464 has offset 1).

The definition of A063464 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A063464.P15426460065415585988

`A088070(1+n)-1`
-/

namespace A063464.P15426460065415585988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088070 (1 + n) - 1

end

end A063464.P15426460065415585988

namespace A063464

/-- `A088070(1+n)-1` -/
def P15426460065415585988.Spec : Prop :=
  ∀ n, P15426460065415585988.a n = A063464 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15426460065415585988.correct : P15426460065415585988.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063464] [A063464.P15426460065415585988.a, A063464.P10174242227482092936.f1, A063464.P10174242227482092936.f2, A063464.P10174242227482092936.a] [A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A088070, A088070.P18152770894034870490.a]

end A063464

/-! ## A063464.P2377829955856483236

`A115166(1+n)/2-1`
-/

namespace A063464.P2377829955856483236
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A115166 (1 + n) : ℚ) / 2 - 1

end

end A063464.P2377829955856483236

namespace A063464

/-- `A115166(1+n)/2-1` -/
def P2377829955856483236.Spec : Prop :=
  ∀ n, P2377829955856483236.a n = (A063464 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2377829955856483236.correct : P2377829955856483236.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063464] [A063464.P2377829955856483236.a, A063464.P10174242227482092936.f1, A063464.P10174242227482092936.f2, A063464.P10174242227482092936.a] [A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A115166, A115166.P6572969448976134513.a, A088070, A088070.P18152770894034870490.a]

end A063464

/-! ## A063464.P10174242227482092936

`eq[A001221(n+1), A001221(n+3)]+1`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A063464

/-- `eq[A001221(n+1), A001221(n+3)]+1` -/
def P10174242227482092936.Spec : Prop :=
  ∀ n, (P10174242227482092936.a n : ℤ) = A063464 (n + 1)

theorem P10174242227482092936.correct : P10174242227482092936.Spec := by
  intro n
  simp only [A063464, Nat.add_sub_cancel]

end A063464

/-! ## A063464.P4701340062243471246

`A020725(eq[A001221(n+1), A001221(n+3)])`
-/

namespace A063464.P4701340062243471246
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A063464.P4701340062243471246

namespace A063464

/-- `A020725(eq[A001221(n+1), A001221(n+3)])` -/
def P4701340062243471246.Spec : Prop :=
  ∀ n, P4701340062243471246.a n = A063464 (n + 1)

end A063464

/-! ## A063464.P9301255983798505383

`A023443(A088070(n+1))`
-/

namespace A063464.P9301255983798505383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A088070 (n + 1)).toNat

end

end A063464.P9301255983798505383

namespace A063464

/-- `A023443(A088070(n+1))` -/
def P9301255983798505383.Spec : Prop :=
  ∀ n, P9301255983798505383.a n = A063464 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9301255983798505383.correct : P9301255983798505383.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063464] [A063464.P9301255983798505383.a, A063464.P10174242227482092936.f1, A063464.P10174242227482092936.f2, A063464.P10174242227482092936.a] [A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A023443, A023443.P2966051066474347068.a, A088070, A088070.P18152770894034870490.a]

end A063464

/-! ## A063464.P6668423980244279259

`eq[A059957(n+2), A059957(n+1)]+1`
-/

namespace A063464.P6668423980244279259
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059957 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059957 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A063464.P6668423980244279259

namespace A063464

/-- `eq[A059957(n+2), A059957(n+1)]+1` -/
def P6668423980244279259.Spec : Prop :=
  ∀ n, (P6668423980244279259.a n : ℤ) = A063464 (n + 1)

end A063464

/-! ## A063464.P1084870426147148079

`eq[A001221(n+2), A001221(A028310(n))]`
-/

namespace A063464.P1084870426147148079
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A063464.P1084870426147148079

namespace A063464

/-- `eq[A001221(n+2), A001221(A028310(n))]` -/
def P1084870426147148079.Spec : Prop :=
  ∀ n, (P1084870426147148079.a n : ℤ) = A063464 (n + 1)

end A063464

/-! ## A063464.P6121713472678436094

`eq[A001221(n+2), A001221(A257088(n))]`
-/

namespace A063464.P6121713472678436094
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A257088 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A063464.P6121713472678436094

namespace A063464

/-- `eq[A001221(n+2), A001221(A257088(n))]` -/
def P6121713472678436094.Spec : Prop :=
  ∀ n, (P6121713472678436094.a n : ℤ) = A063464 (n + 1)

end A063464

/-! ## A063464.P5172450831076669822

`eq[A292586(n+2), A292586(A028310(n))]`
-/

namespace A063464.P5172450831076669822
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292586 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292586 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A063464.P5172450831076669822

namespace A063464

/-- `eq[A292586(n+2), A292586(A028310(n))]` -/
def P5172450831076669822.Spec : Prop :=
  ∀ n, (P5172450831076669822.a n : ℤ) = A063464 (n + 1)

end A063464

/-! ## A063464.P6959139540639797996

`eq[A292586(n+2), A292586(A257088(n))]`
-/

namespace A063464.P6959139540639797996
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292586 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292586 (A257088 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A063464.P6959139540639797996

namespace A063464

/-- `eq[A292586(n+2), A292586(A257088(n))]` -/
def P6959139540639797996.Spec : Prop :=
  ∀ n, (P6959139540639797996.a n : ℤ) = A063464 (n + 1)

end A063464

/-! ## A063464.P1564357896221727835

`A046667(A115166(n+1))`
-/

namespace A063464.P1564357896221727835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046667 (A115166 (n + 1)).toNat

end

end A063464.P1564357896221727835

namespace A063464

/-- `A046667(A115166(n+1))` -/
def P1564357896221727835.Spec : Prop :=
  ∀ n, P1564357896221727835.a n = A063464 (n + 1)

end A063464

/-! ## A063464.P1241820409391075865

`A004524(A115166(n+1)-1)`
-/

namespace A063464.P1241820409391075865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004524 (A115166 (n + 1) - 1).toNat

end

end A063464.P1241820409391075865

namespace A063464

/-- `A004524(A115166(n+1)-1)` -/
def P1241820409391075865.Spec : Prop :=
  ∀ n, P1241820409391075865.a n = A063464 (n + 1)

end A063464

/-! ## A063464.P1008038105281861607

`A029578(A115166(n+1)-2)`
-/

namespace A063464.P1008038105281861607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029578 (A115166 (n + 1) - 2).toNat

end

end A063464.P1008038105281861607

namespace A063464

/-- `A029578(A115166(n+1)-2)` -/
def P1008038105281861607.Spec : Prop :=
  ∀ n, P1008038105281861607.a n = A063464 (n + 1)

end A063464

/-! ## A063464.P6307040717704975549

`A110654(A115166(n+1)-2)`
-/

namespace A063464.P6307040717704975549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (A115166 (n + 1) - 2).toNat

end

end A063464.P6307040717704975549

namespace A063464

/-- `A110654(A115166(n+1)-2)` -/
def P6307040717704975549.Spec : Prop :=
  ∀ n, P6307040717704975549.a n = A063464 (n + 1)

end A063464

/-! ## A063464.P8754835028002323549

`eq[A001221(A065033(2*n)), A001221(n+2)]`
-/

namespace A063464.P8754835028002323549
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A065033 (2 * n)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A063464.P8754835028002323549

namespace A063464

/-- `eq[A001221(A065033(2*n)), A001221(n+2)]` -/
def P8754835028002323549.Spec : Prop :=
  ∀ n, (P8754835028002323549.a n : ℤ) = A063464 (n + 1)

end A063464

/-! ## A063464.P7234212124818237865

`eq[A001221(A123108(2*n)), A001221(n+2)]`
-/

namespace A063464.P7234212124818237865
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A123108 (2 * n)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A063464.P7234212124818237865

namespace A063464

/-- `eq[A001221(A123108(2*n)), A001221(n+2)]` -/
def P7234212124818237865.Spec : Prop :=
  ∀ n, (P7234212124818237865.a n : ℤ) = A063464 (n + 1)

end A063464

/-!
# A063465: Number k such that omega(k) = omega(k+3), where omega(k) is the number of distinct prime divisors of k.

The programs for A063465, the canonical program `A063465.P17812004218641518589` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063465 has offset 1).

The definition of A063465 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A063465.P17812004218641518589

`eq[A001221(4+n), A001221(n+1)]+1`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A063465

/-- `eq[A001221(4+n), A001221(n+1)]+1` -/
def P17812004218641518589.Spec : Prop :=
  ∀ n, (P17812004218641518589.a n : ℤ) = A063465 (n + 1)

theorem P17812004218641518589.correct : P17812004218641518589.Spec := by
  intro n
  simp only [A063465, Nat.add_sub_cancel]

end A063465

/-! ## A063465.P10566068639073922476

`eq[A297155(n+2), A297155(n+5)]+2`
-/

namespace A063465.P10566068639073922476
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297155 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297155 (n + 5)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 2

end

end A063465.P10566068639073922476

namespace A063465

/-- `eq[A297155(n+2), A297155(n+5)]+2` -/
def P10566068639073922476.Spec : Prop :=
  ∀ n, (P10566068639073922476.a n : ℤ) = A063465 (n + 1)

end A063465

/-! ## A063465.P11470080530268285990

`eq[A001221(n+3), A001221(A028310(n))]`
-/

namespace A063465.P11470080530268285990
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A063465.P11470080530268285990

namespace A063465

/-- `eq[A001221(n+3), A001221(A028310(n))]` -/
def P11470080530268285990.Spec : Prop :=
  ∀ n, (P11470080530268285990.a n : ℤ) = A063465 (n + 1)

end A063465

/-! ## A063465.P10186705886897437686

`A020725(eq[A001221(n+1), A001221(n+4)])`
-/

namespace A063465.P10186705886897437686
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A063465.P10186705886897437686

namespace A063465

/-- `A020725(eq[A001221(n+1), A001221(n+4)])` -/
def P10186705886897437686.Spec : Prop :=
  ∀ n, P10186705886897437686.a n = A063465 (n + 1)

end A063465

/-! ## A063465.P13508392817114869690

`eq[A001222(∏{p}[n, #]), A001221(n+3)]`
-/

namespace A063465.P13508392817114869690
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (∏ p ∈ Nat.primeFactors (f2 n), p)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (n + 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f3 j) n

end

end A063465.P13508392817114869690

namespace A063465

/-- `eq[A001222(∏{p}[n, #]), A001221(n+3)]` -/
def P13508392817114869690.Spec : Prop :=
  ∀ n, (P13508392817114869690.a n : ℤ) = A063465 (n + 1)

end A063465

/-! ## A063465.P7886340750535029048

`eq[A034444(n+1), A034444(n+4)]+1`
-/

namespace A063465.P7886340750535029048
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034444 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034444 (n + 4)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A063465.P7886340750535029048

namespace A063465

/-- `eq[A034444(n+1), A034444(n+4)]+1` -/
def P7886340750535029048.Spec : Prop :=
  ∀ n, (P7886340750535029048.a n : ℤ) = A063465 (n + 1)

end A063465

/-! ## A063465.P10779574833319275783

`eq[A007875(n+2), A007875(n+5)]+2`
-/

namespace A063465.P10779574833319275783
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007875 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007875 (n + 5)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 2

end

end A063465.P10779574833319275783

namespace A063465

/-- `eq[A007875(n+2), A007875(n+5)]+2` -/
def P10779574833319275783.Spec : Prop :=
  ∀ n, (P10779574833319275783.a n : ℤ) = A063465 (n + 1)

end A063465

/-! ## A063465.P1816956492611125085

`eq[A333175(n+2), A333175(n+5)]+2`
-/

namespace A063465.P1816956492611125085
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333175 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333175 (n + 5)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 2

end

end A063465.P1816956492611125085

namespace A063465

/-- `eq[A333175(n+2), A333175(n+5)]+2` -/
def P1816956492611125085.Spec : Prop :=
  ∀ n, (P1816956492611125085.a n : ℤ) = A063465 (n + 1)

end A063465

/-!
# A063466: Numbers k such that 2*phi(k) + 8 = sigma(k).

The programs for A063466, the canonical program `A063466.P11095662545612657757` is in `Seq.B005.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063466 has offset 1).

The definition of A063466 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 859 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A063466.P1628500895720860824

`∩[A015793(n+1), A280862(n+1)]`
-/

namespace A063466.P1628500895720860824
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015793 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280862 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A063466.P1628500895720860824

namespace A063466

/-- `∩[A015793(n+1), A280862(n+1)]` -/
def P1628500895720860824.Spec : Prop :=
  ∀ n, (P1628500895720860824.a n : ℤ) = A063466 (n + 1)

end A063466

/-! ## A063466.P8595893017217535673

`∩[A015793(n+1), A296205(n+1)]`
-/

namespace A063466.P8595893017217535673
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015793 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296205 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A063466.P8595893017217535673

namespace A063466

/-- `∩[A015793(n+1), A296205(n+1)]` -/
def P8595893017217535673.Spec : Prop :=
  ∀ n, (P8595893017217535673.a n : ℤ) = A063466 (n + 1)

end A063466

/-! ## A063466.P11095662545612657757

`eq[n+9, A324048(n+1)]+1`

The canonical program, it is in `Seq.B005.C000`.
-/

namespace A063466

/-- `eq[n+9, A324048(n+1)]+1` -/
def P11095662545612657757.Spec : Prop :=
  ∀ n, (P11095662545612657757.a n : ℤ) = A063466 (n + 1)

theorem P11095662545612657757.correct : P11095662545612657757.Spec := by
  intro n
  simp only [A063466, Nat.add_sub_cancel]

end A063466

/-! ## A063466.P11097978311139823746

`A153152(eq[n+9, A324048(n+1)])`
-/

namespace A063466.P11097978311139823746
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324048 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153152 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A063466.P11097978311139823746

namespace A063466

/-- `A153152(eq[n+9, A324048(n+1)])` -/
def P11097978311139823746.Spec : Prop :=
  ∀ n, P11097978311139823746.a n = A063466 (n + 1)

end A063466

/-! ## A063466.P15452852065045655396

`∩[A015793(n+1), A364728(n+1)]`
-/

namespace A063466.P15452852065045655396
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015793 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364728 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A063466.P15452852065045655396

namespace A063466

/-- `∩[A015793(n+1), A364728(n+1)]` -/
def P15452852065045655396.Spec : Prop :=
  ∀ n, (P15452852065045655396.a n : ℤ) = A063466 (n + 1)

end A063466

/-! ## A063466.P3535375761818712238

`∩[A015793(n+1), A048242(n+1)]`
-/

namespace A063466.P3535375761818712238
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015793 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048242 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A063466.P3535375761818712238

namespace A063466

/-- `∩[A015793(n+1), A048242(n+1)]` -/
def P3535375761818712238.Spec : Prop :=
  ∀ n, (P3535375761818712238.a n : ℤ) = A063466 (n + 1)

end A063466

/-! ## A063466.P7503858160072361430

`∩[A015793(n+1), A283550(n+1)]`
-/

namespace A063466.P7503858160072361430
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015793 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283550 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A063466.P7503858160072361430

namespace A063466

/-- `∩[A015793(n+1), A283550(n+1)]` -/
def P7503858160072361430.Spec : Prop :=
  ∀ n, (P7503858160072361430.a n : ℤ) = A063466 (n + 1)

end A063466

/-! ## A063466.P5731723978380929505

`∩[A015793(n+1), A368007(n+1)]`
-/

namespace A063466.P5731723978380929505
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015793 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368007 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A063466.P5731723978380929505

namespace A063466

/-- `∩[A015793(n+1), A368007(n+1)]` -/
def P5731723978380929505.Spec : Prop :=
  ∀ n, (P5731723978380929505.a n : ℤ) = A063466 (n + 1)

end A063466

/-!
# A063468: Number of Pythagorean triples in the range [1..n], i.e., the number of integer solutions to x^2 + y^2 = z^2 with 1 <= x,y,z <= n.

The programs for A063468, the canonical program `A063468.P15347473074005438293` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063468 has offset 1).

The definition of A063468 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A063468.P15111060363190197668

`∑[A256452(1+n)-1]`
-/

namespace A063468.P15111060363190197668
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256452 (1 + n) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063468.P15111060363190197668

namespace A063468

/-- `∑[A256452(1+n)-1]` -/
def P15111060363190197668.Spec : Prop :=
  ∀ n, P15111060363190197668.a n = A063468 (n + 1)

end A063468

/-! ## A063468.P1765310481472978100

`2*∑[A046080(1+n)]`
-/

namespace A063468.P1765310481472978100
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046080 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A063468.P1765310481472978100

namespace A063468

/-- `2*∑[A046080(1+n)]` -/
def P1765310481472978100.Spec : Prop :=
  ∀ n, P1765310481472978100.a n = A063468 (n + 1)

end A063468

/-! ## A063468.P1149542822488486307

`∑[xor(1, A256452(n+1))]`
-/

namespace A063468.P1149542822488486307
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A256452 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063468.P1149542822488486307

namespace A063468

/-- `∑[xor(1, A256452(n+1))]` -/
def P1149542822488486307.Spec : Prop :=
  ∀ n, P1149542822488486307.a n = A063468 (n + 1)

end A063468

/-! ## A063468.P9799579236153338511

`2*∑[A063014(n+1)-1]`
-/

namespace A063468.P9799579236153338511
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063014 (n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A063468.P9799579236153338511

namespace A063468

/-- `2*∑[A063014(n+1)-1]` -/
def P9799579236153338511.Spec : Prop :=
  ∀ n, P9799579236153338511.a n = A063468 (n + 1)

end A063468

/-! ## A063468.P4893328309272203495

`∑[A005843(A046080(n+1))]`
-/

namespace A063468.P4893328309272203495
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A046080 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063468.P4893328309272203495

namespace A063468

/-- `∑[A005843(A046080(n+1))]` -/
def P4893328309272203495.Spec : Prop :=
  ∀ n, P4893328309272203495.a n = A063468 (n + 1)

end A063468

/-! ## A063468.P15347473074005438293

`∑[A092147(A000265(n+1))]`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A063468

/-- `∑[A092147(A000265(n+1))]` -/
def P15347473074005438293.Spec : Prop :=
  ∀ n, P15347473074005438293.a n = A063468 (n + 1)

theorem P15347473074005438293.correct : P15347473074005438293.Spec := by
  intro n
  simp only [A063468, Nat.add_sub_cancel]

end A063468

/-! ## A063468.P3830945540875901969

`∑[A004442(A256452(n+1))]`
-/

namespace A063468.P3830945540875901969
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004442 (A256452 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063468.P3830945540875901969

namespace A063468

/-- `∑[A004442(A256452(n+1))]` -/
def P3830945540875901969.Spec : Prop :=
  ∀ n, P3830945540875901969.a n = A063468 (n + 1)

end A063468

/-! ## A063468.P7374724405220736506

`∑[A000265(A046109(n+1))-1]`
-/

namespace A063468.P7374724405220736506
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (A046109 (n + 1)).toNat - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063468.P7374724405220736506

namespace A063468

/-- `∑[A000265(A046109(n+1))-1]` -/
def P7374724405220736506.Spec : Prop :=
  ∀ n, P7374724405220736506.a n = A063468 (n + 1)

end A063468

/-! ## A063468.P2782716880425079893

`2*(A224921(n+1)+A046080(n+1))`
-/

namespace A063468.P2782716880425079893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A224921 (n + 1) + A046080 (n + 1))

end

end A063468.P2782716880425079893

namespace A063468

/-- `2*(A224921(n+1)+A046080(n+1))` -/
def P2782716880425079893.Spec : Prop :=
  ∀ n, P2782716880425079893.a n = A063468 (n + 1)

end A063468

/-! ## A063468.P5663148343309797292

`2*A224921(2+n)`
-/

namespace A063468.P5663148343309797292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A224921 (2 + n)

end

end A063468.P5663148343309797292

namespace A063468

/-- `2*A224921(2+n)` -/
def P5663148343309797292.Spec : Prop :=
  ∀ n, P5663148343309797292.a n = A063468 (n + 1)

end A063468

/-! ## A063468.P9104876088104132020

`A224921(n+2)+A224921(n+2)`
-/

namespace A063468.P9104876088104132020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224921 (n + 2) + A224921 (n + 2)

end

end A063468.P9104876088104132020

namespace A063468

/-- `A224921(n+2)+A224921(n+2)` -/
def P9104876088104132020.Spec : Prop :=
  ∀ n, P9104876088104132020.a n = A063468 (n + 1)

end A063468

/-! ## A063468.P1251544485341085173

`A005843(A224921(n+2))`
-/

namespace A063468.P1251544485341085173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A224921 (n + 2)).toNat

end

end A063468.P1251544485341085173

namespace A063468

/-- `A005843(A224921(n+2))` -/
def P1251544485341085173.Spec : Prop :=
  ∀ n, P1251544485341085173.a n = A063468 (n + 1)

end A063468

/-! ## A063468.P8738826032113598029

`∑[A338939(2*(n+1))-1]`
-/

namespace A063468.P8738826032113598029
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338939 (2 * (n + 1)) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063468.P8738826032113598029

namespace A063468

/-- `∑[A338939(2*(n+1))-1]` -/
def P8738826032113598029.Spec : Prop :=
  ∀ n, P8738826032113598029.a n = A063468 (n + 1)

end A063468

/-! ## A063468.P13035891577682427910

`∑[2*A328712(2*(n+1))]`
-/

namespace A063468.P13035891577682427910
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A328712 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063468.P13035891577682427910

namespace A063468

/-- `∑[2*A328712(2*(n+1))]` -/
def P13035891577682427910.Spec : Prop :=
  ∀ n, P13035891577682427910.a n = A063468 (n + 1)

end A063468

/-! ## A063468.P1299554134479417220

`∑[A001222((2^A046080(n+1))²)]`
-/

namespace A063468.P1299554134479417220
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (SequenceMachineLib.roundAway (((2 : ℚ) ^ (A046080 (n + 1) : ℤ)) ^ 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063468.P1299554134479417220

namespace A063468

/-- `∑[A001222((2^A046080(n+1))²)]` -/
def P1299554134479417220.Spec : Prop :=
  ∀ n, P1299554134479417220.a n = A063468 (n + 1)

end A063468

/-! ## A063468.P16314785916175149942

`A211636(n+1)-A211637(n+1)`
-/

namespace A063468.P16314785916175149942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211636 (n + 1) - A211637 (n + 1)

end

end A063468.P16314785916175149942

namespace A063468

/-- `A211636(n+1)-A211637(n+1)` -/
def P16314785916175149942.Spec : Prop :=
  ∀ n, P16314785916175149942.a n = A063468 (n + 1)

end A063468

/-! ## A063468.P10133506413055904499

`A211634(n+1)-A211635(n+1)`
-/

namespace A063468.P10133506413055904499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211634 (n + 1) - A211635 (n + 1)

end

end A063468.P10133506413055904499

namespace A063468

/-- `A211634(n+1)-A211635(n+1)` -/
def P10133506413055904499.Spec : Prop :=
  ∀ n, P10133506413055904499.a n = A063468 (n + 1)

end A063468

/-! ## A063468.P2263895993083845168

`∑[A000005(A170818(n+1)²)-1]`
-/

namespace A063468.P2263895993083845168
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A170818 (n + 1) ^ 2).toNat - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063468.P2263895993083845168

namespace A063468

/-- `∑[A000005(A170818(n+1)²)-1]` -/
def P2263895993083845168.Spec : Prop :=
  ∀ n, P2263895993083845168.a n = A063468 (n + 1)

end A063468

/-! ## A063468.P289438231622625836

`∑[2*A025426((n+1)²)]`
-/

namespace A063468.P289438231622625836
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025426 ((n + 1) ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063468.P289438231622625836

namespace A063468

/-- `∑[2*A025426((n+1)²)]` -/
def P289438231622625836.Spec : Prop :=
  ∀ n, P289438231622625836.a n = A063468 (n + 1)

end A063468

/-! ## A063468.P5407199248560474180

`∑[A063725((n+1)²)]`
-/

namespace A063468.P5407199248560474180
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063725 ((n + 1) ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063468.P5407199248560474180

namespace A063468

/-- `∑[A063725((n+1)²)]` -/
def P5407199248560474180.Spec : Prop :=
  ∀ n, P5407199248560474180.a n = A063468 (n + 1)

end A063468

/-!
# A063469: Numbers n such that tau(n)*3 = phi(n).

The programs for A063469, there is no canonical definition to state claims against.
-/

/-! ## A063469.P1262583304025477866

`A378089(A296757(n+1))`
-/

namespace A063469.P1262583304025477866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378089 (A296757 (n + 1)).toNat

end

end A063469.P1262583304025477866

/-!
# A063470: Numbers n such that tau(n)*4 = phi(n).

The programs for A063470, there is no canonical definition to state claims against.
-/

/-! ## A063470.P6294168876144235762

`A378089(A034067(n+1))`
-/

namespace A063470.P6294168876144235762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378089 (A034067 (n + 1)).toNat

end

end A063470.P6294168876144235762

/-! ## A063470.P8039696369942046579

`eq[A145154(n), A384710(n)]`
-/

namespace A063470.P8039696369942046579
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145154 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384710 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A063470.P8039696369942046579

/-! ## A063470.P1804378586318649373

`eq[A000010(n+1), A145154(n+1)]+1`
-/

namespace A063470.P1804378586318649373
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145154 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A063470.P1804378586318649373

/-! ## A063470.P13637144746894565717

`eq[A062011(n+1), A092502(n+1)]+1`
-/

namespace A063470.P13637144746894565717
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062011 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092502 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A063470.P13637144746894565717

/-! ## A063470.P6338923319942688839

`eq[A000010(n+1)/4, A000005(n+1)]+1`
-/

namespace A063470.P6338923319942688839
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000010 (n + 1) : ℚ) / 4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (f2 j : ℚ)) n + 1

end

end A063470.P6338923319942688839

/-!
# A063472: Primes of the form 666*k - 1.

The programs for A063472, the canonical program `A063472.P15172457332249542488` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063472 has offset 1).

The definition of A063472 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A063472.anchor (n : ℕ) (hn : 1 ≤ n) : A063472 n = (Nat.nth (fun p => p.Prime ∧ p % 666 = 665) (n - 1) : ℤ)` in `Proof.A063.A063472`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A063472.P15172457332249542488

`p?[9*37*n-1]`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A063472

/-- `p?[9*37*n-1]` -/
def P15172457332249542488.Spec : Prop :=
  ∀ n, P15172457332249542488.a n = A063472 (n + 1)

theorem P15172457332249542488.correct : P15172457332249542488.Spec := by
  intro n
  simp only [A063472, Nat.add_sub_cancel]

end A063472

/-! ## A063472.P1868730400881019318

`∩[A061242(n+1), A142145(n+1)]`
-/

namespace A063472.P1868730400881019318
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061242 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142145 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A063472.P1868730400881019318

namespace A063472

/-- `∩[A061242(n+1), A142145(n+1)]` -/
def P1868730400881019318.Spec : Prop :=
  ∀ n, (P1868730400881019318.a n : ℤ) = A063472 (n + 1)

end A063472

/-! ## A063472.P9239527281516226746

`∩[9*37*n-1, A000040(n+1)]`
-/

namespace A063472.P9239527281516226746
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (9 * (37 * n) : ℤ) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A063472.P9239527281516226746

namespace A063472

/-- `∩[9*37*n-1, A000040(n+1)]` -/
def P9239527281516226746.Spec : Prop :=
  ∀ n, (P9239527281516226746.a n : ℤ) = A063472 (n + 1)

end A063472

/-!
# A063473: a(n) = M(2*n-1), where M(n) is Mertens's function (A002321): Sum_{k=1..n} mu(k), where mu = Moebius function (A008683).

The programs for A063473, the canonical program `A063473.P11387380042524476190` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063473 has offset 1).

The definition of A063473 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A063473.P11387380042524476190

`A181587(Δ[n²])`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A063473

/-- `A181587(Δ[n²])` -/
def P11387380042524476190.Spec : Prop :=
  ∀ n, P11387380042524476190.a n = A063473 (n + 1)

theorem P11387380042524476190.correct : P11387380042524476190.Spec := by
  intro n
  simp only [A063473, Nat.add_sub_cancel]

end A063473

/-! ## A063473.P14503034666287693812

`A008683(2*n+1)+A008683(2*n)+a(n-1)` with `a(0)=1`
-/

namespace A063473.P14503034666287693812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A008683 (2 * n + 1) + (A008683 (2 * n) + a (n - 1))

end

end A063473.P14503034666287693812

namespace A063473

/-- `A008683(2*n+1)+A008683(2*n)+a(n-1)` -/
def P14503034666287693812.Spec : Prop :=
  ∀ n, P14503034666287693812.a n = A063473 (n + 1)

end A063473

/-! ## A063473.P10513203381402455332

`A002321(Δ[n²])`
-/

namespace A063473.P10513203381402455332
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002321 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A063473.P10513203381402455332

namespace A063473

/-- `A002321(Δ[n²])` -/
def P10513203381402455332.Spec : Prop :=
  ∀ n, P10513203381402455332.a n = A063473 (n + 1)

end A063473

/-! ## A063473.P2673563992276717388

`A143443(2*n+1)/Δ[n²]`
-/

namespace A063473.P2673563992276717388
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A143443 (2 * n + 1) : ℚ) / ((f1 (n + 1) : ℤ) - (f1 n : ℤ) : ℚ)

end

end A063473.P2673563992276717388

namespace A063473

/-- `A143443(2*n+1)/Δ[n²]` -/
def P2673563992276717388.Spec : Prop :=
  ∀ n, P2673563992276717388.a n = (A063473 (n + 1) : ℚ)

end A063473

/-! ## A063473.P6032910717509400098

`A002321(2*(n+1))-A008683(2*(n+1))`
-/

namespace A063473.P6032910717509400098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002321 (2 * (n + 1)) - A008683 (2 * (n + 1))

end

end A063473.P6032910717509400098

namespace A063473

/-- `A002321(2*(n+1))-A008683(2*(n+1))` -/
def P6032910717509400098.Spec : Prop :=
  ∀ n, P6032910717509400098.a n = A063473 (n + 1)

end A063473

/-! ## A063473.P1590586005230795065

`A000196(2*n+1)-A059572(2*n+1)`
-/

namespace A063473.P1590586005230795065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (2 * n + 1) - A059572 (2 * n + 1)

end

end A063473.P1590586005230795065

namespace A063473

/-- `A000196(2*n+1)-A059572(2*n+1)` -/
def P1590586005230795065.Spec : Prop :=
  ∀ n, P1590586005230795065.a n = A063473 (n + 1)

end A063473

/-! ## A063473.P13303316617703143015

`A088004(2*n+1)-A000720(2*n+1)`
-/

namespace A063473.P13303316617703143015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088004 (2 * n + 1) - A000720 (2 * n + 1)

end

end A063473.P13303316617703143015

namespace A063473

/-- `A088004(2*n+1)-A000720(2*n+1)` -/
def P13303316617703143015.Spec : Prop :=
  ∀ n, P13303316617703143015.a n = A063473 (n + 1)

end A063473

/-! ## A063473.P9372391731689933649

`A070548(2*n+1)-A070549(2*n+1)`
-/

namespace A063473.P9372391731689933649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070548 (2 * n + 1) - A070549 (2 * n + 1)

end

end A063473.P9372391731689933649

namespace A063473

/-- `A070548(2*n+1)-A070549(2*n+1)` -/
def P9372391731689933649.Spec : Prop :=
  ∀ n, P9372391731689933649.a n = A063473 (n + 1)

end A063473

/-! ## A063473.P10894156161013694786

`A174787(2*n+1)-A174788(2*n+1)`
-/

namespace A063473.P10894156161013694786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174787 (2 * n + 1) - A174788 (2 * n + 1)

end

end A063473.P10894156161013694786

namespace A063473

/-- `A174787(2*n+1)-A174788(2*n+1)` -/
def P10894156161013694786.Spec : Prop :=
  ∀ n, P10894156161013694786.a n = A063473 (n + 1)

end A063473

/-! ## A063473.P12951387674993959514

`A162459(2*n+1)/A000079(n)²`
-/

namespace A063473.P12951387674993959514
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A162459 (2 * n + 1) : ℚ) / (A000079 n ^ 2 : ℚ)

end

end A063473.P12951387674993959514

namespace A063473

/-- `A162459(2*n+1)/A000079(n)²` -/
def P12951387674993959514.Spec : Prop :=
  ∀ n, P12951387674993959514.a n = (A063473 (n + 1) : ℚ)

end A063473

/-! ## A063473.P8430397260214856533

`A162459(2*n+1)/A000079(2*n)`
-/

namespace A063473.P8430397260214856533
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A162459 (2 * n + 1) : ℚ) / (A000079 (2 * n) : ℚ)

end

end A063473.P8430397260214856533

namespace A063473

/-- `A162459(2*n+1)/A000079(2*n)` -/
def P8430397260214856533.Spec : Prop :=
  ∀ n, P8430397260214856533.a n = (A063473 (n + 1) : ℚ)

end A063473

/-!
# A063474: Half totient of 2^n+1.

The programs for A063474, the canonical program `A063474.P1256532106464464767` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063474 has offset 1).

The definition of A063474 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A063474.P12535124962641875160

`A000010(2^(n+1)+1)/2`
-/

namespace A063474.P12535124962641875160
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000010 (2 ^ (n + 1) + 1) : ℚ) / 2

end

end A063474.P12535124962641875160

namespace A063474

/-- `A000010(2^(n+1)+1)/2` -/
def P12535124962641875160.Spec : Prop :=
  ∀ n, P12535124962641875160.a n = (A063474 (n + 1) : ℚ)

end A063474

/-! ## A063474.P1256532106464464767

`A023022(A000051(n+1))`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A063474

/-- `A023022(A000051(n+1))` -/
def P1256532106464464767.Spec : Prop :=
  ∀ n, P1256532106464464767.a n = A063474 (n + 1)

theorem P1256532106464464767.correct : P1256532106464464767.Spec := by
  intro n
  simp only [A063474, Nat.add_sub_cancel]

end A063474

/-! ## A063474.P185314369021761438

`(n+1)*A069925(n+1)`
-/

namespace A063474.P185314369021761438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A069925 (n + 1)

end

end A063474.P185314369021761438

namespace A063474

/-- `(n+1)*A069925(n+1)` -/
def P185314369021761438.Spec : Prop :=
  ∀ n, P185314369021761438.a n = A063474 (n + 1)

end A063474

/-! ## A063474.P7903833019885389035

`A053285(n+1)/2`
-/

namespace A063474.P7903833019885389035
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A053285 (n + 1) : ℚ) / 2

end

end A063474.P7903833019885389035

namespace A063474

/-- `A053285(n+1)/2` -/
def P7903833019885389035.Spec : Prop :=
  ∀ n, P7903833019885389035.a n = (A063474 (n + 1) : ℚ)

end A063474

/-! ## A063474.P16443077096974778725

`Δ[∑[A053285(n)]/2]`
-/

namespace A063474.P16443077096974778725
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053285 n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℤ) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A063474.P16443077096974778725

namespace A063474

/-- `Δ[∑[A053285(n)]/2]` -/
def P16443077096974778725.Spec : Prop :=
  ∀ n, P16443077096974778725.a n = (A063474 (n + 1) : ℚ)

end A063474

/-! ## A063474.P13085816216537887724

`A324104(A100484(n+1))/2`
-/

namespace A063474.P13085816216537887724
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A324104 (A100484 (n + 1)).toNat : ℚ) / 2

end

end A063474.P13085816216537887724

namespace A063474

/-- `A324104(A100484(n+1))/2` -/
def P13085816216537887724.Spec : Prop :=
  ∀ n, P13085816216537887724.a n = (A063474 (n + 1) : ℚ)

end A063474

/-! ## A063474.P3544645951536987526

`A324104(A001747(n+2))/2`
-/

namespace A063474.P3544645951536987526
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A324104 (A001747 (n + 2)).toNat : ℚ) / 2

end

end A063474.P3544645951536987526

namespace A063474

/-- `A324104(A001747(n+2))/2` -/
def P3544645951536987526.Spec : Prop :=
  ∀ n, P3544645951536987526.a n = (A063474 (n + 1) : ℚ)

end A063474

/-! ## A063474.P2632063142668780051

`A324104(2*A000040(n+1))/2`
-/

namespace A063474.P2632063142668780051
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A324104 (2 * A000040 (n + 1)).toNat : ℚ) / 2

end

end A063474.P2632063142668780051

namespace A063474

/-- `A324104(2*A000040(n+1))/2` -/
def P2632063142668780051.Spec : Prop :=
  ∀ n, P2632063142668780051.a n = (A063474 (n + 1) : ℚ)

end A063474

/-! ## A063474.P12934636800243701059

`A027742(n+1)/A011260(n+1)`
-/

namespace A063474.P12934636800243701059
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A027742 (n + 1) : ℚ) / (A011260 (n + 1) : ℚ)

end

end A063474.P12934636800243701059

namespace A063474

/-- `A027742(n+1)/A011260(n+1)` -/
def P12934636800243701059.Spec : Prop :=
  ∀ n, P12934636800243701059.a n = (A063474 (n + 1) : ℚ)

end A063474

/-! ## A063474.P2130308452733266070

`A000020(2*(n+1))/A011260(n+1)`
-/

namespace A063474.P2130308452733266070
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000020 (2 * (n + 1)) : ℚ) / (A011260 (n + 1) : ℚ)

end

end A063474.P2130308452733266070

namespace A063474

/-- `A000020(2*(n+1))/A011260(n+1)` -/
def P2130308452733266070.Spec : Prop :=
  ∀ n, P2130308452733266070.a n = (A063474 (n + 1) : ℚ)

end A063474

/-! ## A063474.P17781678282243541058

`A011260(2*(n+1))/A011260(n+1)`
-/

namespace A063474.P17781678282243541058
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A011260 (2 * (n + 1)) : ℚ) / (A011260 (n + 1) : ℚ)

end

end A063474.P17781678282243541058

namespace A063474

/-- `A011260(2*(n+1))/A011260(n+1)` -/
def P17781678282243541058.Spec : Prop :=
  ∀ n, P17781678282243541058.a n = (A063474 (n + 1) : ℚ)

end A063474

/-! ## A063474.P5295216551317066644

`A000020(2*(n+1))/A000020(A254667(n+1))`
-/

namespace A063474.P5295216551317066644
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000020 (2 * (n + 1)) : ℚ) / (A000020 (A254667 (n + 1)).toNat : ℚ)

end

end A063474.P5295216551317066644

namespace A063474

/-- `A000020(2*(n+1))/A000020(A254667(n+1))` -/
def P5295216551317066644.Spec : Prop :=
  ∀ n, P5295216551317066644.a n = (A063474 (n + 1) : ℚ)

end A063474

/-! ## A063474.P1650629723069138193

`A000020(2*(n+1))/A000020(A233583(n+2))`
-/

namespace A063474.P1650629723069138193
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000020 (2 * (n + 1)) : ℚ) / (A000020 (A233583 (n + 2)).toNat : ℚ)

end

end A063474.P1650629723069138193

namespace A063474

/-- `A000020(2*(n+1))/A000020(A233583(n+2))` -/
def P1650629723069138193.Spec : Prop :=
  ∀ n, P1650629723069138193.a n = (A063474 (n + 1) : ℚ)

end A063474

/-! ## A063474.P11284209139491849457

`A027695(n+1)/(A011260(n+1)+A011260(n+1))`
-/

namespace A063474.P11284209139491849457
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A027695 (n + 1) : ℚ) / (A011260 (n + 1) + A011260 (n + 1) : ℚ)

end

end A063474.P11284209139491849457

namespace A063474

/-- `A027695(n+1)/(A011260(n+1)+A011260(n+1))` -/
def P11284209139491849457.Spec : Prop :=
  ∀ n, P11284209139491849457.a n = (A063474 (n + 1) : ℚ)

end A063474

/-! ## A063474.P18184891820371236730

`A056742(2*(n+1))/A053287(n+1)`
-/

namespace A063474.P18184891820371236730
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A056742 (2 * (n + 1)) : ℚ) / (A053287 (n + 1) : ℚ)

end

end A063474.P18184891820371236730

namespace A063474

/-- `A056742(2*(n+1))/A053287(n+1)` -/
def P18184891820371236730.Spec : Prop :=
  ∀ n, P18184891820371236730.a n = (A063474 (n + 1) : ℚ)

end A063474

/-! ## A063474.P14867225593296238427

`A053287(A317108(n+1))/(2*A053287(n+1))`
-/

namespace A063474.P14867225593296238427
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A053287 (A317108 (n + 1)).toNat : ℚ) / (2 * A053287 (n + 1) : ℚ)

end

end A063474.P14867225593296238427

namespace A063474

/-- `A053287(A317108(n+1))/(2*A053287(n+1))` -/
def P14867225593296238427.Spec : Prop :=
  ∀ n, P14867225593296238427.a n = (A063474 (n + 1) : ℚ)

end A063474

/-! ## A063474.P11810561813390701374

`A295501(n+1)/(A053287(n+1)+A053287(n+1))`
-/

namespace A063474.P11810561813390701374
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A295501 (n + 1) : ℚ) / (A053287 (n + 1) + A053287 (n + 1) : ℚ)

end

end A063474.P11810561813390701374

namespace A063474

/-- `A295501(n+1)/(A053287(n+1)+A053287(n+1))` -/
def P11810561813390701374.Spec : Prop :=
  ∀ n, P11810561813390701374.a n = (A063474 (n + 1) : ℚ)

end A063474

/-!
# A063475: a(n) = Sum_{d | H(n)} d^2, where H(n) is the half-totient function (A023022).

The programs for A063475, the canonical program `A063475.P17155963557761105303` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063475 has offset 3).

The definition of A063475 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A063475.P16234908077123621046

`∑{d}[A000010(n+3)/2, #²]`
-/

namespace A063475.P16234908077123621046
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000010 (n + 3) : ℚ) / 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (SequenceMachineLib.roundAway (f1 n)).natAbs, d ^ 2

end

end A063475.P16234908077123621046

namespace A063475

/-- `∑{d}[A000010(n+3)/2, #²]` -/
def P16234908077123621046.Spec : Prop :=
  ∀ n, (P16234908077123621046.a n : ℤ) = A063475 (n + 3)

end A063475

/-! ## A063475.P17155963557761105303

`A001157(A055684(n+3)+1)`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A063475

/-- `A001157(A055684(n+3)+1)` -/
def P17155963557761105303.Spec : Prop :=
  ∀ n, P17155963557761105303.a n = A063475 (n + 3)

theorem P17155963557761105303.correct : P17155963557761105303.Spec := by
  intro n
  simp only [A063475, Nat.add_sub_cancel]

end A063475

/-! ## A063475.P11313705093045832515

`∑{d}[A023022(n+3), #²]`
-/

namespace A063475.P11313705093045832515
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023022 (n + 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d ^ 2

end

end A063475.P11313705093045832515

namespace A063475

/-- `∑{d}[A023022(n+3), #²]` -/
def P11313705093045832515.Spec : Prop :=
  ∀ n, (P11313705093045832515.a n : ℤ) = A063475 (n + 3)

end A063475

/-! ## A063475.P11491718422952715077

`∑{d}[Δ[A046657(n+2)], #²]`
-/

namespace A063475.P11491718422952715077
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046657 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d ^ 2

end

end A063475.P11491718422952715077

namespace A063475

/-- `∑{d}[Δ[A046657(n+2)], #²]` -/
def P11491718422952715077.Spec : Prop :=
  ∀ n, (P11491718422952715077.a n : ℤ) = A063475 (n + 3)

end A063475

/-! ## A063475.P7637314426313937688

`A001157(A023022(n+3))`
-/

namespace A063475.P7637314426313937688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001157 (A023022 (n + 3)).toNat

end

end A063475.P7637314426313937688

namespace A063475

/-- `A001157(A023022(n+3))` -/
def P7637314426313937688.Spec : Prop :=
  ∀ n, P7637314426313937688.a n = A063475 (n + 3)

/-- Found by the tactic `unfold_references`. -/
theorem P7637314426313937688.correct : P7637314426313937688.Spec := by
  intro n
  simp only [A063475, Nat.add_sub_cancel, A063475.P7637314426313937688.a, A063475.P17155963557761105303.a, A001157, A001157.P17878717581134609993.f1, A001157.P17878717581134609993.a, A023022, A023022.P7088589745698581179.f1, A023022.P7088589745698581179.a, A055684, A055684.P4777645842216541427.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A063475

/-! ## A063475.P15396556922206668287

`∑{d}[Δ[A049806(n+2)], #²]`
-/

namespace A063475.P15396556922206668287
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049806 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d ^ 2

end

end A063475.P15396556922206668287

namespace A063475

/-- `∑{d}[Δ[A049806(n+2)], #²]` -/
def P15396556922206668287.Spec : Prop :=
  ∀ n, (P15396556922206668287.a n : ℤ) = A063475 (n + 3)

end A063475

/-! ## A063475.P5480193425231113699

`∑{d}[Δ[A015614(n+2)/2], #²]`
-/

namespace A063475.P5480193425231113699
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A015614 (n + 2) : ℚ) / 2

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (SequenceMachineLib.roundAway (f1 n)).natAbs, d ^ 2

end

end A063475.P5480193425231113699

namespace A063475

/-- `∑{d}[Δ[A015614(n+2)/2], #²]` -/
def P5480193425231113699.Spec : Prop :=
  ∀ n, (P5480193425231113699.a n : ℤ) = A063475 (n + 3)

end A063475

/-! ## A063475.P8211918687720038142

`A035316(A245497(n+3)/2)`
-/

namespace A063475.P8211918687720038142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035316 (SequenceMachineLib.roundAway ((A245497 (n + 3) : ℚ) / 2)).toNat

end

end A063475.P8211918687720038142

namespace A063475

/-- `A035316(A245497(n+3)/2)` -/
def P8211918687720038142.Spec : Prop :=
  ∀ n, P8211918687720038142.a n = A063475 (n + 3)

end A063475

/-! ## A063475.P12622216771427910204

`A076752((A000010(n+3)/2)²)`
-/

namespace A063475.P12622216771427910204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076752 (SequenceMachineLib.roundAway (((A000010 (n + 3) : ℚ) / 2) ^ 2)).toNat

end

end A063475.P12622216771427910204

namespace A063475

/-- `A076752((A000010(n+3)/2)²)` -/
def P12622216771427910204.Spec : Prop :=
  ∀ n, P12622216771427910204.a n = A063475 (n + 3)

end A063475

/-! ## A063475.P15550318426648938453

`A293235(A245497(n+3))`
-/

namespace A063475.P15550318426648938453
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293235 (A245497 (n + 3)).toNat

end

end A063475.P15550318426648938453

namespace A063475

/-- `A293235(A245497(n+3))` -/
def P15550318426648938453.Spec : Prop :=
  ∀ n, P15550318426648938453.a n = A063475 (n + 3)

end A063475

/-! ## A063475.P4197954010090058896

`A035316(A245497(n+3))`
-/

namespace A063475.P4197954010090058896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035316 (A245497 (n + 3)).toNat

end

end A063475.P4197954010090058896

namespace A063475

/-- `A035316(A245497(n+3))` -/
def P4197954010090058896.Spec : Prop :=
  ∀ n, P4197954010090058896.a n = A063475 (n + 3)

end A063475

/-!
# A063476: a(n) = Sum_{d |C(n)} d^2, where C(n) is the Cototient function n - phi(n) (A051953).

The programs for A063476, the canonical program `A063476.P8277533662658363674` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063476 has offset 1).

The definition of A063476 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A063476.P8277533662658363674

`∑{d}[1-(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]+n, #²]`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A063476

/-- `∑{d}[1-(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]+n, #²]` -/
def P8277533662658363674.Spec : Prop :=
  ∀ n, (P8277533662658363674.a n : ℤ) = A063476 (n + 1)

theorem P8277533662658363674.correct : P8277533662658363674.Spec := by
  intro n
  simp only [A063476, Nat.add_sub_cancel]

end A063476

/-! ## A063476.P13865811036342498397

`∑{d}[A051953(1+n), #²]`
-/

namespace A063476.P13865811036342498397
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051953 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d ^ 2

end

end A063476.P13865811036342498397

namespace A063476

/-- `∑{d}[A051953(1+n), #²]` -/
def P13865811036342498397.Spec : Prop :=
  ∀ n, (P13865811036342498397.a n : ℤ) = A063476 (n + 1)

end A063476

/-! ## A063476.P16937582653474511028

`∑{d}[A219428(n+1)+1, #²]`
-/

namespace A063476.P16937582653474511028
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219428 (n + 1) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d ^ 2

end

end A063476.P16937582653474511028

namespace A063476

/-- `∑{d}[A219428(n+1)+1, #²]` -/
def P16937582653474511028.Spec : Prop :=
  ∀ n, (P16937582653474511028.a n : ℤ) = A063476 (n + 1)

end A063476

/-! ## A063476.P11705093463266932097

`∑{d}[A109606(n+1)-n, #²]`
-/

namespace A063476.P11705093463266932097
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109606 (n + 1) - (n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d ^ 2

end

end A063476.P11705093463266932097

namespace A063476

/-- `∑{d}[A109606(n+1)-n, #²]` -/
def P11705093463266932097.Spec : Prop :=
  ∀ n, (P11705093463266932097.a n : ℤ) = A063476 (n + 1)

end A063476

/-! ## A063476.P3029414279305227144

`∑{d}[n+1-A000010(n+1), #²]`
-/

namespace A063476.P3029414279305227144
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A000010 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d ^ 2

end

end A063476.P3029414279305227144

namespace A063476

/-- `∑{d}[n+1-A000010(n+1), #²]` -/
def P3029414279305227144.Spec : Prop :=
  ∀ n, (P3029414279305227144.a n : ℤ) = A063476 (n + 1)

end A063476

/-! ## A063476.P13952348061154580361

`∑{d}[n+1-(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1], A000290(#)]`
-/

namespace A063476.P13952348061154580361
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) - (n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f2 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f3 n), ((p : ℤ) - 1) : ℤ) : ℚ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (SequenceMachineLib.roundAway (f1 n)).natAbs, A000290 d

end

end A063476.P13952348061154580361

namespace A063476

/-- `∑{d}[n+1-(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1], A000290(#)]` -/
def P13952348061154580361.Spec : Prop :=
  ∀ n, P13952348061154580361.a n = A063476 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13952348061154580361.correct : P13952348061154580361.Spec := by
  intro n
  simp only [A063476, Nat.add_sub_cancel, A063476.P13952348061154580361.f2, A063476.P13952348061154580361.f3, A063476.P13952348061154580361.f1, A063476.P13952348061154580361.a, A063476.P8277533662658363674.f2, A063476.P8277533662658363674.f3, A063476.P8277533662658363674.f1, A063476.P8277533662658363674.a, A000290, A000290.P12206242496348924484.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A063476

/-! ## A063476.P16501096225708943563

`∑{d}[A001065(n+1)-A051709(n+1), #²]`
-/

namespace A063476.P16501096225708943563
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001065 (n + 1) - A051709 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d ^ 2

end

end A063476.P16501096225708943563

namespace A063476

/-- `∑{d}[A001065(n+1)-A051709(n+1), #²]` -/
def P16501096225708943563.Spec : Prop :=
  ∀ n, (P16501096225708943563.a n : ℤ) = A063476 (n + 1)

end A063476

/-! ## A063476.P12381607464065497397

`∑{d}[∑{#}[n, 1-floor(1/gcd(n+1, #))], #²]`
-/

namespace A063476.P12381607464065497397
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f2 n + 1), (1 - ⌊1 / (Nat.gcd (n + 1) k : ℚ)⌋)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d ^ 2

end

end A063476.P12381607464065497397

namespace A063476

/-- `∑{d}[∑{#}[n, 1-floor(1/gcd(n+1, #))], #²]` -/
def P12381607464065497397.Spec : Prop :=
  ∀ n, (P12381607464065497397.a n : ℤ) = A063476 (n + 1)

end A063476

/-!
# A063477: a(n) is the sum of the divisors of Fibonacci(n) (A000045).

The programs for A063477, the canonical program `A063477.P7827917804109814506` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063477 has offset 1).

The definition of A063477 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A063477.P7827917804109814506

`A000203(A000045(n+1))`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A063477

/-- `A000203(A000045(n+1))` -/
def P7827917804109814506.Spec : Prop :=
  ∀ n, P7827917804109814506.a n = A063477 (n + 1)

theorem P7827917804109814506.correct : P7827917804109814506.Spec := by
  intro n
  simp only [A063477, Nat.add_sub_cancel]

end A063477

/-! ## A063477.P4826262338579094304

`A074283(n+1)+∑[A212804(n)]`
-/

namespace A063477.P4826262338579094304
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074283 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063477.P4826262338579094304

namespace A063477

/-- `A074283(n+1)+∑[A212804(n)]` -/
def P4826262338579094304.Spec : Prop :=
  ∀ n, P4826262338579094304.a n = A063477 (n + 1)

end A063477

/-! ## A063477.P12651733412332337435

`A074283(n+1)+A000045(n+1)`
-/

namespace A063477.P12651733412332337435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074283 (n + 1) + A000045 (n + 1)

end

end A063477.P12651733412332337435

namespace A063477

/-- `A074283(n+1)+A000045(n+1)` -/
def P12651733412332337435.Spec : Prop :=
  ∀ n, P12651733412332337435.a n = A063477 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12651733412332337435.correct : P12651733412332337435.Spec := by
  intro n
  simp only [A063477, Nat.add_sub_cancel, A063477.P12651733412332337435.a, A063477.P7827917804109814506.a, A000045, A000045.P11838749114346432762.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A074283, A074283.P13789611695152124336.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A063477

/-! ## A063477.P4418525956687655834

`A193294(n+1)+A193293(n+1)`
-/

namespace A063477.P4418525956687655834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193294 (n + 1) + A193293 (n + 1)

end

end A063477.P4418525956687655834

namespace A063477

/-- `A193294(n+1)+A193293(n+1)` -/
def P4418525956687655834.Spec : Prop :=
  ∀ n, P4418525956687655834.a n = A063477 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4418525956687655834.correct : P4418525956687655834.Spec := by
  intro n
  simp only [A063477, Nat.add_sub_cancel, A063477.P4418525956687655834.a, A063477.P7827917804109814506.a, A000045, A000045.P11838749114346432762.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A193293, A193293.P5334234728514628481.a, A193294, A193294.P17160305021971217046.a, A000593, A000593.P10331878810394225172.f1, A000593.P10331878810394225172.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A063477

/-! ## A063477.P12401158057026541946

`A212804(n+2)+A074283(n+1)`
-/

namespace A063477.P12401158057026541946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 (n + 2) + A074283 (n + 1)

end

end A063477.P12401158057026541946

namespace A063477

/-- `A212804(n+2)+A074283(n+1)` -/
def P12401158057026541946.Spec : Prop :=
  ∀ n, P12401158057026541946.a n = A063477 (n + 1)

end A063477

/-! ## A063477.P13668298776135642865

`A000071(n+1)+A074283(n+1)+1`
-/

namespace A063477.P13668298776135642865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000071 (n + 1) + (A074283 (n + 1) + 1)

end

end A063477.P13668298776135642865

namespace A063477

/-- `A000071(n+1)+A074283(n+1)+1` -/
def P13668298776135642865.Spec : Prop :=
  ∀ n, P13668298776135642865.a n = A063477 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13668298776135642865.correct : P13668298776135642865.Spec := by
  intro n
  simp only [A063477, Nat.add_sub_cancel, A063477.P13668298776135642865.a, A063477.P7827917804109814506.a, A000045, A000045.P11838749114346432762.a, A000071, A000071.P17543778731970887199.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A074283, A074283.P13789611695152124336.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A063477

/-! ## A063477.P4407360398394754577

`(A146076(A060865(n+1))+1)*A193293(n+1)`
-/

namespace A063477.P4407360398394754577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A146076 (A060865 (n + 1)).toNat + 1) * A193293 (n + 1)

end

end A063477.P4407360398394754577

namespace A063477

/-- `(A146076(A060865(n+1))+1)*A193293(n+1)` -/
def P4407360398394754577.Spec : Prop :=
  ∀ n, P4407360398394754577.a n = A063477 (n + 1)

end A063477

/-! ## A063477.P14887910841943267487

`A000045(n+1)+A152990(n+1)+A152774(n+1)`
-/

namespace A063477.P14887910841943267487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 1) + (A152990 (n + 1) + A152774 (n + 1))

end

end A063477.P14887910841943267487

namespace A063477

/-- `A000045(n+1)+A152990(n+1)+A152774(n+1)` -/
def P14887910841943267487.Spec : Prop :=
  ∀ n, P14887910841943267487.a n = A063477 (n + 1)

end A063477

/-! ## A063477.P10729576738741034232

`A074283(n+1)+A062114(n+1)-A074331(n)`
-/

namespace A063477.P10729576738741034232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074283 (n + 1) + (A062114 (n + 1) - A074331 n)

end

end A063477.P10729576738741034232

namespace A063477

/-- `A074283(n+1)+A062114(n+1)-A074331(n)` -/
def P10729576738741034232.Spec : Prop :=
  ∀ n, P10729576738741034232.a n = A063477 (n + 1)

end A063477

/-! ## A063477.P12126453226116770319

`A074283(n+1)+A058071(A000096(n))`
-/

namespace A063477.P12126453226116770319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074283 (n + 1) + A058071 (A000096 n).toNat

end

end A063477.P12126453226116770319

namespace A063477

/-- `A074283(n+1)+A058071(A000096(n))` -/
def P12126453226116770319.Spec : Prop :=
  ∀ n, P12126453226116770319.a n = A063477 (n + 1)

end A063477

/-!
# A063478: a(n) = Sum_{d|Fibonacci(n)} d^2.

The programs for A063478, the canonical program `A063478.P18362881160167501642` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063478 has offset 1).

The definition of A063478 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{d}[A000045(n+1), #²]` (program `A063478.P18362881160167501642`, by `A063478.P18362881160167501642.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A063478.P18362881160167501642

`∑{d}[A000045(n+1), #²]`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A063478

/-- `∑{d}[A000045(n+1), #²]` -/
def P18362881160167501642.Spec : Prop :=
  ∀ n, (P18362881160167501642.a n : ℤ) = A063478 (n + 1)

theorem P18362881160167501642.correct : P18362881160167501642.Spec := by
  intro n
  simp only [A063478, Nat.add_sub_cancel]

end A063478

/-! ## A063478.P17431467518286176009

`A001157(A000045(n+1))`
-/

namespace A063478.P17431467518286176009
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001157 (A000045 (n + 1)).toNat

end

end A063478.P17431467518286176009

namespace A063478

/-- `A001157(A000045(n+1))` -/
def P17431467518286176009.Spec : Prop :=
  ∀ n, P17431467518286176009.a n = A063478 (n + 1)

end A063478

/-! ## A063478.P17547261786911845388

`∑{d}[∑{#}[n, C(#, n-#)], #²]`
-/

namespace A063478.P17547261786911845388
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f2 n + 1), Nat.choose k ((n : ℤ) - (k : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), d ^ 2

end

end A063478.P17547261786911845388

namespace A063478

/-- `∑{d}[∑{#}[n, C(#, n-#)], #²]` -/
def P17547261786911845388.Spec : Prop :=
  ∀ n, (P17547261786911845388.a n : ℤ) = A063478 (n + 1)

end A063478

/-!
# A063479: Numbers k such that omega(k+1) = 2*omega(k), where omega is the number of distinct prime factors.

The programs for A063479, the canonical program `A063479.P3402868684958619055` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063479 has offset 1).

The definition of A063479 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 769 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A063479.P5207087192624500270

`eq[A001221(n+2), A278222(A292586(n+1))]+1`
-/

namespace A063479.P5207087192624500270
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278222 (A292586 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A063479.P5207087192624500270

namespace A063479

/-- `eq[A001221(n+2), A278222(A292586(n+1))]+1` -/
def P5207087192624500270.Spec : Prop :=
  ∀ n, (P5207087192624500270.a n : ℤ) = A063479 (n + 1)

end A063479

/-! ## A063479.P3402868684958619055

`eq[A034444(n+1)², A034444(n+2)]+1`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A063479

/-- `eq[A034444(n+1)², A034444(n+2)]+1` -/
def P3402868684958619055.Spec : Prop :=
  ∀ n, (P3402868684958619055.a n : ℤ) = A063479 (n + 1)

theorem P3402868684958619055.correct : P3402868684958619055.Spec := by
  intro n
  simp only [A063479, Nat.add_sub_cancel]

end A063479

/-! ## A063479.P17498406086341443924

`eq[A001221(n+1), Δ[A001221(n+1)]]+1`
-/

namespace A063479.P17498406086341443924
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A063479.P17498406086341443924

namespace A063479

/-- `eq[A001221(n+1), Δ[A001221(n+1)]]+1` -/
def P17498406086341443924.Spec : Prop :=
  ∀ n, (P17498406086341443924.a n : ℤ) = A063479 (n + 1)

end A063479

/-! ## A063479.P4997653794115589946

`eq[A001221(n+1), A034444(A036987(n)+n)]`
-/

namespace A063479.P4997653794115589946
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034444 (A036987 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A063479.P4997653794115589946

namespace A063479

/-- `eq[A001221(n+1), A034444(A036987(n)+n)]` -/
def P4997653794115589946.Spec : Prop :=
  ∀ n, (P4997653794115589946.a n : ℤ) = A063479 (n + 1)

end A063479

/-! ## A063479.P11942565586746912092

`eq[A000079(A050320(n+1)), A001221(n+2)]+1`
-/

namespace A063479.P11942565586746912092
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A050320 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A063479.P11942565586746912092

namespace A063479

/-- `eq[A000079(A050320(n+1)), A001221(n+2)]+1` -/
def P11942565586746912092.Spec : Prop :=
  ∀ n, (P11942565586746912092.a n : ℤ) = A063479 (n + 1)

end A063479

/-! ## A063479.P12458070403712401714

`eq[A000015(A325446(n+1)+1), A001221(n+2)]+1`
-/

namespace A063479.P12458070403712401714
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000015 (A325446 (n + 1) + 1).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A063479.P12458070403712401714

namespace A063479

/-- `eq[A000015(A325446(n+1)+1), A001221(n+2)]+1` -/
def P12458070403712401714.Spec : Prop :=
  ∀ n, (P12458070403712401714.a n : ℤ) = A063479 (n + 1)

end A063479

/-! ## A063479.P4703517036019628614

`A004151(eq[A001221(n+2)/2, A001221(n+1)]+1)`
-/

namespace A063479.P4703517036019628614
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001221 (n + 2) : ℚ) / 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004151 (SequenceMachineLib.nth (fun j => f1 j = (f2 j : ℚ)) n + 1)

end

end A063479.P4703517036019628614

namespace A063479

/-- `A004151(eq[A001221(n+2)/2, A001221(n+1)]+1)` -/
def P4703517036019628614.Spec : Prop :=
  ∀ n, P4703517036019628614.a n = A063479 (n + 1)

end A063479

/-! ## A063479.P5745360579265340573

`eq[2*A001221(A028310(n)), A087802(n+1)]`
-/

namespace A063479.P5745360579265340573
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A001221 (A028310 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087802 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A063479.P5745360579265340573

namespace A063479

/-- `eq[2*A001221(A028310(n)), A087802(n+1)]` -/
def P5745360579265340573.Spec : Prop :=
  ∀ n, (P5745360579265340573.a n : ℤ) = A063479 (n + 1)

end A063479

/-! ## A063479.P1898302608526349550

`eq[2, A001221(n+1)/A087802(A028310(n))]`
-/

namespace A063479.P1898302608526349550
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001221 (n + 1) : ℚ) / (A087802 (A028310 n).toNat : ℚ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℚ) = f2 j) n

end

end A063479.P1898302608526349550

namespace A063479

/-- `eq[2, A001221(n+1)/A087802(A028310(n))]` -/
def P1898302608526349550.Spec : Prop :=
  ∀ n, (P1898302608526349550.a n : ℤ) = A063479 (n + 1)

end A063479

/-! ## A063479.P18211647684515931397

`eq[2*A001221(A233583(n+1)), A001221(n+1)]`
-/

namespace A063479.P18211647684515931397
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A001221 (A233583 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A063479.P18211647684515931397

namespace A063479

/-- `eq[2*A001221(A233583(n+1)), A001221(n+1)]` -/
def P18211647684515931397.Spec : Prop :=
  ∀ n, (P18211647684515931397.a n : ℤ) = A063479 (n + 1)

end A063479

/-!
# A063480: Numbers k such that cototient(k+3) = 2*cototient(k), where cototient(k) = k - phi(k) (A051953).

The programs for A063480, there is no canonical definition to state claims against.
-/

/-! ## A063480.P497413948364897629

`∩[A091892(n+1), A344882(n+1)]`
-/

namespace A063480.P497413948364897629
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091892 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344882 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A063480.P497413948364897629

/-!
# A063481: a(n) = 4^n + 8^n.

The programs for A063481, the canonical program `A063481.P8654168379830397221` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063481 has offset 0).

The definition of A063481 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `4^n+8^n` (program `A063481.P8654168379830397221`, by `A063481.P8654168379830397221.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A063481.P8654168379830397221

`4^n+8^n`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A063481

/-- `4^n+8^n` -/
def P8654168379830397221.Spec : Prop :=
  ∀ n, (P8654168379830397221.a n : ℤ) = A063481 n

theorem P8654168379830397221.correct : P8654168379830397221.Spec := by
  intro n
  simp only [A063481]

end A063481

/-! ## A063481.P8762072848365049894

`ogf((2-12x)/(1-12x+32x^2))`
-/

namespace A063481.P8762072848365049894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -12] [1, -12, 32] n

end

end A063481.P8762072848365049894

namespace A063481

/-- `ogf((2-12x)/(1-12x+32x^2))` -/
def P8762072848365049894.Spec : Prop :=
  ∀ n, P8762072848365049894.a n = A063481 n

/-- Found by the tactic `generating_function`. -/
theorem P8762072848365049894.correct : P8762072848365049894.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A063481, Nat.add_sub_cancel, A063481.P8762072848365049894.a, A063481.P8654168379830397221.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A063481

/-! ## A063481.P7453107517889463440

`12*a(n-1)-32*a(n-2)` with `a(0)=2, a(1)=12`
-/

namespace A063481.P7453107517889463440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 12] fun n a =>
  12 * a (n - 1) - 32 * a (n - 2)

end

end A063481.P7453107517889463440

namespace A063481

/-- `12*a(n-1)-32*a(n-2)` -/
def P7453107517889463440.Spec : Prop :=
  ∀ n, P7453107517889463440.a n = A063481 n

/-- Found by the tactic `recursion_induction`. -/
theorem P7453107517889463440.correct : P7453107517889463440.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A063481, Nat.add_sub_cancel, A063481.P7453107517889463440.a, A063481.P8654168379830397221.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A063481, Nat.add_sub_cancel, A063481.P7453107517889463440.a, A063481.P8654168379830397221.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A063481

/-! ## A063481.P18051790336581054953

`8*a(n-1)-4^n` with `a(0)=2`
-/

namespace A063481.P18051790336581054953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  8 * a (n - 1) - (4 ^ n : ℤ)

end

end A063481.P18051790336581054953

namespace A063481

/-- `8*a(n-1)-4^n` -/
def P18051790336581054953.Spec : Prop :=
  ∀ n, P18051790336581054953.a n = A063481 n

/-- Found by the tactic `recursion_induction`. -/
theorem P18051790336581054953.correct : P18051790336581054953.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A063481, Nat.add_sub_cancel, A063481.P18051790336581054953.a, A063481.P8654168379830397221.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A063481, Nat.add_sub_cancel, A063481.P18051790336581054953.a, A063481.P8654168379830397221.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A063481

/-! ## A063481.P10545367952262340475

`lcm(2, 4^n)*or(1, 2^n)`
-/

namespace A063481.P10545367952262340475
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 (4 ^ n) * Nat.lor 1 (2 ^ n)

end

end A063481.P10545367952262340475

namespace A063481

/-- `lcm(2, 4^n)*or(1, 2^n)` -/
def P10545367952262340475.Spec : Prop :=
  ∀ n, (P10545367952262340475.a n : ℤ) = A063481 n

end A063481

/-! ## A063481.P9362023539918129389

`∑{#}[1, (2-#)^n]*4^n`
-/

namespace A063481.P9362023539918129389
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ k ∈ Finset.range (f1 n + 1), (2 - (k : ℤ)) ^ n) * (4 ^ n : ℤ)

end

end A063481.P9362023539918129389

namespace A063481

/-- `∑{#}[1, (2-#)^n]*4^n` -/
def P9362023539918129389.Spec : Prop :=
  ∀ n, P9362023539918129389.a n = A063481 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9362023539918129389.correct : P9362023539918129389.Spec := by
  sequence_tactic Tactics.keepers_merged [A063481] [A063481.P9362023539918129389.f1, A063481.P9362023539918129389.a, A063481.P8654168379830397221.a] []

end A063481

/-! ## A063481.P16593830814799462653

`2*A081337(n)`
-/

namespace A063481.P16593830814799462653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A081337 n

end

end A063481.P16593830814799462653

namespace A063481

/-- `2*A081337(n)` -/
def P16593830814799462653.Spec : Prop :=
  ∀ n, P16593830814799462653.a n = A063481 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16593830814799462653.correct : P16593830814799462653.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063481] [A063481.P16593830814799462653.a, A063481.P8654168379830397221.a] [A081337, A081337.P10664475885898837252.a]

end A063481

/-! ## A063481.P2439940223756639597

`xor(1, A074514(n))`
-/

namespace A063481.P2439940223756639597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A074514 n)

end

end A063481.P2439940223756639597

namespace A063481

/-- `xor(1, A074514(n))` -/
def P2439940223756639597.Spec : Prop :=
  ∀ n, P2439940223756639597.a n = A063481 n

end A063481

/-! ## A063481.P2523228791857868317

`record[2*A098657(n)]`
-/

namespace A063481.P2523228791857868317
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A098657 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A063481.P2523228791857868317

namespace A063481

/-- `record[2*A098657(n)]` -/
def P2523228791857868317.Spec : Prop :=
  ∀ n, P2523228791857868317.a n = A063481 n

end A063481

/-! ## A063481.P4785653087111393005

`2*A098657(2*n)`
-/

namespace A063481.P4785653087111393005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A098657 (2 * n)

end

end A063481.P4785653087111393005

namespace A063481

/-- `2*A098657(2*n)` -/
def P4785653087111393005.Spec : Prop :=
  ∀ n, P4785653087111393005.a n = A063481 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4785653087111393005.correct : P4785653087111393005.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063481] [A063481.P4785653087111393005.a, A063481.P8654168379830397221.a] [A098657, A098657.P5463414894226082357.a]

end A063481

/-! ## A063481.P10695326347465583389

`2^n*A161168(n)`
-/

namespace A063481.P10695326347465583389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A161168 n

end

end A063481.P10695326347465583389

namespace A063481

/-- `2^n*A161168(n)` -/
def P10695326347465583389.Spec : Prop :=
  ∀ n, P10695326347465583389.a n = A063481 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10695326347465583389.correct : P10695326347465583389.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063481] [A063481.P10695326347465583389.a, A063481.P8654168379830397221.a] [A161168, A161168.P10156154460995207162.a]

end A063481

/-! ## A063481.P16356021083414160382

`4^n*A000051(n)`
-/

namespace A063481.P16356021083414160382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 ^ n : ℤ) * A000051 n

end

end A063481.P16356021083414160382

namespace A063481

/-- `4^n*A000051(n)` -/
def P16356021083414160382.Spec : Prop :=
  ∀ n, P16356021083414160382.a n = A063481 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16356021083414160382.correct : P16356021083414160382.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063481] [A063481.P16356021083414160382.a, A063481.P8654168379830397221.a] [A000051, A000051.P14067217022188782580.a]

end A063481

/-! ## A063481.P14243926069404036737

`A000051(n)*A000302(n)`
-/

namespace A063481.P14243926069404036737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000051 n * A000302 n

end

end A063481.P14243926069404036737

namespace A063481

/-- `A000051(n)*A000302(n)` -/
def P14243926069404036737.Spec : Prop :=
  ∀ n, P14243926069404036737.a n = A063481 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14243926069404036737.correct : P14243926069404036737.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063481] [A063481.P14243926069404036737.a, A063481.P8654168379830397221.a] [A000051, A000051.P14067217022188782580.a, A000302, A000302.P5166485833484575275.a]

end A063481

/-! ## A063481.P4283824226284975253

`A083318(n)*A155543(n)`
-/

namespace A063481.P4283824226284975253
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083318 n * A155543 n

end

end A063481.P4283824226284975253

namespace A063481

/-- `A083318(n)*A155543(n)` -/
def P4283824226284975253.Spec : Prop :=
  ∀ n, P4283824226284975253.a n = A063481 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4283824226284975253.correct : P4283824226284975253.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063481] [A063481.P4283824226284975253.a, A063481.P8654168379830397221.a] [A083318, A083318.P12261063635234226654.a, A155543, A155543.P14544471182699445358.a, A081294, A081294.P14054507065107062197.a]

end A063481

/-! ## A063481.P13241670193611250498

`lcm(A007582(n), A155543(n))`
-/

namespace A063481.P13241670193611250498
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A007582 n) (A155543 n)

end

end A063481.P13241670193611250498

namespace A063481

/-- `lcm(A007582(n), A155543(n))` -/
def P13241670193611250498.Spec : Prop :=
  ∀ n, (P13241670193611250498.a n : ℤ) = A063481 n

end A063481

/-! ## A063481.P13171664289029390132

`lcm(A161168(n), A262710(n))`
-/

namespace A063481.P13171664289029390132
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A161168 n) (A262710 n)

end

end A063481.P13171664289029390132

namespace A063481

/-- `lcm(A161168(n), A262710(n))` -/
def P13171664289029390132.Spec : Prop :=
  ∀ n, (P13171664289029390132.a n : ℤ) = A063481 n

end A063481

/-! ## A063481.P11645555721240374161

`record[A094014(n)+A000079(n)]`
-/

namespace A063481.P11645555721240374161
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094014 n + A000079 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A063481.P11645555721240374161

namespace A063481

/-- `record[A094014(n)+A000079(n)]` -/
def P11645555721240374161.Spec : Prop :=
  ∀ n, P11645555721240374161.a n = A063481 n

end A063481

/-! ## A063481.P16946030147257910719

`record[A052552(n)*A122803(n)]`
-/

namespace A063481.P16946030147257910719
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052552 n * A122803 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A063481.P16946030147257910719

namespace A063481

/-- `record[A052552(n)*A122803(n)]` -/
def P16946030147257910719.Spec : Prop :=
  ∀ n, P16946030147257910719.a n = A063481 n

end A063481

/-! ## A063481.P7976658298916034834

`(A000079(n)+1)*A000302(n)`
-/

namespace A063481.P7976658298916034834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000079 n + 1) * A000302 n

end

end A063481.P7976658298916034834

namespace A063481

/-- `(A000079(n)+1)*A000302(n)` -/
def P7976658298916034834.Spec : Prop :=
  ∀ n, P7976658298916034834.a n = A063481 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7976658298916034834.correct : P7976658298916034834.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063481] [A063481.P7976658298916034834.a, A063481.P8654168379830397221.a] [A000079, A000079.P10855139691139572931.a, A000302, A000302.P5166485833484575275.a]

end A063481

/-!
# A063482: a(n) = prime(n) * last digit of prime(n).

The programs for A063482, the canonical program `A063482.P4442011673447271923` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063482 has offset 1).

The definition of A063482 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A063482.P4442011673447271923

`A000040(n+1)%10*A000040(n+1)`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A063482

/-- `A000040(n+1)%10*A000040(n+1)` -/
def P4442011673447271923.Spec : Prop :=
  ∀ n, P4442011673447271923.a n = A063482 (n + 1)

theorem P4442011673447271923.correct : P4442011673447271923.Spec := by
  intro n
  simp only [A063482, Nat.add_sub_cancel]

end A063482

/-! ## A063482.P12194975540625917103

`Δ[A007504(n)]*A007652(n+1)`
-/

namespace A063482.P12194975540625917103
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A007652 (n + 1)

end

end A063482.P12194975540625917103

namespace A063482

/-- `Δ[A007504(n)]*A007652(n+1)` -/
def P12194975540625917103.Spec : Prop :=
  ∀ n, P12194975540625917103.a n = A063482 (n + 1)

end A063482

/-! ## A063482.P16885645807740523178

`A000040(1+n)*A007652(n+1)`
-/

namespace A063482.P16885645807740523178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (1 + n) * A007652 (n + 1)

end

end A063482.P16885645807740523178

namespace A063482

/-- `A000040(1+n)*A007652(n+1)` -/
def P16885645807740523178.Spec : Prop :=
  ∀ n, P16885645807740523178.a n = A063482 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16885645807740523178.correct : P16885645807740523178.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063482] [A063482.P16885645807740523178.a, A063482.P4442011673447271923.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A007652, A007652.P8278837090424156821.a, A010879, A010879.P10561743211919002802.a]

end A063482

/-! ## A063482.P5638533384757350761

`A001248(n+1)%A142342(n+1)`
-/

namespace A063482.P5638533384757350761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001248 (n + 1)) (A142342 (n + 1))

end

end A063482.P5638533384757350761

namespace A063482

/-- `A001248(n+1)%A142342(n+1)` -/
def P5638533384757350761.Spec : Prop :=
  ∀ n, P5638533384757350761.a n = A063482 (n + 1)

end A063482

/-! ## A063482.P15173148558810641551

`A030516(n+1)%A142342(n+1)`
-/

namespace A063482.P15173148558810641551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A030516 (n + 1)) (A142342 (n + 1))

end

end A063482.P15173148558810641551

namespace A063482

/-- `A030516(n+1)%A142342(n+1)` -/
def P15173148558810641551.Spec : Prop :=
  ∀ n, P15173148558810641551.a n = A063482 (n + 1)

end A063482

/-! ## A063482.P13351795694775035431

`A271422(n+1)%A142342(n+1)`
-/

namespace A063482.P13351795694775035431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A271422 (n + 1)) (A142342 (n + 1))

end

end A063482.P13351795694775035431

namespace A063482

/-- `A271422(n+1)%A142342(n+1)` -/
def P13351795694775035431.Spec : Prop :=
  ∀ n, P13351795694775035431.a n = A063482 (n + 1)

end A063482

/-! ## A063482.P16204895412906513417

`abs(Δ[A022837(n)]*A007652(n+1))`
-/

namespace A063482.P16204895412906513417
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022837 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(f1 (n + 1) - f1 n) * A007652 (n + 1)|

end

end A063482.P16204895412906513417

namespace A063482

/-- `abs(Δ[A022837(n)]*A007652(n+1))` -/
def P16204895412906513417.Spec : Prop :=
  ∀ n, P16204895412906513417.a n = A063482 (n + 1)

end A063482

/-! ## A063482.P4615552142704404267

`(A006093(n+1)+1)*A007652(n+1)`
-/

namespace A063482.P4615552142704404267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A006093 (n + 1) + 1) * A007652 (n + 1)

end

end A063482.P4615552142704404267

namespace A063482

/-- `(A006093(n+1)+1)*A007652(n+1)` -/
def P4615552142704404267.Spec : Prop :=
  ∀ n, P4615552142704404267.a n = A063482 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4615552142704404267.correct : P4615552142704404267.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063482] [A063482.P4615552142704404267.a, A063482.P4442011673447271923.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006093, A006093.P2906174024863549003.a, A007652, A007652.P8278837090424156821.a, A010879, A010879.P10561743211919002802.a]

end A063482

/-! ## A063482.P1592584232298524267

`(A040976(n+1)+2)*A007652(n+1)`
-/

namespace A063482.P1592584232298524267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A040976 (n + 1) + 2) * A007652 (n + 1)

end

end A063482.P1592584232298524267

namespace A063482

/-- `(A040976(n+1)+2)*A007652(n+1)` -/
def P1592584232298524267.Spec : Prop :=
  ∀ n, P1592584232298524267.a n = A063482 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1592584232298524267.correct : P1592584232298524267.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063482] [A063482.P1592584232298524267.a, A063482.P4442011673447271923.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A007652, A007652.P8278837090424156821.a, A040976, A040976.P11599754272797435513.a, A010879, A010879.P10561743211919002802.a]

end A063482

/-! ## A063482.P14575019276665935230

`(A095116(n+1)-n)*A007652(n+1)`
-/

namespace A063482.P14575019276665935230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A095116 (n + 1) - (n : ℤ)) * A007652 (n + 1)

end

end A063482.P14575019276665935230

namespace A063482

/-- `(A095116(n+1)-n)*A007652(n+1)` -/
def P14575019276665935230.Spec : Prop :=
  ∀ n, P14575019276665935230.a n = A063482 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14575019276665935230.correct : P14575019276665935230.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063482] [A063482.P14575019276665935230.a, A063482.P4442011673447271923.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A007652, A007652.P8278837090424156821.a, A095116, A095116.P2789422422958858773.a, A010879, A010879.P10561743211919002802.a]

end A063482

/-! ## A063482.P15398172686531762803

`A000040(n+1)*A010879(A137589(n+1))`
-/

namespace A063482.P15398172686531762803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) * A010879 (A137589 (n + 1)).toNat

end

end A063482.P15398172686531762803

namespace A063482

/-- `A000040(n+1)*A010879(A137589(n+1))` -/
def P15398172686531762803.Spec : Prop :=
  ∀ n, P15398172686531762803.a n = A063482 (n + 1)

end A063482

/-! ## A063482.P2992040415291785640

`A000040(n+1)*A002024(A161625(n+1))`
-/

namespace A063482.P2992040415291785640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) * A002024 (A161625 (n + 1)).toNat

end

end A063482.P2992040415291785640

namespace A063482

/-- `A000040(n+1)*A002024(A161625(n+1))` -/
def P2992040415291785640.Spec : Prop :=
  ∀ n, P2992040415291785640.a n = A063482 (n + 1)

end A063482

/-! ## A063482.P5743167946931765421

`(A065073(n+1)-A007605(n+1))*A007652(n+1)`
-/

namespace A063482.P5743167946931765421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A065073 (n + 1) - A007605 (n + 1)) * A007652 (n + 1)

end

end A063482.P5743167946931765421

namespace A063482

/-- `(A065073(n+1)-A007605(n+1))*A007652(n+1)` -/
def P5743167946931765421.Spec : Prop :=
  ∀ n, P5743167946931765421.a n = A063482 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5743167946931765421.correct : P5743167946931765421.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063482] [A063482.P5743167946931765421.a, A063482.P4442011673447271923.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A007605, A007605.P14521423581831153617.a, A007652, A007652.P8278837090424156821.a, A065073, A065073.P8599182111085404624.a, A007953, A007953.P17470406891730602483.f1, A007953.P17470406891730602483.a, A010879, A010879.P10561743211919002802.a, A062028, A062028.P8420805724104474199.a]

end A063482

/-! ## A063482.P16022358081098899854

`(A082542(n+1)-A070750(n+1))*A007652(n+1)`
-/

namespace A063482.P16022358081098899854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A082542 (n + 1) - A070750 (n + 1)) * A007652 (n + 1)

end

end A063482.P16022358081098899854

namespace A063482

/-- `(A082542(n+1)-A070750(n+1))*A007652(n+1)` -/
def P16022358081098899854.Spec : Prop :=
  ∀ n, P16022358081098899854.a n = A063482 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16022358081098899854.correct : P16022358081098899854.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063482] [A063482.P16022358081098899854.a, A063482.P4442011673447271923.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A007652, A007652.P8278837090424156821.a, A070750, A070750.P13196581040963341553.a, A082542, A082542.P17184651886074543973.a, A010879, A010879.P10561743211919002802.a, A039702, A039702.P9525350324369181383.a]

end A063482

/-! ## A063482.P1860590645102039955

`(A268185(n+1)-A000040(n+1))*A000040(n+1)`
-/

namespace A063482.P1860590645102039955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A268185 (n + 1) - A000040 (n + 1)) * A000040 (n + 1)

end

end A063482.P1860590645102039955

namespace A063482

/-- `(A268185(n+1)-A000040(n+1))*A000040(n+1)` -/
def P1860590645102039955.Spec : Prop :=
  ∀ n, P1860590645102039955.a n = A063482 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1860590645102039955.correct : P1860590645102039955.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063482] [A063482.P1860590645102039955.a, A063482.P4442011673447271923.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A268185, A268185.P2116769644466918163.a, A007652, A007652.P8278837090424156821.a, A010879, A010879.P10561743211919002802.a]

end A063482

/-! ## A063482.P242502737691716421

`(A268185(n+1)-A007652(n+1))*A007652(n+1)`
-/

namespace A063482.P242502737691716421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A268185 (n + 1) - A007652 (n + 1)) * A007652 (n + 1)

end

end A063482.P242502737691716421

namespace A063482

/-- `(A268185(n+1)-A007652(n+1))*A007652(n+1)` -/
def P242502737691716421.Spec : Prop :=
  ∀ n, P242502737691716421.a n = A063482 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P242502737691716421.correct : P242502737691716421.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063482] [A063482.P242502737691716421.a, A063482.P4442011673447271923.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A007652, A007652.P8278837090424156821.a, A268185, A268185.P2116769644466918163.a, A010879, A010879.P10561743211919002802.a]

end A063482

/-! ## A063482.P17058144688588613278

`(A263483(n+1)-A039704(n+1))*A007652(n+1)`
-/

namespace A063482.P17058144688588613278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A263483 (n + 1) - A039704 (n + 1)) * A007652 (n + 1)

end

end A063482.P17058144688588613278

namespace A063482

/-- `(A263483(n+1)-A039704(n+1))*A007652(n+1)` -/
def P17058144688588613278.Spec : Prop :=
  ∀ n, P17058144688588613278.a n = A063482 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17058144688588613278.correct : P17058144688588613278.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063482] [A063482.P17058144688588613278.a, A063482.P4442011673447271923.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A007652, A007652.P8278837090424156821.a, A039704, A039704.P2354761967844562150.a, A263483, A263483.P11551331983002563713.a, A010879, A010879.P10561743211919002802.a]

end A063482

/-! ## A063482.P8532205018662091005

`(A267573(n+1)-A039702(n+1))*A007652(n+1)`
-/

namespace A063482.P8532205018662091005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A267573 (n + 1) - A039702 (n + 1)) * A007652 (n + 1)

end

end A063482.P8532205018662091005

namespace A063482

/-- `(A267573(n+1)-A039702(n+1))*A007652(n+1)` -/
def P8532205018662091005.Spec : Prop :=
  ∀ n, P8532205018662091005.a n = A063482 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8532205018662091005.correct : P8532205018662091005.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063482] [A063482.P8532205018662091005.a, A063482.P4442011673447271923.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A007652, A007652.P8278837090424156821.a, A039702, A039702.P9525350324369181383.a, A267573, A267573.P5530432348318331570.a, A010879, A010879.P10561743211919002802.a]

end A063482

/-! ## A063482.P5631889586948057063

`(A302660(n+1)-A038194(n+1))*A000040(n+1)`
-/

namespace A063482.P5631889586948057063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A302660 (n + 1) - A038194 (n + 1)) * A000040 (n + 1)

end

end A063482.P5631889586948057063

namespace A063482

/-- `(A302660(n+1)-A038194(n+1))*A000040(n+1)` -/
def P5631889586948057063.Spec : Prop :=
  ∀ n, P5631889586948057063.a n = A063482 (n + 1)

end A063482

/-! ## A063482.P3590751224782423213

`A007652(n+1)*A008578(n+2)`
-/

namespace A063482.P3590751224782423213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007652 (n + 1) * A008578 (n + 2)

end

end A063482.P3590751224782423213

namespace A063482

/-- `A007652(n+1)*A008578(n+2)` -/
def P3590751224782423213.Spec : Prop :=
  ∀ n, P3590751224782423213.a n = A063482 (n + 1)

end A063482

/-!
# A063483: S[A002808(n)] where S[] is Boris Stechkin's function (A055004) and A002808(n) are the composites.

The programs for A063483, there is no canonical definition to state claims against.
-/

/-! ## A063483.P5925727136584312316

`A055004(A141468(1+n))`
-/

namespace A063483.P5925727136584312316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055004 (A141468 (1 + n)).toNat

end

end A063483.P5925727136584312316

/-!
# A063484: Numbers k such that Omega(k+1) = 2*Omega(k), where Omega(k) is the number of prime divisors of k (with repetition).

The programs for A063484, the canonical program `A063484.P9182144271419891807` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063484 has offset 1).

The definition of A063484 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3970 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A063484.P9182144271419891807

`eq[2*A001222(n+1), A001222(n+2)]+1`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A063484

/-- `eq[2*A001222(n+1), A001222(n+2)]+1` -/
def P9182144271419891807.Spec : Prop :=
  ∀ n, (P9182144271419891807.a n : ℤ) = A063484 (n + 1)

theorem P9182144271419891807.correct : P9182144271419891807.Spec := by
  intro n
  simp only [A063484, Nat.add_sub_cancel]

end A063484

/-! ## A063484.P17795295125727742688

`eq[2, A001222(n+3)/A001222(n+2)]+2`
-/

namespace A063484.P17795295125727742688
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001222 (n + 3) : ℚ) / (A001222 (n + 2) : ℚ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℚ) = f2 j) n + 2

end

end A063484.P17795295125727742688

namespace A063484

/-- `eq[2, A001222(n+3)/A001222(n+2)]+2` -/
def P17795295125727742688.Spec : Prop :=
  ∀ n, (P17795295125727742688.a n : ℤ) = A063484 (n + 1)

end A063484

/-! ## A063484.P2235650283606242499

`eq[log2(A165825(n+1)), A001222(n+2)]+1`
-/

namespace A063484.P2235650283606242499
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A165825 (n + 1) : ℝ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (f2 j : ℝ)) n + 1

end

end A063484.P2235650283606242499

namespace A063484

/-- `eq[log2(A165825(n+1)), A001222(n+2)]+1` -/
def P2235650283606242499.Spec : Prop :=
  ∀ n, (P2235650283606242499.a n : ℤ) = A063484 (n + 1)

end A063484

/-! ## A063484.P9860025115226967732

`eq[2*A086436(A028310(n)), A001222(n+1)]`
-/

namespace A063484.P9860025115226967732
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A086436 (A028310 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A063484.P9860025115226967732

namespace A063484

/-- `eq[2*A086436(A028310(n)), A001222(n+1)]` -/
def P9860025115226967732.Spec : Prop :=
  ∀ n, (P9860025115226967732.a n : ℤ) = A063484 (n + 1)

end A063484

/-! ## A063484.P11227970465793714712

`eq[A073093(n+1), A105560(A168101(n))]`
-/

namespace A063484.P11227970465793714712
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073093 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105560 (A168101 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A063484.P11227970465793714712

namespace A063484

/-- `eq[A073093(n+1), A105560(A168101(n))]` -/
def P11227970465793714712.Spec : Prop :=
  ∀ n, (P11227970465793714712.a n : ℤ) = A063484 (n + 1)

end A063484

/-! ## A063484.P2229325404531202249

`eq[A061142(n+1), A165825(A233583(n+1))]`
-/

namespace A063484.P2229325404531202249
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061142 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165825 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A063484.P2229325404531202249

namespace A063484

/-- `eq[A061142(n+1), A165825(A233583(n+1))]` -/
def P2229325404531202249.Spec : Prop :=
  ∀ n, (P2229325404531202249.a n : ℤ) = A063484 (n + 1)

end A063484

/-! ## A063484.P1882460469077202056

`eq[A165824(A233583(n+1))², A165824(n+1)]`
-/

namespace A063484.P1882460469077202056
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165824 (A233583 (n + 1)).toNat ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165824 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A063484.P1882460469077202056

namespace A063484

/-- `eq[A165824(A233583(n+1))², A165824(n+1)]` -/
def P1882460469077202056.Spec : Prop :=
  ∀ n, (P1882460469077202056.a n : ℤ) = A063484 (n + 1)

end A063484

/-! ## A063484.P12031395444388342494

`eq[A165825(A233583(n+1))², A165825(n+1)]`
-/

namespace A063484.P12031395444388342494
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165825 (A233583 (n + 1)).toNat ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165825 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A063484.P12031395444388342494

namespace A063484

/-- `eq[A165825(A233583(n+1))², A165825(n+1)]` -/
def P12031395444388342494.Spec : Prop :=
  ∀ n, (P12031395444388342494.a n : ℤ) = A063484 (n + 1)

end A063484

/-! ## A063484.P13521500059936274138

`eq[A165830(A233583(n+1))², A165830(n+1)]`
-/

namespace A063484.P13521500059936274138
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165830 (A233583 (n + 1)).toNat ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165830 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A063484.P13521500059936274138

namespace A063484

/-- `eq[A165830(A233583(n+1))², A165830(n+1)]` -/
def P13521500059936274138.Spec : Prop :=
  ∀ n, (P13521500059936274138.a n : ℤ) = A063484 (n + 1)

end A063484

/-! ## A063484.P14040523065434022981

`eq[A165831(A233583(n+1))², A165831(n+1)]`
-/

namespace A063484.P14040523065434022981
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165831 (A233583 (n + 1)).toNat ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165831 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A063484.P14040523065434022981

namespace A063484

/-- `eq[A165831(A233583(n+1))², A165831(n+1)]` -/
def P14040523065434022981.Spec : Prop :=
  ∀ n, (P14040523065434022981.a n : ℤ) = A063484 (n + 1)

end A063484

/-!
# A063485: Composites of the form 2^(2^k)+3.

The programs for A063485, there is no canonical definition to state claims against.
-/

/-! ## A063485.P1457375831816721078

`A177334(A005583(n+2))+3`
-/

namespace A063485.P1457375831816721078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177334 (A005583 (n + 2)).toNat + 3

end

end A063485.P1457375831816721078

/-!
# A063486: a(n) = 2^(2^n) + 5.

The programs for A063486, the canonical program `A063486.P8364557207783819813` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063486 has offset 0).

The definition of A063486 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2^2^n+5` (program `A063486.P8364557207783819813`, by `A063486.P8364557207783819813.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A063486.P8364557207783819813

`2^2^n+5`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A063486

/-- `2^2^n+5` -/
def P8364557207783819813.Spec : Prop :=
  ∀ n, (P8364557207783819813.a n : ℤ) = A063486 n

theorem P8364557207783819813.correct : P8364557207783819813.Spec := by
  intro n
  simp only [A063486]

end A063486

/-! ## A063486.P14816914820591068810

`A168614(2^n)`
-/

namespace A063486.P14816914820591068810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168614 (2 ^ n)

end

end A063486.P14816914820591068810

namespace A063486

/-- `A168614(2^n)` -/
def P14816914820591068810.Spec : Prop :=
  ∀ n, P14816914820591068810.a n = A063486 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P14816914820591068810.correct : P14816914820591068810.Spec := by
  sequence_tactic Tactics.offset_window_closers [A063486] [A063486.P14816914820591068810.a, A063486.P8364557207783819813.a] []

end A063486

/-! ## A063486.P15535367014384857314

`abs(2-A130730(n))`
-/

namespace A063486.P15535367014384857314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 - A130730 n|

end

end A063486.P15535367014384857314

namespace A063486

/-- `abs(2-A130730(n))` -/
def P15535367014384857314.Spec : Prop :=
  ∀ n, P15535367014384857314.a n = A063486 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15535367014384857314.correct : P15535367014384857314.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063486] [A063486.P15535367014384857314.a, A063486.P8364557207783819813.a] [A130730, A130730.P6663149245363065236.a]

end A063486

/-! ## A063486.P6230175672386459019

`record[A329050(n)+5]`
-/

namespace A063486.P6230175672386459019
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329050 n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A063486.P6230175672386459019

namespace A063486

/-- `record[A329050(n)+5]` -/
def P6230175672386459019.Spec : Prop :=
  ∀ n, P6230175672386459019.a n = A063486 n

end A063486

/-!
# A063488: a(n) = (2*n-1)*(n^2 -n +2)/2.

The programs for A063488, the canonical program `A063488.P14329002850117938436` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063488 has offset 1).

The definition of A063488 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(2*(n+1)-1)*((n+1)²-(n+1)+2)/2` (program `A063488.P15228651372671502580`, by `A063488.P15228651372671502580.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A063488.P13914219183146612734

`ogf((1+2x+2x^2+x^3)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A063488.P13914219183146612734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 2, 1] [1, -4, 6, -4, 1] n

end

end A063488.P13914219183146612734

namespace A063488

/-- `ogf((1+2x+2x^2+x^3)/(1-4x+6x^2-4x^3+x^4))` -/
def P13914219183146612734.Spec : Prop :=
  ∀ n, P13914219183146612734.a n = A063488 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P13914219183146612734.correct : P13914219183146612734.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A063488, Nat.add_sub_cancel, A063488.P13914219183146612734.a, A063488.P14329002850117938436.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A063488

/-! ## A063488.P15228651372671502580

`(2*(n+1)-1)*((n+1)²-(n+1)+2)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A063488.P15228651372671502580
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((2 * (n + 1) : ℤ) - 1) * (((n + 1) ^ 2 : ℤ) - (n + 1 : ℤ) + 2) : ℚ) / 2

end

end A063488.P15228651372671502580

namespace A063488

/-- `(2*(n+1)-1)*((n+1)²-(n+1)+2)/2` -/
def P15228651372671502580.Spec : Prop :=
  ∀ n, P15228651372671502580.a n = (A063488 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P15228651372671502580.correct : P15228651372671502580.Spec := by
  intro n
  simp only [A063488, Nat.add_sub_cancel, A063488.P15228651372671502580.a, A063488.P14329002850117938436.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A063488

/-! ## A063488.P1778504264731201326

`∑[round(3/acot(n)²)]`
-/

namespace A063488.P1778504264731201326
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (3 / SequenceMachineLib.acot (n : ℝ) ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063488.P1778504264731201326

namespace A063488

/-- `∑[round(3/acot(n)²)]` -/
def P1778504264731201326.Spec : Prop :=
  ∀ n, P1778504264731201326.a n = A063488 (n + 1)

end A063488

/-! ## A063488.P14676694461396114959

`Δ[C(2+n², 2)/2]`
-/

namespace A063488.P14676694461396114959
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (2 + n ^ 2) 2 : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A063488.P14676694461396114959

namespace A063488

/-- `Δ[C(2+n², 2)/2]` -/
def P14676694461396114959.Spec : Prop :=
  ∀ n, P14676694461396114959.a n = (A063488 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P14676694461396114959.correct : P14676694461396114959.Spec := by
  intro n
  simp only [A063488, Nat.add_sub_cancel, A063488.P14676694461396114959.f1, A063488.P14676694461396114959.a, A063488.P14329002850117938436.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A063488

/-! ## A063488.P6926431840794357200

`(∑[n]+1)*record[xor(1, n)]`
-/

namespace A063488.P6926431840794357200
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j + 1) * f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

end

end A063488.P6926431840794357200

namespace A063488

/-- `(∑[n]+1)*record[xor(1, n)]` -/
def P6926431840794357200.Spec : Prop :=
  ∀ n, (P6926431840794357200.a n : ℤ) = A063488 (n + 1)

end A063488

/-! ## A063488.P9054206307068724932

`Δ[n²]*∑{#}[2, C(n, #)]`
-/

namespace A063488.P9054206307068724932
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) * ((∑ k ∈ Finset.range (f2 n + 1), Nat.choose n k : ℕ) : ℤ)

end

end A063488.P9054206307068724932

namespace A063488

/-- `Δ[n²]*∑{#}[2, C(n, #)]` -/
def P9054206307068724932.Spec : Prop :=
  ∀ n, P9054206307068724932.a n = A063488 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P9054206307068724932.correct : P9054206307068724932.Spec := by
  sequence_tactic Tactics.keepers_merged [A063488] [A063488.P9054206307068724932.f1, A063488.P9054206307068724932.f2, A063488.P9054206307068724932.a, A063488.P14329002850117938436.a] []

end A063488

/-! ## A063488.P5402062801480620333

`(∑[n]+1)*or(1, 2*n)`
-/

namespace A063488.P5402062801480620333
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j + 1) * Nat.lor 1 (2 * n)

end

end A063488.P5402062801480620333

namespace A063488

/-- `(∑[n]+1)*or(1, 2*n)` -/
def P5402062801480620333.Spec : Prop :=
  ∀ n, (P5402062801480620333.a n : ℤ) = A063488 (n + 1)

end A063488

/-! ## A063488.P7051884093985955506

`xor(1, 2*n)*(∑[n]+1)`
-/

namespace A063488.P7051884093985955506
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (2 * n) * (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A063488.P7051884093985955506

namespace A063488

/-- `xor(1, 2*n)*(∑[n]+1)` -/
def P7051884093985955506.Spec : Prop :=
  ∀ n, (P7051884093985955506.a n : ℤ) = A063488 (n + 1)

end A063488

/-! ## A063488.P6928906648946503372

`∑[∑[a(n-1)+6]]` with `a(0)=1, a(1)=4, a(2)=9`
-/

namespace A063488.P6928906648946503372
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 4, 9] fun n f2 =>
  f2 (n - 1) + 6

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063488.P6928906648946503372

namespace A063488

/-- `∑[∑[a(n-1)+6]]` -/
def P6928906648946503372.Spec : Prop :=
  ∀ n, (P6928906648946503372.a n : ℤ) = A063488 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P6928906648946503372.correct : P6928906648946503372.Spec := by
  sequence_tactic Tactics.offset_window_closers [A063488] [A063488.P6928906648946503372.f2, A063488.P6928906648946503372.f1, A063488.P6928906648946503372.a, A063488.P14329002850117938436.a] []

end A063488

/-! ## A063488.P10870145584300480469

`3*n²+a(n-1)+2` with `a(0)=1`
-/

namespace A063488.P10870145584300480469
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  3 * n ^ 2 + (a (n - 1) + 2)

end

end A063488.P10870145584300480469

namespace A063488

/-- `3*n²+a(n-1)+2` -/
def P10870145584300480469.Spec : Prop :=
  ∀ n, (P10870145584300480469.a n : ℤ) = A063488 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P10870145584300480469.correct : P10870145584300480469.Spec := by
  sequence_tactic Tactics.keepers_merged [A063488] [A063488.P10870145584300480469.a, A063488.P14329002850117938436.a] []

end A063488

/-! ## A063488.P16758664476181867043

`n^3-∑[a(n-1)-3]` with `a(0)=-1`
-/

namespace A063488.P16758664476181867043
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [-1] fun n f1 =>
  f1 (n - 1) - 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 3 : ℤ) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063488.P16758664476181867043

namespace A063488

/-- `n^3-∑[a(n-1)-3]` -/
def P16758664476181867043.Spec : Prop :=
  ∀ n, P16758664476181867043.a n = A063488 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P16758664476181867043.correct : P16758664476181867043.Spec := by
  sequence_tactic Tactics.keepers_merged [A063488] [A063488.P16758664476181867043.f1, A063488.P16758664476181867043.a, A063488.P14329002850117938436.a] []

end A063488

/-! ## A063488.P7325398454042647965

`(2*n+1)*(C(n+2, 2)-n)`
-/

namespace A063488.P7325398454042647965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n + 1 : ℤ) * ((Nat.choose (n + 2) 2 : ℤ) - (n : ℤ))

end

end A063488.P7325398454042647965

namespace A063488

/-- `(2*n+1)*(C(n+2, 2)-n)` -/
def P7325398454042647965.Spec : Prop :=
  ∀ n, P7325398454042647965.a n = A063488 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7325398454042647965.correct : P7325398454042647965.Spec := by
  intro n
  simp only [A063488, Nat.add_sub_cancel, A063488.P7325398454042647965.a, A063488.P14329002850117938436.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A063488

/-! ## A063488.P11090215258720235970

`a(n-1)+3*n*n+2` with `a(0)=1`
-/

namespace A063488.P11090215258720235970
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (3 * (n * n) + 2)

end

end A063488.P11090215258720235970

namespace A063488

/-- `a(n-1)+3*n*n+2` -/
def P11090215258720235970.Spec : Prop :=
  ∀ n, (P11090215258720235970.a n : ℤ) = A063488 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P11090215258720235970.correct : P11090215258720235970.Spec := by
  sequence_tactic Tactics.keepers_merged [A063488] [A063488.P11090215258720235970.a, A063488.P14329002850117938436.a] []

end A063488

/-! ## A063488.P14732340272877700319

`lcm(n+1, n²)+∑[n+2]-1`
-/

namespace A063488.P14732340272877700319
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lcm (n + 1) (n ^ 2) : ℤ) + (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 1)

end

end A063488.P14732340272877700319

namespace A063488

/-- `lcm(n+1, n²)+∑[n+2]-1` -/
def P14732340272877700319.Spec : Prop :=
  ∀ n, P14732340272877700319.a n = A063488 (n + 1)

end A063488

/-! ## A063488.P16088897001112457950

`∑[n+1]+lcm(n, ∑[2*n]+1)`
-/

namespace A063488.P16088897001112457950
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + Nat.lcm n (∑ j ∈ Finset.range (n + 1), f2 j + 1)

end

end A063488.P16088897001112457950

namespace A063488

/-- `∑[n+1]+lcm(n, ∑[2*n]+1)` -/
def P16088897001112457950.Spec : Prop :=
  ∀ n, (P16088897001112457950.a n : ℤ) = A063488 (n + 1)

end A063488

/-! ## A063488.P3530691174284357078

`Δ[C(n, 2)*∑[n]]+2*n+1`
-/

namespace A063488.P3530691174284357078
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2 * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) + (2 * n + 1 : ℤ)

end

end A063488.P3530691174284357078

namespace A063488

/-- `Δ[C(n, 2)*∑[n]]+2*n+1` -/
def P3530691174284357078.Spec : Prop :=
  ∀ n, P3530691174284357078.a n = A063488 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P3530691174284357078.correct : P3530691174284357078.Spec := by
  sequence_tactic Tactics.offset_window_closers [A063488] [A063488.P3530691174284357078.f2, A063488.P3530691174284357078.f1, A063488.P3530691174284357078.a, A063488.P14329002850117938436.a] []

end A063488

/-! ## A063488.P4433571640815925507

`C(n+1, 2)*Δ[n²]+2*n+1`
-/

namespace A063488.P4433571640815925507
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (n + 1) 2 : ℤ) * ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) + (2 * n + 1 : ℤ)

end

end A063488.P4433571640815925507

namespace A063488

/-- `C(n+1, 2)*Δ[n²]+2*n+1` -/
def P4433571640815925507.Spec : Prop :=
  ∀ n, P4433571640815925507.a n = A063488 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P4433571640815925507.correct : P4433571640815925507.Spec := by
  intro n
  simp only [A063488, Nat.add_sub_cancel, A063488.P4433571640815925507.f1, A063488.P4433571640815925507.a, A063488.P14329002850117938436.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A063488

/-! ## A063488.P14329002850117938436

`(2*n+1)*C(n+1, 2)+2*n+1`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A063488

/-- `(2*n+1)*C(n+1, 2)+2*n+1` -/
def P14329002850117938436.Spec : Prop :=
  ∀ n, (P14329002850117938436.a n : ℤ) = A063488 (n + 1)

theorem P14329002850117938436.correct : P14329002850117938436.Spec := by
  intro n
  simp only [A063488, Nat.add_sub_cancel]

end A063488

/-! ## A063488.P1452529752036935268

`lcm(2*n+1, n²+n)/2+2*n+1`
-/

namespace A063488.P1452529752036935268
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lcm (2 * n + 1) (n ^ 2 + n) : ℚ) / 2 + (2 * n + 1 : ℚ)

end

end A063488.P1452529752036935268

namespace A063488

/-- `lcm(2*n+1, n²+n)/2+2*n+1` -/
def P1452529752036935268.Spec : Prop :=
  ∀ n, P1452529752036935268.a n = (A063488 (n + 1) : ℚ)

end A063488

/-! ## A063488.P5083006209094175859

`(2*n+1)*∑[n%(n+1)]+2*n+1`
-/

namespace A063488.P5083006209094175859
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n + 1) * (∑ j ∈ Finset.range (n + 1), f1 j) + (2 * n + 1)

end

end A063488.P5083006209094175859

namespace A063488

/-- `(2*n+1)*∑[n%(n+1)]+2*n+1` -/
def P5083006209094175859.Spec : Prop :=
  ∀ n, (P5083006209094175859.a n : ℤ) = A063488 (n + 1)

end A063488

/-!
# A063489: a(n) = (2*n-1)*(5*n^2-5*n+6)/6.

The programs for A063489, the canonical program `A063489.P9136806150699106916` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063489 has offset 1).

The definition of A063489 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(2*(n+1)-1)*(5*(n+1)²-5*(n+1)+6)/6` (program `A063489.P3220628916628157520`, by `A063489.P3220628916628157520.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A063489.P3341645616429938627

`ogf((1+4x+4x^2+x^3)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A063489.P3341645616429938627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 4, 4, 1] [1, -4, 6, -4, 1] n

end

end A063489.P3341645616429938627

namespace A063489

/-- `ogf((1+4x+4x^2+x^3)/(1-4x+6x^2-4x^3+x^4))` -/
def P3341645616429938627.Spec : Prop :=
  ∀ n, P3341645616429938627.a n = A063489 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P3341645616429938627.correct : P3341645616429938627.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A063489, Nat.add_sub_cancel, A063489.P3341645616429938627.a, A063489.P9136806150699106916.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A063489

/-! ## A063489.P3220628916628157520

`(2*(n+1)-1)*(5*(n+1)²-5*(n+1)+6)/6`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A063489.P3220628916628157520
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((2 * (n + 1) : ℤ) - 1) * ((5 * (n + 1) ^ 2 : ℤ) - (5 * (n + 1) : ℤ) + 6) : ℚ) / 6

end

end A063489.P3220628916628157520

namespace A063489

/-- `(2*(n+1)-1)*(5*(n+1)²-5*(n+1)+6)/6` -/
def P3220628916628157520.Spec : Prop :=
  ∀ n, P3220628916628157520.a n = (A063489 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P3220628916628157520.correct : P3220628916628157520.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A063489, Nat.add_sub_cancel, A063489.P3220628916628157520.a, A063489.P9136806150699106916.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A063489, Nat.add_sub_cancel, A063489.P3220628916628157520.a, A063489.P9136806150699106916.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A063489

/-! ## A063489.P9136806150699106916

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=1, a(1)=8, a(2)=30, a(3)=77`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A063489

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P9136806150699106916.Spec : Prop :=
  ∀ n, P9136806150699106916.a n = A063489 (n + 1)

theorem P9136806150699106916.correct : P9136806150699106916.Spec := by
  intro n
  simp only [A063489, Nat.add_sub_cancel]

end A063489

/-! ## A063489.P15290672027813315816

`∑[or(2, 5*n²)]-1`
-/

namespace A063489.P15290672027813315816
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 2 (5 * n ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 1

end

end A063489.P15290672027813315816

namespace A063489

/-- `∑[or(2, 5*n²)]-1` -/
def P15290672027813315816.Spec : Prop :=
  ∀ n, P15290672027813315816.a n = A063489 (n + 1)

end A063489

/-! ## A063489.P10608651110263586751

`∑[xor(2, 5*n²)]-1`
-/

namespace A063489.P10608651110263586751
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 2 (5 * n ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 1

end

end A063489.P10608651110263586751

namespace A063489

/-- `∑[xor(2, 5*n²)]-1` -/
def P10608651110263586751.Spec : Prop :=
  ∀ n, P10608651110263586751.a n = A063489 (n + 1)

end A063489

/-! ## A063489.P10513632047358946859

`∑[∑[a(n-1)+10]]` with `a(0)=1, a(1)=6, a(2)=15`
-/

namespace A063489.P10513632047358946859
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 6, 15] fun n f2 =>
  f2 (n - 1) + 10

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063489.P10513632047358946859

namespace A063489

/-- `∑[∑[a(n-1)+10]]` -/
def P10513632047358946859.Spec : Prop :=
  ∀ n, (P10513632047358946859.a n : ℤ) = A063489 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P10513632047358946859.correct : P10513632047358946859.Spec := by
  sequence_tactic Tactics.keepers_merged [A063489] [A063489.P10513632047358946859.f2, A063489.P10513632047358946859.f1, A063489.P10513632047358946859.a, A063489.P9136806150699106916.a] []

end A063489

/-! ## A063489.P10284055286571554817

`2+a(n-1)+5*n²` with `a(0)=1`
-/

namespace A063489.P10284055286571554817
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  2 + a (n - 1) + 5 * n ^ 2

end

end A063489.P10284055286571554817

namespace A063489

/-- `2+a(n-1)+5*n²` -/
def P10284055286571554817.Spec : Prop :=
  ∀ n, (P10284055286571554817.a n : ℤ) = A063489 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P10284055286571554817.correct : P10284055286571554817.Spec := by
  sequence_tactic Tactics.keepers_merged [A063489] [A063489.P10284055286571554817.a, A063489.P9136806150699106916.a] []

end A063489

/-! ## A063489.P11073900178497295510

`∑[A010001(n)]`
-/

namespace A063489.P11073900178497295510
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010001 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063489.P11073900178497295510

namespace A063489

/-- `∑[A010001(n)]` -/
def P11073900178497295510.Spec : Prop :=
  ∀ n, P11073900178497295510.a n = A063489 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11073900178497295510.correct : P11073900178497295510.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063489] [A063489.P11073900178497295510.f1, A063489.P11073900178497295510.a, A063489.P9136806150699106916.a] [A010001, A010001.P11700790750139267510.a]

end A063489

/-! ## A063489.P16122035425385308998

`∑[A212656(n)]+n`
-/

namespace A063489.P16122035425385308998
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212656 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A063489.P16122035425385308998

namespace A063489

/-- `∑[A212656(n)]+n` -/
def P16122035425385308998.Spec : Prop :=
  ∀ n, P16122035425385308998.a n = A063489 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16122035425385308998.correct : P16122035425385308998.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063489] [A063489.P16122035425385308998.f1, A063489.P16122035425385308998.a, A063489.P9136806150699106916.a] [A212656, A212656.P2315777106201839583.a]

end A063489

/-! ## A063489.P18367933224423170141

`A001845(n)+∑[n²]`
-/

namespace A063489.P18367933224423170141
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001845 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A063489.P18367933224423170141

namespace A063489

/-- `A001845(n)+∑[n²]` -/
def P18367933224423170141.Spec : Prop :=
  ∀ n, P18367933224423170141.a n = A063489 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18367933224423170141.correct : P18367933224423170141.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063489] [A063489.P18367933224423170141.f1, A063489.P18367933224423170141.a, A063489.P9136806150699106916.a] [A001845, A001845.P9018449198624787926.a]

end A063489

/-! ## A063489.P15376024926361943274

`∑[A005899(n)+n²]`
-/

namespace A063489.P15376024926361943274
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005899 n + (n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063489.P15376024926361943274

namespace A063489

/-- `∑[A005899(n)+n²]` -/
def P15376024926361943274.Spec : Prop :=
  ∀ n, P15376024926361943274.a n = A063489 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15376024926361943274.correct : P15376024926361943274.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063489] [A063489.P15376024926361943274.f1, A063489.P15376024926361943274.a, A063489.P9136806150699106916.a] [A005899, A005899.P4162979677913820766.a]

end A063489

/-! ## A063489.P5593452141161166550

`∑[A005897(n)-n²]`
-/

namespace A063489.P5593452141161166550
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005897 n - (n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063489.P5593452141161166550

namespace A063489

/-- `∑[A005897(n)-n²]` -/
def P5593452141161166550.Spec : Prop :=
  ∀ n, P5593452141161166550.a n = A063489 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5593452141161166550.correct : P5593452141161166550.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063489] [A063489.P5593452141161166550.f1, A063489.P5593452141161166550.a, A063489.P9136806150699106916.a] [A005897, A005897.P17448091336519590882.a]

end A063489

/-! ## A063489.P13558959009973944181

`A005898(n)-∑[n²]`
-/

namespace A063489.P13558959009973944181
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005898 n - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A063489.P13558959009973944181

namespace A063489

/-- `A005898(n)-∑[n²]` -/
def P13558959009973944181.Spec : Prop :=
  ∀ n, P13558959009973944181.a n = A063489 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13558959009973944181.correct : P13558959009973944181.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063489] [A063489.P13558959009973944181.f1, A063489.P13558959009973944181.a, A063489.P9136806150699106916.a] [A005898, A005898.P8127451400230703254.a]

end A063489

/-! ## A063489.P9163977950269468966

`A100179(n+1)-n²`
-/

namespace A063489.P9163977950269468966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100179 (n + 1) - (n ^ 2 : ℤ)

end

end A063489.P9163977950269468966

namespace A063489

/-- `A100179(n+1)-n²` -/
def P9163977950269468966.Spec : Prop :=
  ∀ n, P9163977950269468966.a n = A063489 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9163977950269468966.correct : P9163977950269468966.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063489] [A063489.P9163977950269468966.a, A063489.P9136806150699106916.a] [A100179, A100179.P14615233005988607207.a]

end A063489

/-! ## A063489.P5051663543617577530

`ceil(A005902(n)/2+n)`
-/

namespace A063489.P5051663543617577530
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A005902 n : ℚ) / 2 + (n : ℚ)⌉

end

end A063489.P5051663543617577530

namespace A063489

/-- `ceil(A005902(n)/2+n)` -/
def P5051663543617577530.Spec : Prop :=
  ∀ n, P5051663543617577530.a n = A063489 (n + 1)

end A063489

/-! ## A063489.P3441626626340010335

`∑[∑[A086570(n)]+n²]`
-/

namespace A063489.P3441626626340010335
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086570 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + (n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063489.P3441626626340010335

namespace A063489

/-- `∑[∑[A086570(n)]+n²]` -/
def P3441626626340010335.Spec : Prop :=
  ∀ n, P3441626626340010335.a n = A063489 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3441626626340010335.correct : P3441626626340010335.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063489] [A063489.P3441626626340010335.f2, A063489.P3441626626340010335.f1, A063489.P3441626626340010335.a, A063489.P9136806150699106916.a] [A086570, A086570.P15483017018617119698.a]

end A063489

/-! ## A063489.P6820414138063234404

`A002412(n+1)+n^3`
-/

namespace A063489.P6820414138063234404
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002412 (n + 1) + (n ^ 3 : ℤ)

end

end A063489.P6820414138063234404

namespace A063489

/-- `A002412(n+1)+n^3` -/
def P6820414138063234404.Spec : Prop :=
  ∀ n, P6820414138063234404.a n = A063489 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6820414138063234404.correct : P6820414138063234404.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063489] [A063489.P6820414138063234404.a, A063489.P9136806150699106916.a] [A002412, A002412.P686406262473725018.a]

end A063489

/-! ## A063489.P1746069018337519378

`∑[A273982(n+1)]-n²`
-/

namespace A063489.P1746069018337519378
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273982 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n ^ 2 : ℤ)

end

end A063489.P1746069018337519378

namespace A063489

/-- `∑[A273982(n+1)]-n²` -/
def P1746069018337519378.Spec : Prop :=
  ∀ n, P1746069018337519378.a n = A063489 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1746069018337519378.correct : P1746069018337519378.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063489] [A063489.P1746069018337519378.f1, A063489.P1746069018337519378.a, A063489.P9136806150699106916.a] [A273982, A273982.P14215871611992905758.a]

end A063489

/-! ## A063489.P2043182354344270760

`∑[n*(5*n+2)+2-A004277(n)]`
-/

namespace A063489.P2043182354344270760
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n * (5 * n + 2) + 2 : ℤ) - A004277 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063489.P2043182354344270760

namespace A063489

/-- `∑[n*(5*n+2)+2-A004277(n)]` -/
def P2043182354344270760.Spec : Prop :=
  ∀ n, P2043182354344270760.a n = A063489 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2043182354344270760.correct : P2043182354344270760.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063489] [A063489.P2043182354344270760.f1, A063489.P2043182354344270760.a, A063489.P9136806150699106916.a] [A004277, A004277.P16884561295845951342.a]

end A063489

/-! ## A063489.P8395699794816592641

`A059270(n)+A005894(n)`
-/

namespace A063489.P8395699794816592641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059270 n + A005894 n

end

end A063489.P8395699794816592641

namespace A063489

/-- `A059270(n)+A005894(n)` -/
def P8395699794816592641.Spec : Prop :=
  ∀ n, P8395699794816592641.a n = A063489 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8395699794816592641.correct : P8395699794816592641.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063489] [A063489.P8395699794816592641.a, A063489.P9136806150699106916.a] [A005894, A005894.P8041375310560838070.a, A059270, A059270.P10030755250085824300.a]

end A063489

/-!
# A063490: a(n) = (2*n - 1)*(7*n^2 - 7*n + 6)/6.

The programs for A063490, the canonical program `A063490.P3741481667960660483` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063490 has offset 1).

The definition of A063490 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(2*(n+1)-1)*(7*(n+1)²-7*(n+1)+6)/6` (program `A063490.P6221028132095457256`, by `A063490.P6221028132095457256.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A063490.P17162626452615633572

`ogf((1+6x+6x^2+x^3)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A063490.P17162626452615633572
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 6, 6, 1] [1, -4, 6, -4, 1] n

end

end A063490.P17162626452615633572

namespace A063490

/-- `ogf((1+6x+6x^2+x^3)/(1-4x+6x^2-4x^3+x^4))` -/
def P17162626452615633572.Spec : Prop :=
  ∀ n, P17162626452615633572.a n = A063490 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P17162626452615633572.correct : P17162626452615633572.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A063490, Nat.add_sub_cancel, A063490.P17162626452615633572.a, A063490.P3741481667960660483.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A063490

/-! ## A063490.P6221028132095457256

`(2*(n+1)-1)*(7*(n+1)²-7*(n+1)+6)/6`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A063490.P6221028132095457256
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((2 * (n + 1) : ℤ) - 1) * ((7 * (n + 1) ^ 2 : ℤ) - (7 * (n + 1) : ℤ) + 6) : ℚ) / 6

end

end A063490.P6221028132095457256

namespace A063490

/-- `(2*(n+1)-1)*(7*(n+1)²-7*(n+1)+6)/6` -/
def P6221028132095457256.Spec : Prop :=
  ∀ n, P6221028132095457256.a n = (A063490 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P6221028132095457256.correct : P6221028132095457256.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A063490, Nat.add_sub_cancel, A063490.P6221028132095457256.a, A063490.P3741481667960660483.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A063490, Nat.add_sub_cancel, A063490.P6221028132095457256.a, A063490.P3741481667960660483.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A063490

/-! ## A063490.P3741481667960660483

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=1, a(1)=10, a(2)=40, a(3)=105`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A063490

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P3741481667960660483.Spec : Prop :=
  ∀ n, P3741481667960660483.a n = A063490 (n + 1)

theorem P3741481667960660483.correct : P3741481667960660483.Spec := by
  intro n
  simp only [A063490, Nat.add_sub_cancel]

end A063490

/-! ## A063490.P5493528908126660901

`n-∑[xor(7*n², -1)]`
-/

namespace A063490.P5493528908126660901
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (7 * n ^ 2 : ℤ) (-1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063490.P5493528908126660901

namespace A063490

/-- `n-∑[xor(7*n², -1)]` -/
def P5493528908126660901.Spec : Prop :=
  ∀ n, P5493528908126660901.a n = A063490 (n + 1)

end A063490

/-! ## A063490.P7496272340565167715

`∑[1+lcm(n, 7*n²)]+n`
-/

namespace A063490.P7496272340565167715
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + Nat.lcm n (7 * n ^ 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + n

end

end A063490.P7496272340565167715

namespace A063490

/-- `∑[1+lcm(n, 7*n²)]+n` -/
def P7496272340565167715.Spec : Prop :=
  ∀ n, (P7496272340565167715.a n : ℤ) = A063490 (n + 1)

end A063490

/-! ## A063490.P14203367038959900004

`2+7*n²+a(n-1)` with `a(0)=1`
-/

namespace A063490.P14203367038959900004
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  2 + (7 * n ^ 2 + a (n - 1))

end

end A063490.P14203367038959900004

namespace A063490

/-- `2+7*n²+a(n-1)` -/
def P14203367038959900004.Spec : Prop :=
  ∀ n, (P14203367038959900004.a n : ℤ) = A063490 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P14203367038959900004.correct : P14203367038959900004.Spec := by
  sequence_tactic Tactics.keepers_merged [A063490] [A063490.P14203367038959900004.a, A063490.P3741481667960660483.a] []

end A063490

/-! ## A063490.P2947782747645446195

`∑[7*n²+n+1]-C(n, 2)`
-/

namespace A063490.P2947782747645446195
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7 * n ^ 2 + (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (Nat.choose n 2 : ℤ)

end

end A063490.P2947782747645446195

namespace A063490

/-- `∑[7*n²+n+1]-C(n, 2)` -/
def P2947782747645446195.Spec : Prop :=
  ∀ n, P2947782747645446195.a n = A063490 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P2947782747645446195.correct : P2947782747645446195.Spec := by
  sequence_tactic Tactics.keepers_merged [A063490] [A063490.P2947782747645446195.f1, A063490.P2947782747645446195.a, A063490.P3741481667960660483.a] []

end A063490

/-! ## A063490.P2628872394667923705

`Δ[n²²-C(n², 2)]+∑[n²]`
-/

namespace A063490.P2628872394667923705
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n ^ 2) ^ 2 : ℤ) - (Nat.choose (n ^ 2) 2 : ℤ)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

end

end A063490.P2628872394667923705

namespace A063490

/-- `Δ[n²²-C(n², 2)]+∑[n²]` -/
def P2628872394667923705.Spec : Prop :=
  ∀ n, P2628872394667923705.a n = A063490 (n + 1)

end A063490

/-! ## A063490.P15971190220164560417

`∑[∑[a(n-1)+14]+n+1]` with `a(0)=0, a(1)=7, a(2)=20`
-/

namespace A063490.P15971190220164560417
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 7, 20] fun n f2 =>
  f2 (n - 1) + 14

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063490.P15971190220164560417

namespace A063490

/-- `∑[∑[a(n-1)+14]+n+1]` -/
def P15971190220164560417.Spec : Prop :=
  ∀ n, (P15971190220164560417.a n : ℤ) = A063490 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P15971190220164560417.correct : P15971190220164560417.Spec := by
  sequence_tactic Tactics.offset_window_closers [A063490] [A063490.P15971190220164560417.f2, A063490.P15971190220164560417.f1, A063490.P15971190220164560417.a, A063490.P3741481667960660483.a] []

end A063490

/-! ## A063490.P6973907426787803203

`C(2*n+1, 3)+(2*n+1)*∑[n+1]`
-/

namespace A063490.P6973907426787803203
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 * n + 1) 3 + (2 * n + 1) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A063490.P6973907426787803203

namespace A063490

/-- `C(2*n+1, 3)+(2*n+1)*∑[n+1]` -/
def P6973907426787803203.Spec : Prop :=
  ∀ n, (P6973907426787803203.a n : ℤ) = A063490 (n + 1)

end A063490

/-! ## A063490.P17610713651424602967

`∑[A005919(n)]`
-/

namespace A063490.P17610713651424602967
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005919 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063490.P17610713651424602967

namespace A063490

/-- `∑[A005919(n)]` -/
def P17610713651424602967.Spec : Prop :=
  ∀ n, P17610713651424602967.a n = A063490 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17610713651424602967.correct : P17610713651424602967.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063490] [A063490.P17610713651424602967.f1, A063490.P17610713651424602967.a, A063490.P3741481667960660483.a] [A005919, A005919.P11472428845517152074.a]

end A063490

/-! ## A063490.P3417662819517681247

`∑[A247541(n)]+n`
-/

namespace A063490.P3417662819517681247
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247541 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A063490.P3417662819517681247

namespace A063490

/-- `∑[A247541(n)]+n` -/
def P3417662819517681247.Spec : Prop :=
  ∀ n, P3417662819517681247.a n = A063490 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3417662819517681247.correct : P3417662819517681247.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063490] [A063490.P3417662819517681247.f1, A063490.P3417662819517681247.a, A063490.P3741481667960660483.a] [A247541, A247541.P3935640903610456510.a]

end A063490

/-! ## A063490.P2741979252326604869

`A051662(n)+n^3`
-/

namespace A063490.P2741979252326604869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051662 n + (n ^ 3 : ℤ)

end

end A063490.P2741979252326604869

namespace A063490

/-- `A051662(n)+n^3` -/
def P2741979252326604869.Spec : Prop :=
  ∀ n, P2741979252326604869.a n = A063490 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2741979252326604869.correct : P2741979252326604869.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063490] [A063490.P2741979252326604869.a, A063490.P3741481667960660483.a] [A051662, A051662.P16896404761024474517.a]

end A063490

/-! ## A063490.P11038127145844769100

`∑[A005897(n)+n²]`
-/

namespace A063490.P11038127145844769100
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005897 n + (n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063490.P11038127145844769100

namespace A063490

/-- `∑[A005897(n)+n²]` -/
def P11038127145844769100.Spec : Prop :=
  ∀ n, P11038127145844769100.a n = A063490 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11038127145844769100.correct : P11038127145844769100.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063490] [A063490.P11038127145844769100.f1, A063490.P11038127145844769100.a, A063490.P3741481667960660483.a] [A005897, A005897.P17448091336519590882.a]

end A063490

/-! ## A063490.P8608370238964218401

`A005898(n)+∑[n²]`
-/

namespace A063490.P8608370238964218401
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005898 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A063490.P8608370238964218401

namespace A063490

/-- `A005898(n)+∑[n²]` -/
def P8608370238964218401.Spec : Prop :=
  ∀ n, P8608370238964218401.a n = A063490 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8608370238964218401.correct : P8608370238964218401.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063490] [A063490.P8608370238964218401.f1, A063490.P8608370238964218401.a, A063490.P3741481667960660483.a] [A005898, A005898.P8127451400230703254.a]

end A063490

/-! ## A063490.P6130893755684150285

`∑[A008527(n)-n²]`
-/

namespace A063490.P6130893755684150285
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008527 n - (n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063490.P6130893755684150285

namespace A063490

/-- `∑[A008527(n)-n²]` -/
def P6130893755684150285.Spec : Prop :=
  ∀ n, P6130893755684150285.a n = A063490 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6130893755684150285.correct : P6130893755684150285.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063490] [A063490.P6130893755684150285.f1, A063490.P6130893755684150285.a, A063490.P3741481667960660483.a] [A008527, A008527.P465163722049944829.a]

end A063490

/-! ## A063490.P4159425168029764211

`A057813(n)-∑[n²]`
-/

namespace A063490.P4159425168029764211
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057813 n - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A063490.P4159425168029764211

namespace A063490

/-- `A057813(n)-∑[n²]` -/
def P4159425168029764211.Spec : Prop :=
  ∀ n, P4159425168029764211.a n = A063490 (n + 1)

end A063490

/-! ## A063490.P17434583632965567866

`A169607(n)+Δ[n²]`
-/

namespace A063490.P17434583632965567866
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169607 n + ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A063490.P17434583632965567866

namespace A063490

/-- `A169607(n)+Δ[n²]` -/
def P17434583632965567866.Spec : Prop :=
  ∀ n, P17434583632965567866.a n = A063490 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17434583632965567866.correct : P17434583632965567866.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063490] [A063490.P17434583632965567866.f1, A063490.P17434583632965567866.a, A063490.P3741481667960660483.a] [A169607, A169607.P7800631698044335545.a, A000330, A000330.P6574240937923917945.a]

end A063490

/-! ## A063490.P10786657418563178170

`A048395(n)+∑[(n+1)²]`
-/

namespace A063490.P10786657418563178170
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048395 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A063490.P10786657418563178170

namespace A063490

/-- `A048395(n)+∑[(n+1)²]` -/
def P10786657418563178170.Spec : Prop :=
  ∀ n, P10786657418563178170.a n = A063490 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10786657418563178170.correct : P10786657418563178170.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063490] [A063490.P10786657418563178170.f1, A063490.P10786657418563178170.a, A063490.P3741481667960660483.a] [A048395, A048395.P3571630861933578872.a]

end A063490

/-! ## A063490.P7709853525860931496

`abs(1-∑[7*A000290(n)+2])`
-/

namespace A063490.P7709853525860931496
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  7 * A000290 n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - ∑ j ∈ Finset.range (n + 1), f1 j|

end

end A063490.P7709853525860931496

namespace A063490

/-- `abs(1-∑[7*A000290(n)+2])` -/
def P7709853525860931496.Spec : Prop :=
  ∀ n, P7709853525860931496.a n = A063490 (n + 1)

end A063490

/-!
# A063491: a(n) = (2*n - 1)*(3*n^2 - 3*n + 2)/2.

The programs for A063491, the canonical program `A063491.P10484467690369194705` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063491 has offset 1).

The definition of A063491 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(2*(n+1)-1)*(3*(n+1)²-3*(n+1)+2)/2` (program `A063491.P16488643389118328320`, by `A063491.P16488643389118328320.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A063491.P12807924317340246116

`ogf((1+8x+8x^2+x^3)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A063491.P12807924317340246116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 8, 8, 1] [1, -4, 6, -4, 1] n

end

end A063491.P12807924317340246116

namespace A063491

/-- `ogf((1+8x+8x^2+x^3)/(1-4x+6x^2-4x^3+x^4))` -/
def P12807924317340246116.Spec : Prop :=
  ∀ n, P12807924317340246116.a n = A063491 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P12807924317340246116.correct : P12807924317340246116.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A063491, Nat.add_sub_cancel, A063491.P12807924317340246116.a, A063491.P10484467690369194705.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A063491

/-! ## A063491.P16488643389118328320

`(2*(n+1)-1)*(3*(n+1)²-3*(n+1)+2)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A063491.P16488643389118328320
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((2 * (n + 1) : ℤ) - 1) * ((3 * (n + 1) ^ 2 : ℤ) - (3 * (n + 1) : ℤ) + 2) : ℚ) / 2

end

end A063491.P16488643389118328320

namespace A063491

/-- `(2*(n+1)-1)*(3*(n+1)²-3*(n+1)+2)/2` -/
def P16488643389118328320.Spec : Prop :=
  ∀ n, P16488643389118328320.a n = (A063491 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P16488643389118328320.correct : P16488643389118328320.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A063491, Nat.add_sub_cancel, A063491.P16488643389118328320.a, A063491.P10484467690369194705.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A063491, Nat.add_sub_cancel, A063491.P16488643389118328320.a, A063491.P10484467690369194705.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A063491

/-! ## A063491.P10484467690369194705

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=1, a(1)=12, a(2)=50, a(3)=133`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A063491

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P10484467690369194705.Spec : Prop :=
  ∀ n, P10484467690369194705.a n = A063491 (n + 1)

theorem P10484467690369194705.correct : P10484467690369194705.Spec := by
  intro n
  simp only [A063491, Nat.add_sub_cancel]

end A063491

/-! ## A063491.P5303882309783670558

`A005448(n+1)*A005408(n)`
-/

namespace A063491.P5303882309783670558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005448 (n + 1) * A005408 n

end

end A063491.P5303882309783670558

namespace A063491

/-- `A005448(n+1)*A005408(n)` -/
def P5303882309783670558.Spec : Prop :=
  ∀ n, P5303882309783670558.a n = A063491 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5303882309783670558.correct : P5303882309783670558.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063491] [A063491.P5303882309783670558.a, A063491.P10484467690369194705.a] [A005408, A005408.P17437947328870227736.a, A005448, A005448.P14949464415193466178.a]

end A063491

/-! ## A063491.P10738867994433689227

`A004188(n+1)+A004188(n)`
-/

namespace A063491.P10738867994433689227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004188 (n + 1) + A004188 n

end

end A063491.P10738867994433689227

namespace A063491

/-- `A004188(n+1)+A004188(n)` -/
def P10738867994433689227.Spec : Prop :=
  ∀ n, P10738867994433689227.a n = A063491 (n + 1)

end A063491

/-! ## A063491.P13342434356203838163

`∑[ceil(atan(n+1)+(3*n)²)]`
-/

namespace A063491.P13342434356203838163
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.arctan (n + 1 : ℝ) + ((3 * n) ^ 2 : ℝ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063491.P13342434356203838163

namespace A063491

/-- `∑[ceil(atan(n+1)+(3*n)²)]` -/
def P13342434356203838163.Spec : Prop :=
  ∀ n, P13342434356203838163.a n = A063491 (n + 1)

end A063491

/-! ## A063491.P1092152270947131559

`(3*n)²+a(n-1)+2` with `a(0)=1`
-/

namespace A063491.P1092152270947131559
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  (3 * n) ^ 2 + (a (n - 1) + 2)

end

end A063491.P1092152270947131559

namespace A063491

/-- `(3*n)²+a(n-1)+2` -/
def P1092152270947131559.Spec : Prop :=
  ∀ n, (P1092152270947131559.a n : ℤ) = A063491 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P1092152270947131559.correct : P1092152270947131559.Spec := by
  sequence_tactic Tactics.keepers_merged [A063491] [A063491.P1092152270947131559.a, A063491.P10484467690369194705.a] []

end A063491

/-! ## A063491.P745170207599807147

`(2*n+1)*(C(n, 2)+(n+1)²)`
-/

namespace A063491.P745170207599807147
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n + 1) * (Nat.choose n 2 + (n + 1) ^ 2)

end

end A063491.P745170207599807147

namespace A063491

/-- `(2*n+1)*(C(n, 2)+(n+1)²)` -/
def P745170207599807147.Spec : Prop :=
  ∀ n, (P745170207599807147.a n : ℤ) = A063491 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P745170207599807147.correct : P745170207599807147.Spec := by
  sequence_tactic Tactics.keepers_merged [A063491] [A063491.P745170207599807147.a, A063491.P10484467690369194705.a] []

end A063491

/-! ## A063491.P4582737940431851360

`(2*n+1)*∑[a(n-1)+3]` with `a(0)=1, a(1)=3`
-/

namespace A063491.P4582737940431851360
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n f1 =>
  f1 (n - 1) + 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n + 1) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A063491.P4582737940431851360

namespace A063491

/-- `(2*n+1)*∑[a(n-1)+3]` -/
def P4582737940431851360.Spec : Prop :=
  ∀ n, (P4582737940431851360.a n : ℤ) = A063491 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P4582737940431851360.correct : P4582737940431851360.Spec := by
  sequence_tactic Tactics.keepers_merged [A063491] [A063491.P4582737940431851360.f1, A063491.P4582737940431851360.a, A063491.P10484467690369194705.a] []

end A063491

/-! ## A063491.P3858102794393398186

`(2*n+1)*(∑[2*n+1]+C(n, 2))`
-/

namespace A063491.P3858102794393398186
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n + 1) * (∑ j ∈ Finset.range (n + 1), f1 j + Nat.choose n 2)

end

end A063491.P3858102794393398186

namespace A063491

/-- `(2*n+1)*(∑[2*n+1]+C(n, 2))` -/
def P3858102794393398186.Spec : Prop :=
  ∀ n, (P3858102794393398186.a n : ℤ) = A063491 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P3858102794393398186.correct : P3858102794393398186.Spec := by
  sequence_tactic Tactics.keepers_merged [A063491] [A063491.P3858102794393398186.f1, A063491.P3858102794393398186.a, A063491.P10484467690369194705.a] []

end A063491

/-! ## A063491.P13948005305408322599

`lcm(∑[(3*n)²]+2*n+1, 2*n+1)`
-/

namespace A063491.P13948005305408322599
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (3 * n) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm (∑ j ∈ Finset.range (n + 1), f1 j + (2 * n + 1)) (2 * n + 1)

end

end A063491.P13948005305408322599

namespace A063491

/-- `lcm(∑[(3*n)²]+2*n+1, 2*n+1)` -/
def P13948005305408322599.Spec : Prop :=
  ∀ n, (P13948005305408322599.a n : ℤ) = A063491 (n + 1)

end A063491

/-! ## A063491.P13332957208176670876

`(2*n+1)*(∑[n+1]+gcd(n, 2*n)²)`
-/

namespace A063491.P13332957208176670876
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n + 1) * (∑ j ∈ Finset.range (n + 1), f1 j + Nat.gcd n (2 * n) ^ 2)

end

end A063491.P13332957208176670876

namespace A063491

/-- `(2*n+1)*(∑[n+1]+gcd(n, 2*n)²)` -/
def P13332957208176670876.Spec : Prop :=
  ∀ n, (P13332957208176670876.a n : ℤ) = A063491 (n + 1)

end A063491

/-! ## A063491.P12080364074390576937

`∑[A010002(n)]`
-/

namespace A063491.P12080364074390576937
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010002 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063491.P12080364074390576937

namespace A063491

/-- `∑[A010002(n)]` -/
def P12080364074390576937.Spec : Prop :=
  ∀ n, P12080364074390576937.a n = A063491 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12080364074390576937.correct : P12080364074390576937.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063491] [A063491.P12080364074390576937.f1, A063491.P12080364074390576937.a, A063491.P10484467690369194705.a] [A010002, A010002.P2939585778080088653.a]

end A063491

/-! ## A063491.P812084136622809828

`∑[A247792(n)]+n`
-/

namespace A063491.P812084136622809828
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247792 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A063491.P812084136622809828

namespace A063491

/-- `∑[A247792(n)]+n` -/
def P812084136622809828.Spec : Prop :=
  ∀ n, P812084136622809828.a n = A063491 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P812084136622809828.correct : P812084136622809828.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063491] [A063491.P812084136622809828.f1, A063491.P812084136622809828.a, A063491.P10484467690369194705.a] [A247792, A247792.P16742175569055729181.a]

end A063491

/-! ## A063491.P6469113347384860297

`∑[A008527(n)+n²]`
-/

namespace A063491.P6469113347384860297
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008527 n + (n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063491.P6469113347384860297

namespace A063491

/-- `∑[A008527(n)+n²]` -/
def P6469113347384860297.Spec : Prop :=
  ∀ n, P6469113347384860297.a n = A063491 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6469113347384860297.correct : P6469113347384860297.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063491] [A063491.P6469113347384860297.f1, A063491.P6469113347384860297.a, A063491.P10484467690369194705.a] [A008527, A008527.P465163722049944829.a]

end A063491

/-! ## A063491.P13708183795929179912

`A057813(n)+∑[n²]`
-/

namespace A063491.P13708183795929179912
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057813 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A063491.P13708183795929179912

namespace A063491

/-- `A057813(n)+∑[n²]` -/
def P13708183795929179912.Spec : Prop :=
  ∀ n, P13708183795929179912.a n = A063491 (n + 1)

end A063491

/-! ## A063491.P7955870846114967285

`∑[A005901(n)-n²]`
-/

namespace A063491.P7955870846114967285
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005901 n - (n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063491.P7955870846114967285

namespace A063491

/-- `∑[A005901(n)-n²]` -/
def P7955870846114967285.Spec : Prop :=
  ∀ n, P7955870846114967285.a n = A063491 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7955870846114967285.correct : P7955870846114967285.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063491] [A063491.P7955870846114967285.f1, A063491.P7955870846114967285.a, A063491.P10484467690369194705.a] [A005901, A005901.P9680993664205733330.a]

end A063491

/-! ## A063491.P15077859490866445613

`A005902(n)-∑[n²]`
-/

namespace A063491.P15077859490866445613
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005902 n - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A063491.P15077859490866445613

namespace A063491

/-- `A005902(n)-∑[n²]` -/
def P15077859490866445613.Spec : Prop :=
  ∀ n, P15077859490866445613.a n = A063491 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15077859490866445613.correct : P15077859490866445613.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063491] [A063491.P15077859490866445613.f1, A063491.P15077859490866445613.a, A063491.P10484467690369194705.a] [A005902, A005902.P17180095149968854473.a, A000290, A000290.P12206242496348924484.a, A100174, A100174.P14392812240721064556.a]

end A063491

/-! ## A063491.P3864663377493178023

`A220443(n)+Δ[n²]`
-/

namespace A063491.P3864663377493178023
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220443 n + ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A063491.P3864663377493178023

namespace A063491

/-- `A220443(n)+Δ[n²]` -/
def P3864663377493178023.Spec : Prop :=
  ∀ n, P3864663377493178023.a n = A063491 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3864663377493178023.correct : P3864663377493178023.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063491] [A063491.P3864663377493178023.f1, A063491.P3864663377493178023.a, A063491.P10484467690369194705.a] [A220443, A220443.P13166015038943470805.a]

end A063491

/-! ## A063491.P10486369318137151757

`Δ[n²²-A006011(n)]`
-/

namespace A063491.P10486369318137151757
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n ^ 2) ^ 2 : ℤ) - A006011 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A063491.P10486369318137151757

namespace A063491

/-- `Δ[n²²-A006011(n)]` -/
def P10486369318137151757.Spec : Prop :=
  ∀ n, P10486369318137151757.a n = A063491 (n + 1)

end A063491

/-!
# A063492: a(n) = (2*n - 1)*(11*n^2 - 11*n + 6)/6.

The programs for A063492, the canonical program `A063492.P10643875222042233622` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063492 has offset 1).

The definition of A063492 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(2*(n+1)-1)*(11*(n+1)²-11*(n+1)+6)/6` (program `A063492.P2530270450157146691`, by `A063492.P2530270450157146691.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A063492.P6176420863594544322

`ogf((1+10x+10x^2+x^3)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A063492.P6176420863594544322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 10, 10, 1] [1, -4, 6, -4, 1] n

end

end A063492.P6176420863594544322

namespace A063492

/-- `ogf((1+10x+10x^2+x^3)/(1-4x+6x^2-4x^3+x^4))` -/
def P6176420863594544322.Spec : Prop :=
  ∀ n, P6176420863594544322.a n = A063492 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P6176420863594544322.correct : P6176420863594544322.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A063492, Nat.add_sub_cancel, A063492.P6176420863594544322.a, A063492.P10643875222042233622.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A063492

/-! ## A063492.P2530270450157146691

`(2*(n+1)-1)*(11*(n+1)²-11*(n+1)+6)/6`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A063492.P2530270450157146691
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((2 * (n + 1) : ℤ) - 1) * ((11 * (n + 1) ^ 2 : ℤ) - (11 * (n + 1) : ℤ) + 6) : ℚ) / 6

end

end A063492.P2530270450157146691

namespace A063492

/-- `(2*(n+1)-1)*(11*(n+1)²-11*(n+1)+6)/6` -/
def P2530270450157146691.Spec : Prop :=
  ∀ n, P2530270450157146691.a n = (A063492 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P2530270450157146691.correct : P2530270450157146691.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A063492, Nat.add_sub_cancel, A063492.P2530270450157146691.a, A063492.P10643875222042233622.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A063492, Nat.add_sub_cancel, A063492.P2530270450157146691.a, A063492.P10643875222042233622.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A063492

/-! ## A063492.P10643875222042233622

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=1, a(1)=14, a(2)=60, a(3)=161`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A063492

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P10643875222042233622.Spec : Prop :=
  ∀ n, P10643875222042233622.a n = A063492 (n + 1)

theorem P10643875222042233622.correct : P10643875222042233622.Spec := by
  intro n
  simp only [A063492, Nat.add_sub_cancel]

end A063492

/-! ## A063492.P10085830027539949634

`2+11*n²+a(n-1)` with `a(0)=1`
-/

namespace A063492.P10085830027539949634
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  2 + 11 * n ^ 2 + a (n - 1)

end

end A063492.P10085830027539949634

namespace A063492

/-- `2+11*n²+a(n-1)` -/
def P10085830027539949634.Spec : Prop :=
  ∀ n, (P10085830027539949634.a n : ℤ) = A063492 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P10085830027539949634.correct : P10085830027539949634.Spec := by
  sequence_tactic Tactics.keepers_merged [A063492] [A063492.P10085830027539949634.a, A063492.P10643875222042233622.a] []

end A063492

/-! ## A063492.P8557044106165997115

`(11*n+1)*n-(n-2-a(n-1))` with `a(0)=1`
-/

namespace A063492.P8557044106165997115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ((11 * n + 1) * n : ℤ) - ((n : ℤ) - 2 - a (n - 1))

end

end A063492.P8557044106165997115

namespace A063492

/-- `(11*n+1)*n-(n-2-a(n-1))` -/
def P8557044106165997115.Spec : Prop :=
  ∀ n, P8557044106165997115.a n = A063492 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P8557044106165997115.correct : P8557044106165997115.Spec := by
  sequence_tactic Tactics.keepers_merged [A063492] [A063492.P8557044106165997115.a, A063492.P10643875222042233622.a] []

end A063492

/-! ## A063492.P4298522407068266492

`∑[A010003(n)]`
-/

namespace A063492.P4298522407068266492
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010003 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063492.P4298522407068266492

namespace A063492

/-- `∑[A010003(n)]` -/
def P4298522407068266492.Spec : Prop :=
  ∀ n, P4298522407068266492.a n = A063492 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4298522407068266492.correct : P4298522407068266492.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063492] [A063492.P4298522407068266492.f1, A063492.P4298522407068266492.a, A063492.P10643875222042233622.a] [A010003, A010003.P6836198914367904407.a]

end A063492

/-! ## A063492.P6511706192079439362

`∑[A005901(n)+n²]`
-/

namespace A063492.P6511706192079439362
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005901 n + (n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063492.P6511706192079439362

namespace A063492

/-- `∑[A005901(n)+n²]` -/
def P6511706192079439362.Spec : Prop :=
  ∀ n, P6511706192079439362.a n = A063492 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6511706192079439362.correct : P6511706192079439362.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063492] [A063492.P6511706192079439362.f1, A063492.P6511706192079439362.a, A063492.P10643875222042233622.a] [A005901, A005901.P9680993664205733330.a]

end A063492

/-! ## A063492.P7653827215529093457

`A005902(n)+∑[n²]`
-/

namespace A063492.P7653827215529093457
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005902 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A063492.P7653827215529093457

namespace A063492

/-- `A005902(n)+∑[n²]` -/
def P7653827215529093457.Spec : Prop :=
  ∀ n, P7653827215529093457.a n = A063492 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7653827215529093457.correct : P7653827215529093457.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063492] [A063492.P7653827215529093457.f1, A063492.P7653827215529093457.a, A063492.P10643875222042233622.a] [A005902, A005902.P17180095149968854473.a, A000290, A000290.P12206242496348924484.a, A100174, A100174.P14392812240721064556.a]

end A063492

/-! ## A063492.P601870264388889223

`∑[A005914(n)-n²]`
-/

namespace A063492.P601870264388889223
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005914 n - (n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063492.P601870264388889223

namespace A063492

/-- `∑[A005914(n)-n²]` -/
def P601870264388889223.Spec : Prop :=
  ∀ n, P601870264388889223.a n = A063492 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P601870264388889223.correct : P601870264388889223.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063492] [A063492.P601870264388889223.f1, A063492.P601870264388889223.a, A063492.P10643875222042233622.a] [A005914, A005914.P8929701374310542003.a]

end A063492

/-! ## A063492.P11096953503651989712

`A213837(n+1)+n^3`
-/

namespace A063492.P11096953503651989712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213837 (n + 1) + (n ^ 3 : ℤ)

end

end A063492.P11096953503651989712

namespace A063492

/-- `A213837(n+1)+n^3` -/
def P11096953503651989712.Spec : Prop :=
  ∀ n, P11096953503651989712.a n = A063492 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11096953503651989712.correct : P11096953503651989712.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063492] [A063492.P11096953503651989712.a, A063492.P10643875222042233622.a] [A213837, A213837.P8851184986804540038.a]

end A063492

/-! ## A063492.P12506809599713699678

`A005917(n+1)-∑[n²]`
-/

namespace A063492.P12506809599713699678
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005917 (n + 1) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A063492.P12506809599713699678

namespace A063492

/-- `A005917(n+1)-∑[n²]` -/
def P12506809599713699678.Spec : Prop :=
  ∀ n, P12506809599713699678.a n = A063492 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12506809599713699678.correct : P12506809599713699678.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063492] [A063492.P12506809599713699678.f1, A063492.P12506809599713699678.a, A063492.P10643875222042233622.a] [A005917, A005917.P593194106963301078.a]

end A063492

/-! ## A063492.P13672068934057931230

`∑[A005893(n)+(3*n)²]`
-/

namespace A063492.P13672068934057931230
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005893 n + ((3 * n) ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063492.P13672068934057931230

namespace A063492

/-- `∑[A005893(n)+(3*n)²]` -/
def P13672068934057931230.Spec : Prop :=
  ∀ n, P13672068934057931230.a n = A063492 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13672068934057931230.correct : P13672068934057931230.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063492] [A063492.P13672068934057931230.f1, A063492.P13672068934057931230.a, A063492.P10643875222042233622.a] [A005893, A005893.P12560717778126936227.a]

end A063492

/-! ## A063492.P4015021339344822154

`∑[∑[A101103(n+1)]-n²]`
-/

namespace A063492.P4015021339344822154
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101103 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - (n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063492.P4015021339344822154

namespace A063492

/-- `∑[∑[A101103(n+1)]-n²]` -/
def P4015021339344822154.Spec : Prop :=
  ∀ n, P4015021339344822154.a n = A063492 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4015021339344822154.correct : P4015021339344822154.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063492] [A063492.P4015021339344822154.f2, A063492.P4015021339344822154.f1, A063492.P4015021339344822154.a, A063492.P10643875222042233622.a] [A101103, A101103.P13469225776050488903.a]

end A063492

/-! ## A063492.P15197437514706262444

`A059270(n)+A057813(n)`
-/

namespace A063492.P15197437514706262444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059270 n + A057813 n

end

end A063492.P15197437514706262444

namespace A063492

/-- `A059270(n)+A057813(n)` -/
def P15197437514706262444.Spec : Prop :=
  ∀ n, P15197437514706262444.a n = A063492 (n + 1)

end A063492

/-! ## A063492.P4850460420109008408

`A131941(n)+A007202(n)`
-/

namespace A063492.P4850460420109008408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131941 n + A007202 n

end

end A063492.P4850460420109008408

namespace A063492

/-- `A131941(n)+A007202(n)` -/
def P4850460420109008408.Spec : Prop :=
  ∀ n, P4850460420109008408.a n = A063492 (n + 1)

end A063492

/-! ## A063492.P165441534081434274

`A135712(n)+A004466(n)`
-/

namespace A063492.P165441534081434274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135712 n + A004466 n

end

end A063492.P165441534081434274

namespace A063492

/-- `A135712(n)+A004466(n)` -/
def P165441534081434274.Spec : Prop :=
  ∀ n, P165441534081434274.a n = A063492 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P165441534081434274.correct : P165441534081434274.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063492] [A063492.P165441534081434274.a, A063492.P10643875222042233622.a] [A004466, A004466.P11767468550851547535.a, A135712, A135712.P11545604519971239952.a]

end A063492

/-! ## A063492.P10472695706922621344

`A169607(n)+A001845(n)`
-/

namespace A063492.P10472695706922621344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169607 n + A001845 n

end

end A063492.P10472695706922621344

namespace A063492

/-- `A169607(n)+A001845(n)` -/
def P10472695706922621344.Spec : Prop :=
  ∀ n, P10472695706922621344.a n = A063492 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10472695706922621344.correct : P10472695706922621344.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063492] [A063492.P10472695706922621344.a, A063492.P10643875222042233622.a] [A001845, A001845.P9018449198624787926.a, A169607, A169607.P7800631698044335545.a, A000330, A000330.P6574240937923917945.a]

end A063492

/-! ## A063492.P8726666319238197366

`A220443(n)+A005894(n)`
-/

namespace A063492.P8726666319238197366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220443 n + A005894 n

end

end A063492.P8726666319238197366

namespace A063492

/-- `A220443(n)+A005894(n)` -/
def P8726666319238197366.Spec : Prop :=
  ∀ n, P8726666319238197366.a n = A063492 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8726666319238197366.correct : P8726666319238197366.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063492] [A063492.P8726666319238197366.a, A063492.P10643875222042233622.a] [A005894, A005894.P8041375310560838070.a, A220443, A220443.P13166015038943470805.a]

end A063492

/-! ## A063492.P7307398094460471586

`A398517(n)+A059986(n)`
-/

namespace A063492.P7307398094460471586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398517 n + A059986 n

end

end A063492.P7307398094460471586

namespace A063492

/-- `A398517(n)+A059986(n)` -/
def P7307398094460471586.Spec : Prop :=
  ∀ n, P7307398094460471586.a n = A063492 (n + 1)

end A063492

/-! ## A063492.P11581535173920701097

`∑[A016766(n)+A005893(n)]`
-/

namespace A063492.P11581535173920701097
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016766 n + A005893 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063492.P11581535173920701097

namespace A063492

/-- `∑[A016766(n)+A005893(n)]` -/
def P11581535173920701097.Spec : Prop :=
  ∀ n, P11581535173920701097.a n = A063492 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11581535173920701097.correct : P11581535173920701097.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063492] [A063492.P11581535173920701097.f1, A063492.P11581535173920701097.a, A063492.P10643875222042233622.a] [A005893, A005893.P12560717778126936227.a, A016766, A016766.P3834823630241441293.a]

end A063492

/-!
# A063493: a(n) = (2*n-1)*(13*n^2-13*n+6)/6.

The programs for A063493, the canonical program `A063493.P1331803190446192830` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063493 has offset 1).

The definition of A063493 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(2*(n+1)-1)*(13*(n+1)²-13*(n+1)+6)/6` (program `A063493.P8846547520157931203`, by `A063493.P8846547520157931203.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A063493.P14359424889209505084

`ogf((1+12x+12x^2+x^3)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A063493.P14359424889209505084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 12, 12, 1] [1, -4, 6, -4, 1] n

end

end A063493.P14359424889209505084

namespace A063493

/-- `ogf((1+12x+12x^2+x^3)/(1-4x+6x^2-4x^3+x^4))` -/
def P14359424889209505084.Spec : Prop :=
  ∀ n, P14359424889209505084.a n = A063493 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P14359424889209505084.correct : P14359424889209505084.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A063493, Nat.add_sub_cancel, A063493.P14359424889209505084.a, A063493.P1331803190446192830.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A063493

/-! ## A063493.P8846547520157931203

`(2*(n+1)-1)*(13*(n+1)²-13*(n+1)+6)/6`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A063493.P8846547520157931203
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((2 * (n + 1) : ℤ) - 1) * ((13 * (n + 1) ^ 2 : ℤ) - (13 * (n + 1) : ℤ) + 6) : ℚ) / 6

end

end A063493.P8846547520157931203

namespace A063493

/-- `(2*(n+1)-1)*(13*(n+1)²-13*(n+1)+6)/6` -/
def P8846547520157931203.Spec : Prop :=
  ∀ n, P8846547520157931203.a n = (A063493 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P8846547520157931203.correct : P8846547520157931203.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A063493, Nat.add_sub_cancel, A063493.P8846547520157931203.a, A063493.P1331803190446192830.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A063493, Nat.add_sub_cancel, A063493.P8846547520157931203.a, A063493.P1331803190446192830.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A063493

/-! ## A063493.P1331803190446192830

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=1, a(1)=16, a(2)=70, a(3)=189`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A063493

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P1331803190446192830.Spec : Prop :=
  ∀ n, P1331803190446192830.a n = A063493 (n + 1)

theorem P1331803190446192830.correct : P1331803190446192830.Spec := by
  intro n
  simp only [A063493, Nat.add_sub_cancel]

end A063493

/-! ## A063493.P1849282974859566537

`Δ[n^4+C(n², 2)/6]`
-/

namespace A063493.P1849282974859566537
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n ^ 4 : ℚ) + (Nat.choose (n ^ 2) 2 : ℚ) / 6

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A063493.P1849282974859566537

namespace A063493

/-- `Δ[n^4+C(n², 2)/6]` -/
def P1849282974859566537.Spec : Prop :=
  ∀ n, P1849282974859566537.a n = (A063493 (n + 1) : ℚ)

end A063493

/-! ## A063493.P5594503952209533830

`13*n²+2+a(n-1)` with `a(0)=1`
-/

namespace A063493.P5594503952209533830
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  13 * n ^ 2 + 2 + a (n - 1)

end

end A063493.P5594503952209533830

namespace A063493

/-- `13*n²+2+a(n-1)` -/
def P5594503952209533830.Spec : Prop :=
  ∀ n, (P5594503952209533830.a n : ℤ) = A063493 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P5594503952209533830.correct : P5594503952209533830.Spec := by
  sequence_tactic Tactics.keepers_merged [A063493] [A063493.P5594503952209533830.a, A063493.P1331803190446192830.a] []

end A063493

/-! ## A063493.P3289152700500192670

`∑[A010004(n)]`
-/

namespace A063493.P3289152700500192670
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010004 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063493.P3289152700500192670

namespace A063493

/-- `∑[A010004(n)]` -/
def P3289152700500192670.Spec : Prop :=
  ∀ n, P3289152700500192670.a n = A063493 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3289152700500192670.correct : P3289152700500192670.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063493] [A063493.P3289152700500192670.f1, A063493.P3289152700500192670.a, A063493.P1331803190446192830.a] [A010004, A010004.P13947412662615547243.a]

end A063493

/-! ## A063493.P15299457602388802208

`A220084(n)+n^3`
-/

namespace A063493.P15299457602388802208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220084 n + (n ^ 3 : ℤ)

end

end A063493.P15299457602388802208

namespace A063493

/-- `A220084(n)+n^3` -/
def P15299457602388802208.Spec : Prop :=
  ∀ n, P15299457602388802208.a n = A063493 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15299457602388802208.correct : P15299457602388802208.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063493] [A063493.P15299457602388802208.a, A063493.P1331803190446192830.a] [A220084, A220084.P10857506543746891002.a]

end A063493

/-! ## A063493.P12670863427176821416

`∑[A005914(n)+n²]`
-/

namespace A063493.P12670863427176821416
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005914 n + (n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063493.P12670863427176821416

namespace A063493

/-- `∑[A005914(n)+n²]` -/
def P12670863427176821416.Spec : Prop :=
  ∀ n, P12670863427176821416.a n = A063493 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12670863427176821416.correct : P12670863427176821416.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063493] [A063493.P12670863427176821416.f1, A063493.P12670863427176821416.a, A063493.P1331803190446192830.a] [A005914, A005914.P8929701374310542003.a]

end A063493

/-! ## A063493.P731531894462681940

`∑[A005905(n)-n²]`
-/

namespace A063493.P731531894462681940
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005905 n - (n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063493.P731531894462681940

namespace A063493

/-- `∑[A005905(n)-n²]` -/
def P731531894462681940.Spec : Prop :=
  ∀ n, P731531894462681940.a n = A063493 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P731531894462681940.correct : P731531894462681940.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063493] [A063493.P731531894462681940.f1, A063493.P731531894462681940.a, A063493.P1331803190446192830.a] [A005905, A005905.P7800343722994549359.a]

end A063493

/-! ## A063493.P12513095534200292492

`A005917(n+1)+∑[n²]`
-/

namespace A063493.P12513095534200292492
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005917 (n + 1) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A063493.P12513095534200292492

namespace A063493

/-- `A005917(n+1)+∑[n²]` -/
def P12513095534200292492.Spec : Prop :=
  ∀ n, P12513095534200292492.a n = A063493 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12513095534200292492.correct : P12513095534200292492.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063493] [A063493.P12513095534200292492.f1, A063493.P12513095534200292492.a, A063493.P1331803190446192830.a] [A005917, A005917.P593194106963301078.a]

end A063493

/-! ## A063493.P16626294388664229386

`A063494(n+1)-∑[n²]`
-/

namespace A063493.P16626294388664229386
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063494 (n + 1) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A063493.P16626294388664229386

namespace A063493

/-- `A063494(n+1)-∑[n²]` -/
def P16626294388664229386.Spec : Prop :=
  ∀ n, P16626294388664229386.a n = A063493 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16626294388664229386.correct : P16626294388664229386.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063493] [A063493.P16626294388664229386.f1, A063493.P16626294388664229386.a, A063493.P1331803190446192830.a] [A063494, A063494.P9121033367143698868.a]

end A063493

/-! ## A063493.P10826902684460423678

`∑[A010003(n)+2*n²]`
-/

namespace A063493.P10826902684460423678
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010003 n + (2 * n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063493.P10826902684460423678

namespace A063493

/-- `∑[A010003(n)+2*n²]` -/
def P10826902684460423678.Spec : Prop :=
  ∀ n, P10826902684460423678.a n = A063493 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10826902684460423678.correct : P10826902684460423678.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063493] [A063493.P10826902684460423678.f1, A063493.P10826902684460423678.a, A063493.P1331803190446192830.a] [A010003, A010003.P6836198914367904407.a]

end A063493

/-! ## A063493.P8391801032395245603

`∑[A010005(n)-2*n²]`
-/

namespace A063493.P8391801032395245603
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010005 n - (2 * n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063493.P8391801032395245603

namespace A063493

/-- `∑[A010005(n)-2*n²]` -/
def P8391801032395245603.Spec : Prop :=
  ∀ n, P8391801032395245603.a n = A063493 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8391801032395245603.correct : P8391801032395245603.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063493] [A063493.P8391801032395245603.f1, A063493.P8391801032395245603.a, A063493.P1331803190446192830.a] [A010005, A010005.P4714991137652583790.a]

end A063493

/-! ## A063493.P6961231772116171192

`∑[∑[A101103(n+1)]+n²]`
-/

namespace A063493.P6961231772116171192
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101103 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + (n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063493.P6961231772116171192

namespace A063493

/-- `∑[∑[A101103(n+1)]+n²]` -/
def P6961231772116171192.Spec : Prop :=
  ∀ n, P6961231772116171192.a n = A063493 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6961231772116171192.correct : P6961231772116171192.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063493] [A063493.P6961231772116171192.f2, A063493.P6961231772116171192.f1, A063493.P6961231772116171192.a, A063493.P1331803190446192830.a] [A101103, A101103.P13469225776050488903.a]

end A063493

/-! ## A063493.P14370466661814101266

`floor(∑[(A010015(n)+n²)/2+1])`
-/

namespace A063493.P14370466661814101266
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A010015 n + (n ^ 2 : ℤ) : ℚ) / 2 + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ j ∈ Finset.range (n + 1), f1 j⌋

end

end A063493.P14370466661814101266

namespace A063493

/-- `floor(∑[(A010015(n)+n²)/2+1])` -/
def P14370466661814101266.Spec : Prop :=
  ∀ n, P14370466661814101266.a n = A063493 (n + 1)

end A063493

/-! ## A063493.P4173435008669718762

`A059270(n)+A005902(n)`
-/

namespace A063493.P4173435008669718762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059270 n + A005902 n

end

end A063493.P4173435008669718762

namespace A063493

/-- `A059270(n)+A005902(n)` -/
def P4173435008669718762.Spec : Prop :=
  ∀ n, P4173435008669718762.a n = A063493 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4173435008669718762.correct : P4173435008669718762.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063493] [A063493.P4173435008669718762.a, A063493.P1331803190446192830.a] [A005902, A005902.P17180095149968854473.a, A059270, A059270.P10030755250085824300.a, A000290, A000290.P12206242496348924484.a, A100174, A100174.P14392812240721064556.a]

end A063493

/-! ## A063493.P398181018157795447

`A169607(n)+A005898(n)`
-/

namespace A063493.P398181018157795447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169607 n + A005898 n

end

end A063493.P398181018157795447

namespace A063493

/-- `A169607(n)+A005898(n)` -/
def P398181018157795447.Spec : Prop :=
  ∀ n, P398181018157795447.a n = A063493 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P398181018157795447.correct : P398181018157795447.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063493] [A063493.P398181018157795447.a, A063493.P1331803190446192830.a] [A005898, A005898.P8127451400230703254.a, A169607, A169607.P7800631698044335545.a, A000330, A000330.P6574240937923917945.a]

end A063493

/-! ## A063493.P14962213798714858338

`A220443(n)+A001845(n)`
-/

namespace A063493.P14962213798714858338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220443 n + A001845 n

end

end A063493.P14962213798714858338

namespace A063493

/-- `A220443(n)+A001845(n)` -/
def P14962213798714858338.Spec : Prop :=
  ∀ n, P14962213798714858338.a n = A063493 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14962213798714858338.correct : P14962213798714858338.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063493] [A063493.P14962213798714858338.a, A063493.P1331803190446192830.a] [A001845, A001845.P9018449198624787926.a, A220443, A220443.P13166015038943470805.a]

end A063493

/-! ## A063493.P6228645801008077733

`A249354(n)+A051662(n)`
-/

namespace A063493.P6228645801008077733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249354 n + A051662 n

end

end A063493.P6228645801008077733

namespace A063493

/-- `A249354(n)+A051662(n)` -/
def P6228645801008077733.Spec : Prop :=
  ∀ n, P6228645801008077733.a n = A063493 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6228645801008077733.correct : P6228645801008077733.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063493] [A063493.P6228645801008077733.a, A063493.P1331803190446192830.a] [A051662, A051662.P16896404761024474517.a, A249354, A249354.P14794765986060037338.a]

end A063493

/-! ## A063493.P3500677965101304258

`A299646(n)+A033431(n)`
-/

namespace A063493.P3500677965101304258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299646 n + A033431 n

end

end A063493.P3500677965101304258

namespace A063493

/-- `A299646(n)+A033431(n)` -/
def P3500677965101304258.Spec : Prop :=
  ∀ n, P3500677965101304258.a n = A063493 (n + 1)

end A063493

/-!
# A063494: a(n) = (2*n - 1)*(7*n^2 - 7*n + 3)/3.

The programs for A063494, the canonical program `A063494.P9121033367143698868` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063494 has offset 1).

The definition of A063494 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(2*(n+1)-1)*(7*(n+1)²-7*(n+1)+3)/3` (program `A063494.P4514891700357324084`, by `A063494.P4514891700357324084.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A063494.P12026650315258744681

`ogf((1+13x+13x^2+x^3)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A063494.P12026650315258744681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 13, 13, 1] [1, -4, 6, -4, 1] n

end

end A063494.P12026650315258744681

namespace A063494

/-- `ogf((1+13x+13x^2+x^3)/(1-4x+6x^2-4x^3+x^4))` -/
def P12026650315258744681.Spec : Prop :=
  ∀ n, P12026650315258744681.a n = A063494 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P12026650315258744681.correct : P12026650315258744681.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A063494, Nat.add_sub_cancel, A063494.P12026650315258744681.a, A063494.P9121033367143698868.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A063494

/-! ## A063494.P4514891700357324084

`(2*(n+1)-1)*(7*(n+1)²-7*(n+1)+3)/3`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A063494.P4514891700357324084
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((2 * (n + 1) : ℤ) - 1) * ((7 * (n + 1) ^ 2 : ℤ) - (7 * (n + 1) : ℤ) + 3) : ℚ) / 3

end

end A063494.P4514891700357324084

namespace A063494

/-- `(2*(n+1)-1)*(7*(n+1)²-7*(n+1)+3)/3` -/
def P4514891700357324084.Spec : Prop :=
  ∀ n, P4514891700357324084.a n = (A063494 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P4514891700357324084.correct : P4514891700357324084.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A063494, Nat.add_sub_cancel, A063494.P4514891700357324084.a, A063494.P9121033367143698868.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A063494, Nat.add_sub_cancel, A063494.P4514891700357324084.a, A063494.P9121033367143698868.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A063494

/-! ## A063494.P9121033367143698868

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=1, a(1)=17, a(2)=75, a(3)=203`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A063494

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P9121033367143698868.Spec : Prop :=
  ∀ n, P9121033367143698868.a n = A063494 (n + 1)

theorem P9121033367143698868.correct : P9121033367143698868.Spec := by
  intro n
  simp only [A063494, Nat.add_sub_cancel]

end A063494

/-! ## A063494.P14399507159443083934

`∑[or(1, 14*n²)]+n`
-/

namespace A063494.P14399507159443083934
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (14 * n ^ 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + n

end

end A063494.P14399507159443083934

namespace A063494

/-- `∑[or(1, 14*n²)]+n` -/
def P14399507159443083934.Spec : Prop :=
  ∀ n, (P14399507159443083934.a n : ℤ) = A063494 (n + 1)

end A063494

/-! ## A063494.P7082090005614850984

`2+a(n-1)+14*n²` with `a(0)=1`
-/

namespace A063494.P7082090005614850984
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  2 + a (n - 1) + 14 * n ^ 2

end

end A063494.P7082090005614850984

namespace A063494

/-- `2+a(n-1)+14*n²` -/
def P7082090005614850984.Spec : Prop :=
  ∀ n, (P7082090005614850984.a n : ℤ) = A063494 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P7082090005614850984.correct : P7082090005614850984.Spec := by
  sequence_tactic Tactics.keepers_merged [A063494] [A063494.P7082090005614850984.a, A063494.P9121033367143698868.a] []

end A063494

/-! ## A063494.P2871100194023695659

`∑[14*(n%(n+1))²+1]+n`
-/

namespace A063494.P2871100194023695659
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  14 * (n % (n + 1)) ^ 2 + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + n

end

end A063494.P2871100194023695659

namespace A063494

/-- `∑[14*(n%(n+1))²+1]+n` -/
def P2871100194023695659.Spec : Prop :=
  ∀ n, (P2871100194023695659.a n : ℤ) = A063494 (n + 1)

end A063494

/-! ## A063494.P2984289628423706970

`Δ[C(n², 2)/3]+xor(1, Δ[n²²])+1`
-/

namespace A063494.P2984289628423706970
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (n ^ 2) 2 : ℚ) / 3

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n ^ 2) ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + (Int.xor 1 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)) + 1 : ℚ)

end

end A063494.P2984289628423706970

namespace A063494

/-- `Δ[C(n², 2)/3]+xor(1, Δ[n²²])+1` -/
def P2984289628423706970.Spec : Prop :=
  ∀ n, P2984289628423706970.a n = (A063494 (n + 1) : ℚ)

end A063494

/-! ## A063494.P13482067128397733064

`C(2*(n+1), 3)/2+(n+1)^4-n^4`
-/

namespace A063494.P13482067128397733064
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (2 * (n + 1)) 3 : ℚ) / 2 + (((n + 1) ^ 4 : ℤ) - (n ^ 4 : ℤ) : ℚ)

end

end A063494.P13482067128397733064

namespace A063494

/-- `C(2*(n+1), 3)/2+(n+1)^4-n^4` -/
def P13482067128397733064.Spec : Prop :=
  ∀ n, P13482067128397733064.a n = (A063494 (n + 1) : ℚ)

end A063494

/-! ## A063494.P17088142617504149097

`∑[A005905(n)]`
-/

namespace A063494.P17088142617504149097
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005905 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063494.P17088142617504149097

namespace A063494

/-- `∑[A005905(n)]` -/
def P17088142617504149097.Spec : Prop :=
  ∀ n, P17088142617504149097.a n = A063494 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17088142617504149097.correct : P17088142617504149097.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063494] [A063494.P17088142617504149097.f1, A063494.P17088142617504149097.a, A063494.P9121033367143698868.a] [A005905, A005905.P7800343722994549359.a]

end A063494

/-! ## A063494.P14087932142270134214

`∑[A010004(n)+n²]`
-/

namespace A063494.P14087932142270134214
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010004 n + (n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063494.P14087932142270134214

namespace A063494

/-- `∑[A010004(n)+n²]` -/
def P14087932142270134214.Spec : Prop :=
  ∀ n, P14087932142270134214.a n = A063494 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14087932142270134214.correct : P14087932142270134214.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063494] [A063494.P14087932142270134214.f1, A063494.P14087932142270134214.a, A063494.P9121033367143698868.a] [A010004, A010004.P13947412662615547243.a]

end A063494

/-! ## A063494.P2932544405892726354

`∑[A010005(n)-n²]`
-/

namespace A063494.P2932544405892726354
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010005 n - (n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063494.P2932544405892726354

namespace A063494

/-- `∑[A010005(n)-n²]` -/
def P2932544405892726354.Spec : Prop :=
  ∀ n, P2932544405892726354.a n = A063494 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2932544405892726354.correct : P2932544405892726354.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063494] [A063494.P2932544405892726354.f1, A063494.P2932544405892726354.a, A063494.P9121033367143698868.a] [A010005, A010005.P4714991137652583790.a]

end A063494

/-! ## A063494.P3117194393323657277

`Δ[A008911(n)+n²²]`
-/

namespace A063494.P3117194393323657277
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008911 n + ((n ^ 2) ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A063494.P3117194393323657277

namespace A063494

/-- `Δ[A008911(n)+n²²]` -/
def P3117194393323657277.Spec : Prop :=
  ∀ n, P3117194393323657277.a n = A063494 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3117194393323657277.correct : P3117194393323657277.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063494] [A063494.P3117194393323657277.f1, A063494.P3117194393323657277.a, A063494.P9121033367143698868.a] [A008911, A008911.P13273812959186450040.a]

end A063494

/-! ## A063494.P10150043706033269585

`A100186(n+1)+n^3`
-/

namespace A063494.P10150043706033269585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100186 (n + 1) + (n ^ 3 : ℤ)

end

end A063494.P10150043706033269585

namespace A063494

/-- `A100186(n+1)+n^3` -/
def P10150043706033269585.Spec : Prop :=
  ∀ n, P10150043706033269585.a n = A063494 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10150043706033269585.correct : P10150043706033269585.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063494] [A063494.P10150043706033269585.a, A063494.P9121033367143698868.a] [A100186, A100186.P2928910312584959400.a]

end A063494

/-! ## A063494.P11814729888888185141

`A063493(n+1)+∑[n²]`
-/

namespace A063494.P11814729888888185141
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063493 (n + 1) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A063494.P11814729888888185141

namespace A063494

/-- `A063493(n+1)+∑[n²]` -/
def P11814729888888185141.Spec : Prop :=
  ∀ n, P11814729888888185141.a n = A063494 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11814729888888185141.correct : P11814729888888185141.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063494] [A063494.P11814729888888185141.f1, A063494.P11814729888888185141.a, A063494.P9121033367143698868.a] [A063493, A063493.P1331803190446192830.a]

end A063494

/-! ## A063494.P8796664782777139883

`A063495(n+1)-∑[n²]`
-/

namespace A063494.P8796664782777139883
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063495 (n + 1) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A063494.P8796664782777139883

namespace A063494

/-- `A063495(n+1)-∑[n²]` -/
def P8796664782777139883.Spec : Prop :=
  ∀ n, P8796664782777139883.a n = A063494 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8796664782777139883.correct : P8796664782777139883.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063494] [A063494.P8796664782777139883.f1, A063494.P8796664782777139883.a, A063494.P9121033367143698868.a] [A063495, A063495.P9934370336374609921.a]

end A063494

/-! ## A063494.P1355168546712803252

`∑[A005901(n)+(2*n)²]`
-/

namespace A063494.P1355168546712803252
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005901 n + ((2 * n) ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063494.P1355168546712803252

namespace A063494

/-- `∑[A005901(n)+(2*n)²]` -/
def P1355168546712803252.Spec : Prop :=
  ∀ n, P1355168546712803252.a n = A063494 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1355168546712803252.correct : P1355168546712803252.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063494] [A063494.P1355168546712803252.f1, A063494.P1355168546712803252.a, A063494.P9121033367143698868.a] [A005901, A005901.P9680993664205733330.a]

end A063494

/-! ## A063494.P4506576969147163831

`A005902(n)+A002492(n)`
-/

namespace A063494.P4506576969147163831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005902 n + A002492 n

end

end A063494.P4506576969147163831

namespace A063494

/-- `A005902(n)+A002492(n)` -/
def P4506576969147163831.Spec : Prop :=
  ∀ n, P4506576969147163831.a n = A063494 (n + 1)

end A063494

/-! ## A063494.P10171262041906859192

`A005906(n)+A004068(n)`
-/

namespace A063494.P10171262041906859192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005906 n + A004068 n

end

end A063494.P10171262041906859192

namespace A063494

/-- `A005906(n)+A004068(n)` -/
def P10171262041906859192.Spec : Prop :=
  ∀ n, P10171262041906859192.a n = A063494 (n + 1)

end A063494

/-! ## A063494.P9373451251690869014

`A057813(n)+A055112(n)`
-/

namespace A063494.P9373451251690869014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057813 n + A055112 n

end

end A063494.P9373451251690869014

namespace A063494

/-- `A057813(n)+A055112(n)` -/
def P9373451251690869014.Spec : Prop :=
  ∀ n, P9373451251690869014.a n = A063494 (n + 1)

end A063494

/-! ## A063494.P1651585539702152712

`A146298(n)+A139757(n)`
-/

namespace A063494.P1651585539702152712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146298 n + A139757 n

end

end A063494.P1651585539702152712

namespace A063494

/-- `A146298(n)+A139757(n)` -/
def P1651585539702152712.Spec : Prop :=
  ∀ n, P1651585539702152712.a n = A063494 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1651585539702152712.correct : P1651585539702152712.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063494] [A063494.P1651585539702152712.a, A063494.P9121033367143698868.a] [A139757, A139757.P12680836282204562874.a, A146298, A146298.P11485159301145568755.a, A000292, A000292.P18322089543142633594.a, A000578, A000578.P12162961755414704816.a]

end A063494

/-!
# A063495: a(n) = (2*n-1)*(5*n^2-5*n+2)/2.

The programs for A063495, the canonical program `A063495.P9934370336374609921` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063495 has offset 1).

The definition of A063495 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(2*(n+1)-1)*(5*(n+1)²-5*(n+1)+2)/2` (program `A063495.P17373578687682617645`, by `A063495.P17373578687682617645.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A063495.P16341399742187986078

`ogf((1+14x+14x^2+x^3)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A063495.P16341399742187986078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 14, 14, 1] [1, -4, 6, -4, 1] n

end

end A063495.P16341399742187986078

namespace A063495

/-- `ogf((1+14x+14x^2+x^3)/(1-4x+6x^2-4x^3+x^4))` -/
def P16341399742187986078.Spec : Prop :=
  ∀ n, P16341399742187986078.a n = A063495 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P16341399742187986078.correct : P16341399742187986078.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A063495, Nat.add_sub_cancel, A063495.P16341399742187986078.a, A063495.P9934370336374609921.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A063495

/-! ## A063495.P17373578687682617645

`(2*(n+1)-1)*(5*(n+1)²-5*(n+1)+2)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A063495.P17373578687682617645
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((2 * (n + 1) : ℤ) - 1) * ((5 * (n + 1) ^ 2 : ℤ) - (5 * (n + 1) : ℤ) + 2) : ℚ) / 2

end

end A063495.P17373578687682617645

namespace A063495

/-- `(2*(n+1)-1)*(5*(n+1)²-5*(n+1)+2)/2` -/
def P17373578687682617645.Spec : Prop :=
  ∀ n, P17373578687682617645.a n = (A063495 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P17373578687682617645.correct : P17373578687682617645.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A063495, Nat.add_sub_cancel, A063495.P17373578687682617645.a, A063495.P9934370336374609921.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A063495, Nat.add_sub_cancel, A063495.P17373578687682617645.a, A063495.P9934370336374609921.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A063495

/-! ## A063495.P9934370336374609921

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=1, a(1)=18, a(2)=80, a(3)=217`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A063495

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P9934370336374609921.Spec : Prop :=
  ∀ n, P9934370336374609921.a n = A063495 (n + 1)

theorem P9934370336374609921.correct : P9934370336374609921.Spec := by
  intro n
  simp only [A063495, Nat.add_sub_cancel]

end A063495

/-! ## A063495.P7148117895858587590

`Δ[n^4+C(n², 2)/2]`
-/

namespace A063495.P7148117895858587590
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n ^ 4 : ℚ) + (Nat.choose (n ^ 2) 2 : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A063495.P7148117895858587590

namespace A063495

/-- `Δ[n^4+C(n², 2)/2]` -/
def P7148117895858587590.Spec : Prop :=
  ∀ n, P7148117895858587590.a n = (A063495 (n + 1) : ℚ)

end A063495

/-! ## A063495.P16487802156167216324

`2+15*n²+a(n-1)` with `a(0)=1`
-/

namespace A063495.P16487802156167216324
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  2 + 15 * n ^ 2 + a (n - 1)

end

end A063495.P16487802156167216324

namespace A063495

/-- `2+15*n²+a(n-1)` -/
def P16487802156167216324.Spec : Prop :=
  ∀ n, (P16487802156167216324.a n : ℤ) = A063495 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P16487802156167216324.correct : P16487802156167216324.Spec := by
  sequence_tactic Tactics.keepers_merged [A063495] [A063495.P16487802156167216324.a, A063495.P9934370336374609921.a] []

end A063495

/-! ## A063495.P8847035951971835767

`(2*n+1)*(∑[n+1]+C(2*n+1, 2))`
-/

namespace A063495.P8847035951971835767
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n + 1) * (∑ j ∈ Finset.range (n + 1), f1 j + Nat.choose (2 * n + 1) 2)

end

end A063495.P8847035951971835767

namespace A063495

/-- `(2*n+1)*(∑[n+1]+C(2*n+1, 2))` -/
def P8847035951971835767.Spec : Prop :=
  ∀ n, (P8847035951971835767.a n : ℤ) = A063495 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P8847035951971835767.correct : P8847035951971835767.Spec := by
  sequence_tactic Tactics.offset_window_closers [A063495] [A063495.P8847035951971835767.f1, A063495.P8847035951971835767.a, A063495.P9934370336374609921.a] []

end A063495

/-! ## A063495.P8059836956316915831

`∑[A010005(n)]`
-/

namespace A063495.P8059836956316915831
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010005 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063495.P8059836956316915831

namespace A063495

/-- `∑[A010005(n)]` -/
def P8059836956316915831.Spec : Prop :=
  ∀ n, P8059836956316915831.a n = A063495 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8059836956316915831.correct : P8059836956316915831.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063495] [A063495.P8059836956316915831.f1, A063495.P8059836956316915831.a, A063495.P9934370336374609921.a] [A010005, A010005.P4714991137652583790.a]

end A063495

/-! ## A063495.P13963333771793018342

`∑[A005905(n)+n²]`
-/

namespace A063495.P13963333771793018342
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005905 n + (n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063495.P13963333771793018342

namespace A063495

/-- `∑[A005905(n)+n²]` -/
def P13963333771793018342.Spec : Prop :=
  ∀ n, P13963333771793018342.a n = A063495 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13963333771793018342.correct : P13963333771793018342.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063495] [A063495.P13963333771793018342.f1, A063495.P13963333771793018342.a, A063495.P9934370336374609921.a] [A005905, A005905.P7800343722994549359.a]

end A063495

/-! ## A063495.P4991337701581470876

`∑[A010006(n)-n²]`
-/

namespace A063495.P4991337701581470876
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010006 n - (n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063495.P4991337701581470876

namespace A063495

/-- `∑[A010006(n)-n²]` -/
def P4991337701581470876.Spec : Prop :=
  ∀ n, P4991337701581470876.a n = A063495 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4991337701581470876.correct : P4991337701581470876.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063495] [A063495.P4991337701581470876.f1, A063495.P4991337701581470876.a, A063495.P9934370336374609921.a] [A010006, A010006.P5769748677517528426.a]

end A063495

/-! ## A063495.P18093144431031643344

`Δ[n²]*A005891(n)`
-/

namespace A063495.P18093144431031643344
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) * A005891 n

end

end A063495.P18093144431031643344

namespace A063495

/-- `Δ[n²]*A005891(n)` -/
def P18093144431031643344.Spec : Prop :=
  ∀ n, P18093144431031643344.a n = A063495 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18093144431031643344.correct : P18093144431031643344.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063495] [A063495.P18093144431031643344.f1, A063495.P18093144431031643344.a, A063495.P9934370336374609921.a] [A005891, A005891.P7384459603047225477.a]

end A063495

/-! ## A063495.P17746422686931751903

`ceil(A005904(n)/2+n)`
-/

namespace A063495.P17746422686931751903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A005904 n : ℚ) / 2 + (n : ℚ)⌉

end

end A063495.P17746422686931751903

namespace A063495

/-- `ceil(A005904(n)/2+n)` -/
def P17746422686931751903.Spec : Prop :=
  ∀ n, P17746422686931751903.a n = A063495 (n + 1)

end A063495

/-! ## A063495.P3421667094874540673

`Δ[A006011(n)+n²²]`
-/

namespace A063495.P3421667094874540673
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006011 n + ((n ^ 2) ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A063495.P3421667094874540673

namespace A063495

/-- `Δ[A006011(n)+n²²]` -/
def P3421667094874540673.Spec : Prop :=
  ∀ n, P3421667094874540673.a n = A063495 (n + 1)

end A063495

/-! ## A063495.P621309826514273319

`A302302(n)+(n+1)^3`
-/

namespace A063495.P621309826514273319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302302 n + ((n + 1) ^ 3 : ℤ)

end

end A063495.P621309826514273319

namespace A063495

/-- `A302302(n)+(n+1)^3` -/
def P621309826514273319.Spec : Prop :=
  ∀ n, P621309826514273319.a n = A063495 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P621309826514273319.correct : P621309826514273319.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063495] [A063495.P621309826514273319.a, A063495.P9934370336374609921.a] [A302302, A302302.P6616039552332113462.a]

end A063495

/-! ## A063495.P158309005914029791

`A277977(n+1)-n²²`
-/

namespace A063495.P158309005914029791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277977 (n + 1) - ((n ^ 2) ^ 2 : ℤ)

end

end A063495.P158309005914029791

namespace A063495

/-- `A277977(n+1)-n²²` -/
def P158309005914029791.Spec : Prop :=
  ∀ n, P158309005914029791.a n = A063495 (n + 1)

end A063495

/-! ## A063495.P2994325236072084266

`A063494(n+1)+∑[n²]`
-/

namespace A063495.P2994325236072084266
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063494 (n + 1) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A063495.P2994325236072084266

namespace A063495

/-- `A063494(n+1)+∑[n²]` -/
def P2994325236072084266.Spec : Prop :=
  ∀ n, P2994325236072084266.a n = A063495 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2994325236072084266.correct : P2994325236072084266.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063495] [A063495.P2994325236072084266.f1, A063495.P2994325236072084266.a, A063495.P9934370336374609921.a] [A063494, A063494.P9121033367143698868.a]

end A063495

/-! ## A063495.P12620375617643698780

`A063496(n+1)-∑[n²]`
-/

namespace A063495.P12620375617643698780
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063496 (n + 1) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A063495.P12620375617643698780

namespace A063495

/-- `A063496(n+1)-∑[n²]` -/
def P12620375617643698780.Spec : Prop :=
  ∀ n, P12620375617643698780.a n = A063495 (n + 1)

end A063495

/-! ## A063495.P9114943258027001975

`∑[A005897(n)+(3*n)²]`
-/

namespace A063495.P9114943258027001975
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005897 n + ((3 * n) ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063495.P9114943258027001975

namespace A063495

/-- `∑[A005897(n)+(3*n)²]` -/
def P9114943258027001975.Spec : Prop :=
  ∀ n, P9114943258027001975.a n = A063495 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9114943258027001975.correct : P9114943258027001975.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063495] [A063495.P9114943258027001975.f1, A063495.P9114943258027001975.a, A063495.P9934370336374609921.a] [A005897, A005897.P17448091336519590882.a]

end A063495

/-! ## A063495.P3654535288877706821

`∑[A008527(n)+7*n²]`
-/

namespace A063495.P3654535288877706821
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008527 n + (7 * n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063495.P3654535288877706821

namespace A063495

/-- `∑[A008527(n)+7*n²]` -/
def P3654535288877706821.Spec : Prop :=
  ∀ n, P3654535288877706821.a n = A063495 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3654535288877706821.correct : P3654535288877706821.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063495] [A063495.P3654535288877706821.f1, A063495.P3654535288877706821.a, A063495.P9934370336374609921.a] [A008527, A008527.P465163722049944829.a]

end A063495

/-! ## A063495.P13950324453592512757

`A147875(n)+A064096(n)`
-/

namespace A063495.P13950324453592512757
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147875 n + A064096 n

end

end A063495.P13950324453592512757

namespace A063495

/-- `A147875(n)+A064096(n)` -/
def P13950324453592512757.Spec : Prop :=
  ∀ n, P13950324453592512757.a n = A063495 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13950324453592512757.correct : P13950324453592512757.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063495] [A063495.P13950324453592512757.a, A063495.P9934370336374609921.a] [A064096, A064096.P10751174025403048348.a, A147875, A147875.P2074133665203692447.a]

end A063495

/-! ## A063495.P14345705855025257245

`A220443(n)+A005898(n)`
-/

namespace A063495.P14345705855025257245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220443 n + A005898 n

end

end A063495.P14345705855025257245

namespace A063495

/-- `A220443(n)+A005898(n)` -/
def P14345705855025257245.Spec : Prop :=
  ∀ n, P14345705855025257245.a n = A063495 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14345705855025257245.correct : P14345705855025257245.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063495] [A063495.P14345705855025257245.a, A063495.P9934370336374609921.a] [A005898, A005898.P8127451400230703254.a, A220443, A220443.P13166015038943470805.a]

end A063495

/-!
# A063496: a(n) = (2*n - 1)*(8*n^2 - 8*n + 3)/3.

The programs for A063496, the canonical program `A063496.P13021448913619668162` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063496 has offset 1).

The definition of A063496 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A063496.anchor (n : ℕ) : (A063496 (n + 1) : ℚ) = (((2 * (n + 1) : ℤ) - 1) * ((8 * (n + 1) ^ 2 : ℤ) - (8 * (n + 1) : ℤ) + 3) : ℚ) / 3` in `Proof.A063.A063496`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A063496.P6702120719541629968

`ogf((1+15x+15x^2+x^3)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A063496.P6702120719541629968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 15, 15, 1] [1, -4, 6, -4, 1] n

end

end A063496.P6702120719541629968

namespace A063496

/-- `ogf((1+15x+15x^2+x^3)/(1-4x+6x^2-4x^3+x^4))` -/
def P6702120719541629968.Spec : Prop :=
  ∀ n, P6702120719541629968.a n = A063496 (n + 1)

end A063496

/-! ## A063496.P13021448913619668162

`(2*(n+1)-1)*(8*(n+1)²-8*(n+1)+3)/3`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A063496

/-- `(2*(n+1)-1)*(8*(n+1)²-8*(n+1)+3)/3` -/
def P13021448913619668162.Spec : Prop :=
  ∀ n, P13021448913619668162.a n = (A063496 (n + 1) : ℚ)

end A063496

/-! ## A063496.P4774736945877541079

`A005900(2*(n+1)-1)`
-/

namespace A063496.P4774736945877541079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005900 (2 * (n + 1) - 1)

end

end A063496.P4774736945877541079

namespace A063496

/-- `A005900(2*(n+1)-1)` -/
def P4774736945877541079.Spec : Prop :=
  ∀ n, P4774736945877541079.a n = A063496 (n + 1)

end A063496

/-! ## A063496.P3876931510971672683

`Δ[Δ[C(Δ[n²], 5)]]`
-/

namespace A063496.P3876931510971672683
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ((f3 (n + 1) : ℤ) - (f3 n : ℤ)).toNat 5

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A063496.P3876931510971672683

namespace A063496

/-- `Δ[Δ[C(Δ[n²], 5)]]` -/
def P3876931510971672683.Spec : Prop :=
  ∀ n, P3876931510971672683.a n = A063496 (n + 1)

end A063496

/-! ## A063496.P4754963950649046673

`∑[or(1, (4*n)²)]+n`
-/

namespace A063496.P4754963950649046673
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 ((4 * n) ^ 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + n

end

end A063496.P4754963950649046673

namespace A063496

/-- `∑[or(1, (4*n)²)]+n` -/
def P4754963950649046673.Spec : Prop :=
  ∀ n, (P4754963950649046673.a n : ℤ) = A063496 (n + 1)

end A063496

/-! ## A063496.P39160896605967913

`∑[floor((2/acot(2*n))²)]`
-/

namespace A063496.P39160896605967913
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 / SequenceMachineLib.acot (2 * n : ℝ)) ^ 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063496.P39160896605967913

namespace A063496

/-- `∑[floor((2/acot(2*n))²)]` -/
def P39160896605967913.Spec : Prop :=
  ∀ n, P39160896605967913.a n = A063496 (n + 1)

end A063496

/-! ## A063496.P15239496938491389113

`(4*n)²+a(n-1)+2` with `a(0)=1`
-/

namespace A063496.P15239496938491389113
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  (4 * n) ^ 2 + (a (n - 1) + 2)

end

end A063496.P15239496938491389113

namespace A063496

/-- `(4*n)²+a(n-1)+2` -/
def P15239496938491389113.Spec : Prop :=
  ∀ n, (P15239496938491389113.a n : ℤ) = A063496 (n + 1)

end A063496

/-! ## A063496.P8730414329167975805

`∑[A010006(n)]`
-/

namespace A063496.P8730414329167975805
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010006 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063496.P8730414329167975805

namespace A063496

/-- `∑[A010006(n)]` -/
def P8730414329167975805.Spec : Prop :=
  ∀ n, P8730414329167975805.a n = A063496 (n + 1)

end A063496

/-! ## A063496.P13368662972648834133

`A400618(n)-2*n`
-/

namespace A063496.P13368662972648834133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400618 n - (2 * n : ℤ)

end

end A063496.P13368662972648834133

namespace A063496

/-- `A400618(n)-2*n` -/
def P13368662972648834133.Spec : Prop :=
  ∀ n, P13368662972648834133.a n = A063496 (n + 1)

end A063496

/-! ## A063496.P8863255723955818568

`∑[A010005(n)+n²]`
-/

namespace A063496.P8863255723955818568
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010005 n + (n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063496.P8863255723955818568

namespace A063496

/-- `∑[A010005(n)+n²]` -/
def P8863255723955818568.Spec : Prop :=
  ∀ n, P8863255723955818568.a n = A063496 (n + 1)

end A063496

/-! ## A063496.P13189623887724599594

`∑[A010007(n)-n²]`
-/

namespace A063496.P13189623887724599594
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010007 n - (n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063496.P13189623887724599594

namespace A063496

/-- `∑[A010007(n)-n²]` -/
def P13189623887724599594.Spec : Prop :=
  ∀ n, P13189623887724599594.a n = A063496 (n + 1)

end A063496

/-! ## A063496.P4407132176100386048

`Δ[n*(A035597(n)-n)]`
-/

namespace A063496.P4407132176100386048
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A035597 n - (n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A063496.P4407132176100386048

namespace A063496

/-- `Δ[n*(A035597(n)-n)]` -/
def P4407132176100386048.Spec : Prop :=
  ∀ n, P4407132176100386048.a n = A063496 (n + 1)

end A063496

/-! ## A063496.P12085689928152265382

`2*A336288(n+1)-1`
-/

namespace A063496.P12085689928152265382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A336288 (n + 1) - 1

end

end A063496.P12085689928152265382

namespace A063496

/-- `2*A336288(n+1)-1` -/
def P12085689928152265382.Spec : Prop :=
  ∀ n, P12085689928152265382.a n = A063496 (n + 1)

end A063496

/-! ## A063496.P10949985494618643943

`A055112(n)+A005902(n)`
-/

namespace A063496.P10949985494618643943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055112 n + A005902 n

end

end A063496.P10949985494618643943

namespace A063496

/-- `A055112(n)+A005902(n)` -/
def P10949985494618643943.Spec : Prop :=
  ∀ n, P10949985494618643943.a n = A063496 (n + 1)

end A063496

/-! ## A063496.P1193380247457152191

`A085474(n)+A016742(n)`
-/

namespace A063496.P1193380247457152191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085474 n + A016742 n

end

end A063496.P1193380247457152191

namespace A063496

/-- `A085474(n)+A016742(n)` -/
def P1193380247457152191.Spec : Prop :=
  ∀ n, P1193380247457152191.a n = A063496 (n + 1)

end A063496

/-! ## A063496.P9540419505701155127

`A139757(n)+A000447(n)`
-/

namespace A063496.P9540419505701155127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139757 n + A000447 n

end

end A063496.P9540419505701155127

namespace A063496

/-- `A139757(n)+A000447(n)` -/
def P9540419505701155127.Spec : Prop :=
  ∀ n, P9540419505701155127.a n = A063496 (n + 1)

end A063496

/-! ## A063496.P9439701479088128243

`A300758(n)+A001845(n)`
-/

namespace A063496.P9439701479088128243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300758 n + A001845 n

end

end A063496.P9439701479088128243

namespace A063496

/-- `A300758(n)+A001845(n)` -/
def P9439701479088128243.Spec : Prop :=
  ∀ n, P9439701479088128243.a n = A063496 (n + 1)

end A063496

/-! ## A063496.P5352921927762470844

`A274974(n)+A061804(n)`
-/

namespace A063496.P5352921927762470844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274974 n + A061804 n

end

end A063496.P5352921927762470844

namespace A063496

/-- `A274974(n)+A061804(n)` -/
def P5352921927762470844.Spec : Prop :=
  ∀ n, P5352921927762470844.a n = A063496 (n + 1)

end A063496

/-! ## A063496.P15597386251258128555

`A302302(n)+A051662(n)`
-/

namespace A063496.P15597386251258128555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302302 n + A051662 n

end

end A063496.P15597386251258128555

namespace A063496

/-- `A302302(n)+A051662(n)` -/
def P15597386251258128555.Spec : Prop :=
  ∀ n, P15597386251258128555.a n = A063496 (n + 1)

end A063496

/-! ## A063496.P4737295320237360147

`A299646(n)+A115519(n)`
-/

namespace A063496.P4737295320237360147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299646 n + A115519 n

end

end A063496.P4737295320237360147

namespace A063496

/-- `A299646(n)+A115519(n)` -/
def P4737295320237360147.Spec : Prop :=
  ∀ n, P4737295320237360147.a n = A063496 (n + 1)

end A063496

/-!
# A063497: Number of atoms in first n shells of type I hyperfullerene.

The programs for A063497, the canonical program `A063497.P14189921204005272401` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063497 has offset 0).

The definition of A063497 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A063497.P2517383986006511082

`ogf((60x+60x^2)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A063497.P2517383986006511082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 60, 60] [1, -4, 6, -4, 1] n

end

end A063497.P2517383986006511082

namespace A063497

/-- `ogf((60x+60x^2)/(1-4x+6x^2-4x^3+x^4))` -/
def P2517383986006511082.Spec : Prop :=
  ∀ n, P2517383986006511082.a n = A063497 n

/-- Found by the tactic `generating_function`. -/
theorem P2517383986006511082.correct : P2517383986006511082.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A063497, Nat.add_sub_cancel, A063497.P2517383986006511082.a, A063497.P14189921204005272401.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A063497

/-! ## A063497.P14189921204005272401

`20*n^3+30*n²+10*n`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A063497

/-- `20*n^3+30*n²+10*n` -/
def P14189921204005272401.Spec : Prop :=
  ∀ n, (P14189921204005272401.a n : ℤ) = A063497 n

theorem P14189921204005272401.correct : P14189921204005272401.Spec := by
  intro n
  simp only [A063497]

end A063497

/-! ## A063497.P1853609517841846183

`Δ[10*C(n², 2)]`
-/

namespace A063497.P1853609517841846183
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10 * Nat.choose (n ^ 2) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A063497.P1853609517841846183

namespace A063497

/-- `Δ[10*C(n², 2)]` -/
def P1853609517841846183.Spec : Prop :=
  ∀ n, P1853609517841846183.a n = A063497 n

/-- Found by the tactic `unfold_references`. -/
theorem P1853609517841846183.correct : P1853609517841846183.Spec := by
  intro n
  simp only [A063497, Nat.add_sub_cancel, A063497.P1853609517841846183.f1, A063497.P1853609517841846183.a, A063497.P14189921204005272401.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A063497

/-! ## A063497.P14376456201114021531

`lcm(2, 60*∑[n²])`
-/

namespace A063497.P14376456201114021531
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 (60 * (∑ j ∈ Finset.range (n + 1), f1 j))

end

end A063497.P14376456201114021531

namespace A063497

/-- `lcm(2, 60*∑[n²])` -/
def P14376456201114021531.Spec : Prop :=
  ∀ n, (P14376456201114021531.a n : ℤ) = A063497 n

end A063497

/-! ## A063497.P5932494117150848244

`10*Δ[C(n*n, 2)]`
-/

namespace A063497.P5932494117150848244
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n * n) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  10 * ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A063497.P5932494117150848244

namespace A063497

/-- `10*Δ[C(n*n, 2)]` -/
def P5932494117150848244.Spec : Prop :=
  ∀ n, P5932494117150848244.a n = A063497 n

/-- Found by the tactic `unfold_references`. -/
theorem P5932494117150848244.correct : P5932494117150848244.Spec := by
  intro n
  simp only [A063497, Nat.add_sub_cancel, A063497.P5932494117150848244.f1, A063497.P5932494117150848244.a, A063497.P14189921204005272401.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A063497

/-! ## A063497.P17795316721007502042

`15*C(2*(n+1), 3)`
-/

namespace A063497.P17795316721007502042
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  15 * Nat.choose (2 * (n + 1)) 3

end

end A063497.P17795316721007502042

namespace A063497

/-- `15*C(2*(n+1), 3)` -/
def P17795316721007502042.Spec : Prop :=
  ∀ n, (P17795316721007502042.a n : ℤ) = A063497 n

/-- Found by the tactic `unfold_references`. -/
theorem P17795316721007502042.correct : P17795316721007502042.Spec := by
  intro n
  simp only [A063497, Nat.add_sub_cancel, A063497.P17795316721007502042.a, A063497.P14189921204005272401.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A063497

/-! ## A063497.P17439938379876609838

`a(n-1)+60*n²` with `a(0)=0`
-/

namespace A063497.P17439938379876609838
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + 60 * n ^ 2

end

end A063497.P17439938379876609838

namespace A063497

/-- `a(n-1)+60*n²` -/
def P17439938379876609838.Spec : Prop :=
  ∀ n, (P17439938379876609838.a n : ℤ) = A063497 n

/-- Found by the tactic `induction_first_order`. -/
theorem P17439938379876609838.correct : P17439938379876609838.Spec := by
  intro n
  induction n with
  | zero => simp [A063497, A063497.P17439938379876609838.a, A063497.P14189921204005272401.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A063497, Nat.add_sub_cancel, A063497.P17439938379876609838.a, A063497.P14189921204005272401.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A063497

/-! ## A063497.P4319110103175445547

`lcm(4, 2*n+1)*∑[5*n]`
-/

namespace A063497.P4319110103175445547
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 4 (2 * n + 1) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A063497.P4319110103175445547

namespace A063497

/-- `lcm(4, 2*n+1)*∑[5*n]` -/
def P4319110103175445547.Spec : Prop :=
  ∀ n, (P4319110103175445547.a n : ℤ) = A063497 n

end A063497

/-! ## A063497.P4663935633832397343

`5*n*∑[a(n-1)+8]` with `a(0)=2`
-/

namespace A063497.P4663935633832397343
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2] fun n f1 =>
  f1 (n - 1) + 8

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 * (n * (∑ j ∈ Finset.range (n + 1), f1 j))

end

end A063497.P4663935633832397343

namespace A063497

/-- `5*n*∑[a(n-1)+8]` -/
def P4663935633832397343.Spec : Prop :=
  ∀ n, (P4663935633832397343.a n : ℤ) = A063497 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4663935633832397343.correct : P4663935633832397343.Spec := by
  sequence_tactic Tactics.keepers_merged [A063497] [A063497.P4663935633832397343.f1, A063497.P4663935633832397343.a, A063497.P14189921204005272401.a] []

end A063497

/-! ## A063497.P4106227125622708847

`10*(2*n+1)*lcm(n, n+1)`
-/

namespace A063497.P4106227125622708847
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10 * (2 * n + 1) * Nat.lcm n (n + 1)

end

end A063497.P4106227125622708847

namespace A063497

/-- `10*(2*n+1)*lcm(n, n+1)` -/
def P4106227125622708847.Spec : Prop :=
  ∀ n, (P4106227125622708847.a n : ℤ) = A063497 n

end A063497

/-! ## A063497.P11049403596590377114

`3*A188050(n)`
-/

namespace A063497.P11049403596590377114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A188050 n

end

end A063497.P11049403596590377114

namespace A063497

/-- `3*A188050(n)` -/
def P11049403596590377114.Spec : Prop :=
  ∀ n, P11049403596590377114.a n = A063497 n

end A063497

/-! ## A063497.P17385860114723555975

`5*A300758(n)`
-/

namespace A063497.P17385860114723555975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A300758 n

end

end A063497.P17385860114723555975

namespace A063497

/-- `5*A300758(n)` -/
def P17385860114723555975.Spec : Prop :=
  ∀ n, P17385860114723555975.a n = A063497 n

/-- Found by the tactic `unfold_references`. -/
theorem P17385860114723555975.correct : P17385860114723555975.Spec := by
  intro n
  simp only [A063497, Nat.add_sub_cancel, A063497.P17385860114723555975.a, A063497.P14189921204005272401.a, A300758, A300758.P12177003143173864216.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A063497

/-! ## A063497.P17204861667092833018

`10*A055112(n)`
-/

namespace A063497.P17204861667092833018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  10 * A055112 n

end

end A063497.P17204861667092833018

namespace A063497

/-- `10*A055112(n)` -/
def P17204861667092833018.Spec : Prop :=
  ∀ n, P17204861667092833018.a n = A063497 n

/-- Found by the tactic `unfold_references`. -/
theorem P17204861667092833018.correct : P17204861667092833018.Spec := by
  intro n
  simp only [A063497, Nat.add_sub_cancel, A063497.P17204861667092833018.a, A063497.P14189921204005272401.a, A055112, A055112.P15553195109781773626.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A063497

/-! ## A063497.P13032132627009177395

`20*A059270(n)`
-/

namespace A063497.P13032132627009177395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  20 * A059270 n

end

end A063497.P13032132627009177395

namespace A063497

/-- `20*A059270(n)` -/
def P13032132627009177395.Spec : Prop :=
  ∀ n, P13032132627009177395.a n = A063497 n

end A063497

/-! ## A063497.P7094708786402702025

`30*A006331(n)`
-/

namespace A063497.P7094708786402702025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  30 * A006331 n

end

end A063497.P7094708786402702025

namespace A063497

/-- `30*A006331(n)` -/
def P7094708786402702025.Spec : Prop :=
  ∀ n, P7094708786402702025.a n = A063497 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7094708786402702025.correct : P7094708786402702025.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063497] [A063497.P7094708786402702025.a, A063497.P14189921204005272401.a] [A006331, A006331.P17861476964948562924.a]

end A063497

/-! ## A063497.P18417024958043916629

`60*A000330(n)`
-/

namespace A063497.P18417024958043916629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  60 * A000330 n

end

end A063497.P18417024958043916629

namespace A063497

/-- `60*A000330(n)` -/
def P18417024958043916629.Spec : Prop :=
  ∀ n, P18417024958043916629.a n = A063497 n

end A063497

/-! ## A063497.P6952917069673595088

`∑[A158673(n)-1]`
-/

namespace A063497.P6952917069673595088
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158673 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063497.P6952917069673595088

namespace A063497

/-- `∑[A158673(n)-1]` -/
def P6952917069673595088.Spec : Prop :=
  ∀ n, P6952917069673595088.a n = A063497 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6952917069673595088.correct : P6952917069673595088.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063497] [A063497.P6952917069673595088.f1, A063497.P6952917069673595088.a, A063497.P14189921204005272401.a] [A158673, A158673.P11583470406906896367.a]

end A063497

/-! ## A063497.P8018134663999150761

`∑[2*A244636(n)]`
-/

namespace A063497.P8018134663999150761
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A244636 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063497.P8018134663999150761

namespace A063497

/-- `∑[2*A244636(n)]` -/
def P8018134663999150761.Spec : Prop :=
  ∀ n, P8018134663999150761.a n = A063497 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8018134663999150761.correct : P8018134663999150761.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063497] [A063497.P8018134663999150761.f1, A063497.P8018134663999150761.a, A063497.P14189921204005272401.a] [A244636, A244636.P15245594885132756061.a]

end A063497

/-! ## A063497.P3565662936066157199

`∑[3*A195322(n)]`
-/

namespace A063497.P3565662936066157199
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A195322 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063497.P3565662936066157199

namespace A063497

/-- `∑[3*A195322(n)]` -/
def P3565662936066157199.Spec : Prop :=
  ∀ n, P3565662936066157199.a n = A063497 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3565662936066157199.correct : P3565662936066157199.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063497] [A063497.P3565662936066157199.f1, A063497.P3565662936066157199.a, A063497.P14189921204005272401.a] [A195322, A195322.P14642345599838426870.a]

end A063497

/-! ## A063497.P7044492258984653651

`∑[5*A135453(n)]`
-/

namespace A063497.P7044492258984653651
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A135453 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063497.P7044492258984653651

namespace A063497

/-- `∑[5*A135453(n)]` -/
def P7044492258984653651.Spec : Prop :=
  ∀ n, P7044492258984653651.a n = A063497 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7044492258984653651.correct : P7044492258984653651.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063497] [A063497.P7044492258984653651.f1, A063497.P7044492258984653651.a, A063497.P14189921204005272401.a] [A135453, A135453.P11012822800042862878.a]

end A063497

/-!
# A063498: Number of atoms in cluster of n layers around C_60.

The programs for A063498, the canonical program `A063498.P15502699516813826074` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063498 has offset 0).

The definition of A063498 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A063498.P15502699516813826074

`ogf((32x-24x^2+12x^3)/(1-4x+6x^2-4x^3+x^4))`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A063498

/-- `ogf((32x-24x^2+12x^3)/(1-4x+6x^2-4x^3+x^4))` -/
def P15502699516813826074.Spec : Prop :=
  ∀ n, P15502699516813826074.a n = A063498 n

theorem P15502699516813826074.correct : P15502699516813826074.Spec := by
  intro n
  simp only [A063498]

end A063498

/-! ## A063498.P1596618943449873521

`10*n²+(10*n^3+56*n)/3`
-/

namespace A063498.P1596618943449873521
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (10 * n ^ 2 : ℚ) + (10 * n ^ 3 + 56 * n : ℚ) / 3

end

end A063498.P1596618943449873521

namespace A063498

/-- `10*n²+(10*n^3+56*n)/3` -/
def P1596618943449873521.Spec : Prop :=
  ∀ n, P1596618943449873521.a n = (A063498 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P1596618943449873521.correct : P1596618943449873521.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A063498, Nat.add_sub_cancel, A063498.P1596618943449873521.a, A063498.P15502699516813826074.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A063498

/-! ## A063498.P6624093187428725182

`C(2*n, 3)+2*n*(n+3)²`
-/

namespace A063498.P6624093187428725182
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 * n) 3 + 2 * n * (n + 3) ^ 2

end

end A063498.P6624093187428725182

namespace A063498

/-- `C(2*n, 3)+2*n*(n+3)²` -/
def P6624093187428725182.Spec : Prop :=
  ∀ n, (P6624093187428725182.a n : ℤ) = A063498 n

/-- Found by the tactic `generating_function`. -/
theorem P6624093187428725182.correct : P6624093187428725182.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A063498, Nat.add_sub_cancel, A063498.P6624093187428725182.a, A063498.P15502699516813826074.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A063498

/-! ## A063498.P6803097572280879292

`2*(5*A145069(n)+n)`
-/

namespace A063498.P6803097572280879292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (5 * A145069 n + (n : ℤ))

end

end A063498.P6803097572280879292

namespace A063498

/-- `2*(5*A145069(n)+n)` -/
def P6803097572280879292.Spec : Prop :=
  ∀ n, P6803097572280879292.a n = A063498 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6803097572280879292.correct : P6803097572280879292.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063498] [A063498.P6803097572280879292.a, A063498.P15502699516813826074.a] [A145069, A145069.P205354830491156560.a]

end A063498

/-! ## A063498.P9572086399607616307

`4*(A008585(n)+∑[∑[5*n]])`
-/

namespace A063498.P9572086399607616307
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 * n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * (A008585 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ))

end

end A063498.P9572086399607616307

namespace A063498

/-- `4*(A008585(n)+∑[∑[5*n]])` -/
def P9572086399607616307.Spec : Prop :=
  ∀ n, P9572086399607616307.a n = A063498 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9572086399607616307.correct : P9572086399607616307.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063498] [A063498.P9572086399607616307.f2, A063498.P9572086399607616307.f1, A063498.P9572086399607616307.a, A063498.P15502699516813826074.a] [A008585, A008585.P13732812384316341435.a]

end A063498

/-! ## A063498.P4350235219594741113

`4*(A092185(n)+A005843(n))`
-/

namespace A063498.P4350235219594741113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * (A092185 n + A005843 n)

end

end A063498.P4350235219594741113

namespace A063498

/-- `4*(A092185(n)+A005843(n))` -/
def P4350235219594741113.Spec : Prop :=
  ∀ n, P4350235219594741113.a n = A063498 n

end A063498

/-! ## A063498.P3974465726530476205

`2*(A008588(n)+∑[A124080(n)])`
-/

namespace A063498.P3974465726530476205
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124080 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A008588 n + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A063498.P3974465726530476205

namespace A063498

/-- `2*(A008588(n)+∑[A124080(n)])` -/
def P3974465726530476205.Spec : Prop :=
  ∀ n, P3974465726530476205.a n = A063498 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3974465726530476205.correct : P3974465726530476205.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063498] [A063498.P3974465726530476205.f1, A063498.P3974465726530476205.a, A063498.P15502699516813826074.a] [A008588, A008588.P12386450284809463491.a, A124080, A124080.P13908832204994963490.a]

end A063498

/-! ## A063498.P13430388691461327237

`4*(∑[A016885(∑[n])]-3)`
-/

namespace A063498.P13430388691461327237
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016885 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * (∑ j ∈ Finset.range (n + 1), f1 j - 3)

end

end A063498.P13430388691461327237

namespace A063498

/-- `4*(∑[A016885(∑[n])]-3)` -/
def P13430388691461327237.Spec : Prop :=
  ∀ n, P13430388691461327237.a n = A063498 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13430388691461327237.correct : P13430388691461327237.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063498] [A063498.P13430388691461327237.f2, A063498.P13430388691461327237.f1, A063498.P13430388691461327237.a, A063498.P15502699516813826074.a] [A016885, A016885.P12442016633976001399.a]

end A063498

/-! ## A063498.P16314487022551382347

`2*(∑[A017341(∑[n])]-6)`
-/

namespace A063498.P16314487022551382347
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017341 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j - 6)

end

end A063498.P16314487022551382347

namespace A063498

/-- `2*(∑[A017341(∑[n])]-6)` -/
def P16314487022551382347.Spec : Prop :=
  ∀ n, P16314487022551382347.a n = A063498 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16314487022551382347.correct : P16314487022551382347.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063498] [A063498.P16314487022551382347.f2, A063498.P16314487022551382347.f1, A063498.P16314487022551382347.a, A063498.P15502699516813826074.a] [A017341, A017341.P14977180853961305525.a]

end A063498

/-!
# A063499: Primes of the form prime(n) + n!.

The programs for A063499, there is no canonical definition to state claims against.
-/

/-! ## A063499.P7677489167107051973

`A121926(A064278(1+n))`
-/

namespace A063499.P7677489167107051973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121926 (A064278 (1 + n)).toNat

end

end A063499.P7677489167107051973

/-! ## A063499.P6193707946952797055

`A000040(A064278(n+1))+A325323(n+1)!`
-/

namespace A063499.P6193707946952797055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A064278 (n + 1)).toNat + (Nat.factorial (A325323 (n + 1)).toNat : ℤ)

end

end A063499.P6193707946952797055

/-! ## A063499.P6495451078500070041

`p?[A121926(n+1)]`
-/

namespace A063499.P6495451078500070041
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121926 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A063499.P6495451078500070041

