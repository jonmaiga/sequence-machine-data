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
import Seq.B000.C015
import Seq.B000.C016
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C031
import Seq.B000.C032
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
import Seq.B000.C048
import Seq.B000.C049
import Seq.B000.C052
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C010
import Seq.B001.C011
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
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A228100: Triangle in which n-th row lists all partitions of n, such that partitions of n into m parts appear in lexicographic order previous to the partitions of n into k parts if k < m. (Fenner-Loizou tree.)

The programs for A228100, there is no canonical definition to state claims against.
-/

/-! ## A228100.P2693867023475422069

`A193073(1+n)+A185709(A331461(n))`
-/

namespace A228100.P2693867023475422069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193073 (1 + n) + A185709 (A331461 n).toNat

end

end A228100.P2693867023475422069

/-!
# A228101: a(n) is the least k such that (2n)^(2^k) + 1 is a prime; a(n) = -1 if a prime (2n)^(2^k) + 1 is unknown, or = -2 if impossible.

The programs for A228101, there is no canonical definition to state claims against.
-/

/-! ## A228101.P18243144739983609980

`A079706(n+1)-A043568(n)`
-/

namespace A228101.P18243144739983609980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079706 (n + 1) - A043568 n

end

end A228101.P18243144739983609980

/-! ## A228101.P6684019122587112902

`A079706(n+1)-A127836(n)`
-/

namespace A228101.P6684019122587112902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079706 (n + 1) - A127836 n

end

end A228101.P6684019122587112902

/-! ## A228101.P2211705411894640305

`A079706(n+1)-A152831(n)`
-/

namespace A228101.P2211705411894640305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079706 (n + 1) - A152831 n

end

end A228101.P2211705411894640305

/-! ## A228101.P4723292373741646250

`A079706(n+1)-A274196(n)`
-/

namespace A228101.P4723292373741646250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079706 (n + 1) - A274196 n

end

end A228101.P4723292373741646250

/-! ## A228101.P5281163690587720054

`A079706(n+1)-A043290(n+1)`
-/

namespace A228101.P5281163690587720054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079706 (n + 1) - A043290 (n + 1)

end

end A228101.P5281163690587720054

/-!
# A228102: Numbers n such that sum of all primes <=n is prime.

The programs for A228102, the canonical program `A228102.P7143956737170160369` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A228102 has offset 1).

The definition of A228102 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 353 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A228102.P7143956737170160369

`eq[1, ∑{e}[A063960(2*n+1), #]]`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A228102

/-- `eq[1, ∑{e}[A063960(2*n+1), #]]` -/
def P7143956737170160369.Spec : Prop :=
  ∀ n, (P7143956737170160369.a n : ℤ) = A228102 (n + 1)

theorem P7143956737170160369.correct : P7143956737170160369.Spec := by
  intro n
  simp only [A228102, Nat.add_sub_cancel]

end A228102

/-! ## A228102.P7168409306749268204

`eq[1, A003415(A063960(2*n+1))]`
-/

namespace A228102.P7168409306749268204
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 (A063960 (2 * n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A228102.P7168409306749268204

namespace A228102

/-- `eq[1, A003415(A063960(2*n+1))]` -/
def P7168409306749268204.Spec : Prop :=
  ∀ n, (P7168409306749268204.a n : ℤ) = A228102 (n + 1)

end A228102

/-! ## A228102.P16632689405688588323

`eq[1, A003415(A007504(A230980(n)))]`
-/

namespace A228102.P16632689405688588323
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 (A007504 (A230980 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A228102.P16632689405688588323

namespace A228102

/-- `eq[1, A003415(A007504(A230980(n)))]` -/
def P16632689405688588323.Spec : Prop :=
  ∀ n, (P16632689405688588323.a n : ℤ) = A228102 (n + 1)

end A228102

/-! ## A228102.P1065411315190307333

`eq[1, A181651(A101300(n))]`
-/

namespace A228102.P1065411315190307333
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181651 (A101300 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A228102.P1065411315190307333

namespace A228102

/-- `eq[1, A181651(A101300(n))]` -/
def P1065411315190307333.Spec : Prop :=
  ∀ n, (P1065411315190307333.a n : ℤ) = A228102 (n + 1)

end A228102

/-! ## A228102.P15356587594089127244

`eq[char[A228357(n+1)], A151810(n)]`
-/

namespace A228102.P15356587594089127244
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228357 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151810 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A228102.P15356587594089127244

namespace A228102

/-- `eq[char[A228357(n+1)], A151810(n)]` -/
def P15356587594089127244.Spec : Prop :=
  ∀ n, (P15356587594089127244.a n : ℤ) = A228102 (n + 1)

end A228102

/-!
# A228103: Numbers k whose base-10 digits can be split into two parts, q and r, with k = (q-r)^2.

The programs for A228103, there is no canonical definition to state claims against.
-/

/-! ## A228103.P8880487727595014920

`A228381(1+n)²`
-/

namespace A228103.P8880487727595014920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228381 (1 + n) ^ 2

end

end A228103.P8880487727595014920

/-! ## A228103.P4965692748843103502

`A228381(n+1)^2`
-/

namespace A228103.P4965692748843103502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228381 (n + 1) ^ 2

end

end A228103.P4965692748843103502

/-! ## A228103.P7431613652061955711

`A228381(n+1)*A228381(A000027(n+1))`
-/

namespace A228103.P7431613652061955711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228381 (n + 1) * A228381 (A000027 (n + 1)).toNat

end

end A228103.P7431613652061955711

/-! ## A228103.P2866976380836190578

`A228381(n+1)*A228381(A032742(2*(n+1)))`
-/

namespace A228103.P2866976380836190578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228381 (n + 1) * A228381 (A032742 (2 * (n + 1))).toNat

end

end A228103.P2866976380836190578

/-! ## A228103.P13987168486374222164

`A228381(n+1)%A238237(n+1)*A228381(n+1)`
-/

namespace A228103.P13987168486374222164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A228381 (n + 1)) (A238237 (n + 1)) * A228381 (n + 1)

end

end A228103.P13987168486374222164

/-!
# A228104: Numbers of form 2^(2i-1)*3^j, with i,j > 0.

The programs for A228104, there is no canonical definition to state claims against.
-/

/-! ## A228104.P11519216035911092731

`6*A025613(1+n)`
-/

namespace A228104.P11519216035911092731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A025613 (1 + n)

end

end A228104.P11519216035911092731

/-! ## A228104.P10880067488848066075

`3*(1+A191145(n+1))`
-/

namespace A228104.P10880067488848066075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (1 + A191145 (n + 1))

end

end A228104.P10880067488848066075

/-! ## A228104.P3619265816588806257

`∩[A187778(n+1), A191145(n+1)+1]`
-/

namespace A228104.P3619265816588806257
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187778 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191145 (n + 1) + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A228104.P3619265816588806257

/-! ## A228104.P12226374873471415601

`∩[A033845(n+1), A270140(n+1)]`
-/

namespace A228104.P12226374873471415601
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033845 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270140 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A228104.P12226374873471415601

/-! ## A228104.P1047998243759587169

`∩[A065119(n+1), A270140(n+1)]`
-/

namespace A228104.P1047998243759587169
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065119 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270140 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A228104.P1047998243759587169

/-! ## A228104.P17969483901668318165

`∩[A270140(n+1), A362948(n+1)]`
-/

namespace A228104.P17969483901668318165
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270140 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362948 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A228104.P17969483901668318165

/-! ## A228104.P24900160280618836

`∩[A000423(n+1), A011775(n+1)]`
-/

namespace A228104.P24900160280618836
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000423 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011775 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A228104.P24900160280618836

/-! ## A228104.P10017046972974855754

`∩[A011775(n+1), A033845(n+1)]`
-/

namespace A228104.P10017046972974855754
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011775 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033845 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A228104.P10017046972974855754

/-! ## A228104.P16637154412153607573

`∩[A011775(n+1), A065119(n+1)]`
-/

namespace A228104.P16637154412153607573
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011775 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065119 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A228104.P16637154412153607573

/-! ## A228104.P18112130311636085834

`∩[A011775(n+1), A362948(n+1)]`
-/

namespace A228104.P18112130311636085834
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011775 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362948 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A228104.P18112130311636085834

/-!
# A228105: a(n) = 432*n^6.

The programs for A228105, the canonical program `A228105.P6323706678733223273` is in `Seq.B000.C037`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A228105 has offset 0).

The definition of A228105 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `432*n^6` (program `A228105.P6323706678733223273`, by `A228105.P6323706678733223273.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A228105.P6323706678733223273

`432*n^6`

The canonical program, it is in `Seq.B000.C037`.
-/

namespace A228105

/-- `432*n^6` -/
def P6323706678733223273.Spec : Prop :=
  ∀ n, (P6323706678733223273.a n : ℤ) = A228105 n

theorem P6323706678733223273.correct : P6323706678733223273.Spec := by
  intro n
  simp only [A228105]

end A228105

/-!
# A228106: Three-dimensional table read by rows: T(n,k,r) (1 <= k <= n, r >= 1) is the number of partitions in the r-th run of strictly increasing numbers of 2 X 2 squares in the list of partitions of an n X k rectangle into integer-sided squares, considering only the list of parts.

The programs for A228106, there is no canonical definition to state claims against.
-/

/-! ## A228106.P17417085381129977899

`A000688(xor(5, A110441(3*n+1)))`
-/

namespace A228106.P17417085381129977899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000688 (Int.xor 5 (A110441 (3 * n + 1))).toNat

end

end A228106.P17417085381129977899

/-! ## A228106.P1012455837448407573

`A036036(A102660(2*(n+1))*A319951(n+3))`
-/

namespace A228106.P1012455837448407573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036036 (A102660 (2 * (n + 1)) * A319951 (n + 3)).toNat

end

end A228106.P1012455837448407573

/-!
# A228107: Triangle read by rows: T(n,k) (1 <= k <= n) = number of runs of strictly increasing numbers of 2 X 2 squares in the list of partitions of an n X k rectangle into integer-sided squares, considering only the list of parts, where partition sorting order is ascending with larger squares taking higher precedence.

The programs for A228107, there is no canonical definition to state claims against.
-/

/-! ## A228107.P10594337224981295288

`A306440(A124320(n))`
-/

namespace A228107.P10594337224981295288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306440 (A124320 n).toNat

end

end A228107.P10594337224981295288

/-! ## A228107.P14613102073494874050

`A213251(A245405(n))`
-/

namespace A228107.P14613102073494874050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213251 (A245405 n).toNat

end

end A228107.P14613102073494874050

/-! ## A228107.P6001826483761552155

`A390764(A215080(n))`
-/

namespace A228107.P6001826483761552155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390764 (A215080 n).toNat

end

end A228107.P6001826483761552155

/-! ## A228107.P9452982967302137045

`A320065(A293785(n))`
-/

namespace A228107.P9452982967302137045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320065 (A293785 n).toNat

end

end A228107.P9452982967302137045

/-! ## A228107.P4361810251858525357

`A390767(A347034(n+1))`
-/

namespace A228107.P4361810251858525357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390767 (A347034 (n + 1)).toNat

end

end A228107.P4361810251858525357

/-!
# A228108: Number of pairs (x, y) with 0 <= x, y <= n such that the distance between two points is a positive integer.

The programs for A228108, there is no canonical definition to state claims against.
-/

/-! ## A228108.P12387072398320002906

`∑[A120370((n+2)²+n-1)]`
-/

namespace A228108.P12387072398320002906
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120370 (((n + 2) ^ 2 : ℤ) + ((n : ℤ) - 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A228108.P12387072398320002906

/-! ## A228108.P6458910402195262659

`∑[∑[∑[2*A190911(n^n+3)]-2]]`
-/

namespace A228108.P6458910402195262659
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A190911 (n ^ n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j - 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A228108.P6458910402195262659

/-!
# A228109: Height after n-th step of an infinite staircase which is the lower part of a structure whose upper part is the infinite Dyck path of A228110.

The programs for A228109, there is no canonical definition to state claims against.
-/

/-! ## A228109.P3268711013403675322

`(-(n%2))^A157397(2*n+1)`
-/

namespace A228109.P3268711013403675322
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (-((n % 2 : ℕ) : ℤ) : ℚ) ^ (A157397 (2 * n + 1) : ℤ)

end

end A228109.P3268711013403675322

/-! ## A228109.P14590762302339691366

`(gcd(2, n)-2)^A325768(3*n+2)`
-/

namespace A228109.P14590762302339691366
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((Nat.gcd 2 n : ℤ) - 2 : ℚ) ^ (A325768 (3 * n + 2) : ℤ)

end

end A228109.P14590762302339691366

/-! ## A228109.P8647921277522300741

`A008683(A107732(n+3)+3)`
-/

namespace A228109.P8647921277522300741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (A107732 (n + 3) + 3).toNat

end

end A228109.P8647921277522300741

/-! ## A228109.P8656335217806395621

`A046978(17*A338422(n+1))`
-/

namespace A228109.P8656335217806395621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046978 (17 * A338422 (n + 1)).toNat

end

end A228109.P8656335217806395621

/-! ## A228109.P10683734095011434170

`A056594(A307677(n+1)+n)`
-/

namespace A228109.P10683734095011434170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056594 (A307677 (n + 1) + (n : ℤ)).toNat

end

end A228109.P10683734095011434170

/-!
# A228110: Height after n-th step of the infinite Dyck path in which the k-th ascending line segment has A141285(k) steps and the k-th descending line segment has A194446(k) steps, n >= 0, k >= 1.

The programs for A228110, there is no canonical definition to state claims against.
-/

/-! ## A228110.P14871301104552167640

`A053615(lt[A069770(2*n+1), 53])`
-/

namespace A228110.P14871301104552167640
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069770 (2 * n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  53

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053615 (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n)

end

end A228110.P14871301104552167640

/-!
# A228111: Integer nearest to (S(n)*F(4n)(S(n))), where F(4n)(x) are Fibonacci polynomials of multiple of 4 indices (4n) and S(n) = Sum_{i=0..3} (C(i)*(log(log(A*(B+n^2))))^i) (see coefficients A, B, C(i) in comments).

The programs for A228111, there is no canonical definition to state claims against.
-/

/-! ## A228111.P11196222683540437946

`Δ[A006880(n)]-A228112(n+1)`
-/

namespace A228111.P11196222683540437946
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006880 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A228112 (n + 1)

end

end A228111.P11196222683540437946

/-! ## A228111.P6050790095034913801

`A006879(n+1)-A228112(n+1)`
-/

namespace A228111.P6050790095034913801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006879 (n + 1) - A228112 (n + 1)

end

end A228111.P6050790095034913801

/-! ## A228111.P17950257302932417659

`Δ[A090226(n+1)]-A228112(n+1)`
-/

namespace A228111.P17950257302932417659
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090226 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A228112 (n + 1)

end

end A228111.P17950257302932417659

/-! ## A228111.P18317231770828813476

`A006880(n+1)-(A228112(n+1)+A006880(n))`
-/

namespace A228111.P18317231770828813476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006880 (n + 1) - (A228112 (n + 1) + A006880 n)

end

end A228111.P18317231770828813476

/-! ## A228111.P16003220413703127284

`A228067(n+1)+A228068(n+1)-A228112(n+1)`
-/

namespace A228111.P16003220413703127284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228067 (n + 1) + (A228068 (n + 1) - A228112 (n + 1))

end

end A228111.P16003220413703127284

/-!
# A228112: Difference between the number of primes with n digits (A006879) and the 6-parametric approximation of that number in A228111.

The programs for A228112, there is no canonical definition to state claims against.
-/

/-! ## A228112.P12212608724227498606

`A006879(n+1)-A228111(n+1)`
-/

namespace A228112.P12212608724227498606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006879 (n + 1) - A228111 (n + 1)

end

end A228112.P12212608724227498606

/-! ## A228112.P7358722464677064319

`Δ[A006880(n)]-A228111(n+1)`
-/

namespace A228112.P7358722464677064319
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006880 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A228111 (n + 1)

end

end A228112.P7358722464677064319

/-! ## A228112.P725366493270532063

`Δ[A090226(n+1)]-A228111(n+1)`
-/

namespace A228112.P725366493270532063
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090226 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A228111 (n + 1)

end

end A228112.P725366493270532063

/-! ## A228112.P4730861215127123208

`A006880(n+1)-(A228111(n+1)+A006880(n))`
-/

namespace A228112.P4730861215127123208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006880 (n + 1) - (A228111 (n + 1) + A006880 n)

end

end A228112.P4730861215127123208

/-! ## A228112.P9307613833593877628

`A228113(n+1)+A228114(n+1)-A228111(n+1)`
-/

namespace A228112.P9307613833593877628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228113 (n + 1) + (A228114 (n + 1) - A228111 (n + 1))

end

end A228112.P9307613833593877628

/-!
# A228113: First differences of A057793.

The programs for A228113, there is no canonical definition to state claims against.
-/

/-! ## A228113.P10589474361987181115

`Δ[A006880(n)]-A228114(n+1)`
-/

namespace A228113.P10589474361987181115
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006880 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A228114 (n + 1)

end

end A228113.P10589474361987181115

/-! ## A228113.P11467164220425216951

`A006879(1+n)-A228114(n+1)`
-/

namespace A228113.P11467164220425216951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006879 (1 + n) - A228114 (n + 1)

end

end A228113.P11467164220425216951

/-! ## A228113.P9751225421983763705

`Δ[A090226(n+1)]-A228114(n+1)`
-/

namespace A228113.P9751225421983763705
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090226 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A228114 (n + 1)

end

end A228113.P9751225421983763705

/-! ## A228113.P4528539417698155753

`Δ[A122121(A005843(n))]-A228114(n+1)`
-/

namespace A228113.P4528539417698155753
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122121 (A005843 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A228114 (n + 1)

end

end A228113.P4528539417698155753

/-! ## A228113.P3006419233063786744

`A006880(n+1)-(A228114(n+1)+A006880(n))`
-/

namespace A228113.P3006419233063786744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006880 (n + 1) - (A228114 (n + 1) + A006880 n)

end

end A228113.P3006419233063786744

/-!
# A228114: Difference between the number of primes with n digits (A006879) and the difference of consecutive integers nearest to Riemann(10^n) (see A228113).

The programs for A228114, there is no canonical definition to state claims against.
-/

/-! ## A228114.P13910449978350690114

`A006879(n+1)-A228113(n+1)`
-/

namespace A228114.P13910449978350690114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006879 (n + 1) - A228113 (n + 1)

end

end A228114.P13910449978350690114

/-! ## A228114.P10144217869270647755

`Δ[A006880(n)]-A228113(n+1)`
-/

namespace A228114.P10144217869270647755
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006880 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A228113 (n + 1)

end

end A228114.P10144217869270647755

/-! ## A228114.P4336686402017007093

`Δ[A090226(n+1)]-A228113(n+1)`
-/

namespace A228114.P4336686402017007093
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090226 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A228113 (n + 1)

end

end A228114.P4336686402017007093

/-! ## A228114.P14030910348003126656

`Δ[A122121(A005843(n))]-A228113(n+1)`
-/

namespace A228114.P14030910348003126656
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122121 (A005843 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A228113 (n + 1)

end

end A228114.P14030910348003126656

/-! ## A228114.P15765005101265934663

`A228065(n+1)+A228066(n+1)-A228113(n+1)`
-/

namespace A228114.P15765005101265934663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228065 (n + 1) + (A228066 (n + 1) - A228113 (n + 1))

end

end A228114.P15765005101265934663

/-!
# A228115: First differences of A227693.

The programs for A228115, there is no canonical definition to state claims against.
-/

/-! ## A228115.P5671858748321203096

`Δ[A006880(n)]-A228116(n+1)`
-/

namespace A228115.P5671858748321203096
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006880 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A228116 (n + 1)

end

end A228115.P5671858748321203096

/-! ## A228115.P2980768479754029645

`A006879(1+n)-A228116(n+1)`
-/

namespace A228115.P2980768479754029645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006879 (1 + n) - A228116 (n + 1)

end

end A228115.P2980768479754029645

/-! ## A228115.P4014255001892374016

`A006880(n+1)-(A228116(n+1)+A006880(n))`
-/

namespace A228115.P4014255001892374016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006880 (n + 1) - (A228116 (n + 1) + A006880 n)

end

end A228115.P4014255001892374016

/-! ## A228115.P18121048058036624285

`A228067(n+1)+A228068(n+1)-A228116(n+1)`
-/

namespace A228115.P18121048058036624285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228067 (n + 1) + (A228068 (n + 1) - A228116 (n + 1))

end

end A228115.P18121048058036624285

/-! ## A228115.P17425830597692282231

`A228111(n+1)+A228112(n+1)-A228116(n+1)`
-/

namespace A228115.P17425830597692282231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228111 (n + 1) + (A228112 (n + 1) - A228116 (n + 1))

end

end A228115.P17425830597692282231

/-!
# A228116: a(n) = A006879(n) - A228115(n).

The programs for A228116, there is no canonical definition to state claims against.
-/

/-! ## A228116.P249413632836340248

`A006879(n+1)-A228115(n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A228116.P249413632836340248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006879 (n + 1) - A228115 (n + 1)

end

end A228116.P249413632836340248

/-! ## A228116.P12667653159639443649

`Δ[A006880(n)]-A228115(n+1)`
-/

namespace A228116.P12667653159639443649
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006880 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A228115 (n + 1)

end

end A228116.P12667653159639443649

/-! ## A228116.P13845368986455578063

`A006880(n+1)-(A228115(n+1)+A006880(n))`
-/

namespace A228116.P13845368986455578063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006880 (n + 1) - (A228115 (n + 1) + A006880 n)

end

end A228116.P13845368986455578063

/-! ## A228116.P14222193860872277509

`A228111(n+1)+A228112(n+1)-A228115(n+1)`
-/

namespace A228116.P14222193860872277509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228111 (n + 1) + (A228112 (n + 1) - A228115 (n + 1))

end

end A228116.P14222193860872277509

/-! ## A228116.P16400697112526710037

`A228113(n+1)+A228114(n+1)-A228115(n+1)`
-/

namespace A228116.P16400697112526710037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228113 (n + 1) + (A228114 (n + 1) - A228115 (n + 1))

end

end A228116.P16400697112526710037

/-!
# A228117: Number of partitions of n that have hookset {1,2,...,k} for some k.

The programs for A228117, there is no canonical definition to state claims against.
-/

/-! ## A228117.P16049372067417042627

`A034968(A306844(n+1)+A228904(n))`
-/

namespace A228117.P16049372067417042627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034968 (A306844 (n + 1) + A228904 n).toNat

end

end A228117.P16049372067417042627

/-!
# A228118: Numbers consisting of only odd digits such that no permutation of its digits yields a semiprime.

The programs for A228118, there is no canonical definition to state claims against.
-/

/-! ## A228118.P10269537635240539874

`A007500(n+1)-A135767(A048736(n+3))`
-/

namespace A228118.P10269537635240539874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007500 (n + 1) - A135767 (A048736 (n + 3)).toNat

end

end A228118.P10269537635240539874

/-! ## A228118.P6593310407354554502

`A078701(A007500(n+1)²)`
-/

namespace A228118.P6593310407354554502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078701 (A007500 (n + 1) ^ 2).toNat

end

end A228118.P6593310407354554502

/-! ## A228118.P14609048799037756832

`A109814(A003459(n+1)²)`
-/

namespace A228118.P14609048799037756832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109814 (A003459 (n + 1) ^ 2).toNat

end

end A228118.P14609048799037756832

/-! ## A228118.P11742881612529399485

`A124219(A007500(n+1))`
-/

namespace A228118.P11742881612529399485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124219 (A007500 (n + 1)).toNat

end

end A228118.P11742881612529399485

/-! ## A228118.P10581882699396340979

`A155457(A061461(n+1))`
-/

namespace A228118.P10581882699396340979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155457 (A061461 (n + 1)).toNat

end

end A228118.P10581882699396340979

/-!
# A228119: Numbers n such that n * (product of digits of n) + 1 is prime.

The programs for A228119, there is no canonical definition to state claims against.
-/

/-! ## A228119.P5794353913986367637

`eq[1, A001222(A098736(n)+1)]`
-/

namespace A228119.P5794353913986367637
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A098736 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A228119.P5794353913986367637

/-! ## A228119.P8021689115235926652

`eq[1, A001222(n*A007954(n)+1)]`
-/

namespace A228119.P8021689115235926652
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 ((n : ℤ) * A007954 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A228119.P8021689115235926652

/-! ## A228119.P3679478224070525795

`eq[1, A010051(n*A007954(n)+1)]`
-/

namespace A228119.P3679478224070525795
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 ((n : ℤ) * A007954 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A228119.P3679478224070525795

/-! ## A228119.P14322518396191840155

`eq[2, A000005(n*A007954(n)+1)]`
-/

namespace A228119.P14322518396191840155
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 ((n : ℤ) * A007954 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A228119.P14322518396191840155

/-! ## A228119.P1758712370090135846

`eq[A000010(A098736(n)+1), A098736(n)]`
-/

namespace A228119.P1758712370090135846
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (A098736 n + 1).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098736 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A228119.P1758712370090135846

/-! ## A228119.P16549963627169002145

`eq[0, A072480(A098736(n)+1)]`
-/

namespace A228119.P16549963627169002145
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072480 (A098736 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A228119.P16549963627169002145

/-! ## A228119.P8989860118245115441

`eq[1, A095112(n*A007954(n)+1)]`
-/

namespace A228119.P8989860118245115441
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095112 ((n : ℤ) * A007954 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A228119.P8989860118245115441

/-! ## A228119.P15105413490378677895

`eq[1, A340070(n*A007954(n)+1)]`
-/

namespace A228119.P15105413490378677895
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340070 ((n : ℤ) * A007954 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A228119.P15105413490378677895

/-!
# A228120: a(n) = (1^2 + 1)*(2^2 + 1)*(3^2 + 1)*...*(((prime(n) - 1)/2)^2 + 1).

The programs for A228120, there is no canonical definition to state claims against.
-/

/-! ## A228120.P12192947438625947204

`A101686((p?[2*n+1]+3)/2-2)`
-/

namespace A228120.P12192947438625947204
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101686 (SequenceMachineLib.roundAway ((f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) + 3 : ℚ) / 2 - 2)).toNat

end

end A228120.P12192947438625947204

/-!
# A228121: Numbers n such that 3n - 4 is prime.

The programs for A228121, the canonical program `A228121.P1458711502036451659` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A228121 has offset 1).

The definition of A228121 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A228121.P1458711502036451659

`A024893(n+1)+2`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A228121

/-- `A024893(n+1)+2` -/
def P1458711502036451659.Spec : Prop :=
  ∀ n, P1458711502036451659.a n = A228121 (n + 1)

theorem P1458711502036451659.correct : P1458711502036451659.Spec := by
  intro n
  simp only [A228121, Nat.add_sub_cancel]

end A228121

/-! ## A228121.P12532466016855102576

`(p?[3*n-1]+4)/3`
-/

namespace A228121.P12532466016855102576
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * n : ℤ) - 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + 4 : ℚ) / 3

end

end A228121.P12532466016855102576

namespace A228121

/-- `(p?[3*n-1]+4)/3` -/
def P12532466016855102576.Spec : Prop :=
  ∀ n, P12532466016855102576.a n = (A228121 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12532466016855102576.correct : P12532466016855102576.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A228121] [A228121.P12532466016855102576.f1, A228121.P12532466016855102576.a, A228121.P1458711502036451659.a] [A024893, A024893.P13828910964466952161.a, A003627, A003627.P15428665616045919031.f1, A003627.P15428665616045919031.a]

end A228121

/-! ## A228121.P15516472215169150548

`A087370(n+1)+1`
-/

namespace A228121.P15516472215169150548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087370 (n + 1) + 1

end

end A228121.P15516472215169150548

namespace A228121

/-- `A087370(n+1)+1` -/
def P15516472215169150548.Spec : Prop :=
  ∀ n, P15516472215169150548.a n = A228121 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15516472215169150548.correct : P15516472215169150548.Spec := by
  intro n
  simp only [A228121, Nat.add_sub_cancel, A228121.P15516472215169150548.a, A228121.P1458711502036451659.a, A024893, A024893.P13828910964466952161.a, A087370, A087370.P13081478273326354661.a, A003627, A003627.P15428665616045919031.f1, A003627.P15428665616045919031.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A228121

/-! ## A228121.P13746324371698782585

`A088879(n+1)+3`
-/

namespace A228121.P13746324371698782585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088879 (n + 1) + 3

end

end A228121.P13746324371698782585

namespace A228121

/-- `A088879(n+1)+3` -/
def P13746324371698782585.Spec : Prop :=
  ∀ n, P13746324371698782585.a n = A228121 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13746324371698782585.correct : P13746324371698782585.Spec := by
  intro n
  simp only [A228121, Nat.add_sub_cancel, A228121.P13746324371698782585.a, A228121.P1458711502036451659.a, A024893, A024893.P13828910964466952161.a, A088879, A088879.P17861856931991418043.a, A003627, A003627.P15428665616045919031.f1, A003627.P15428665616045919031.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A228121

/-! ## A228121.P4764143569614978605

`(A034934(n+1)+3)/2`
-/

namespace A228121.P4764143569614978605
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A034934 (n + 1) + 3 : ℚ) / 2

end

end A228121.P4764143569614978605

namespace A228121

/-- `(A034934(n+1)+3)/2` -/
def P4764143569614978605.Spec : Prop :=
  ∀ n, P4764143569614978605.a n = (A228121 (n + 1) : ℚ)

end A228121

/-! ## A228121.P17059944406210972311

`(A003627(n+1)+4)/3`
-/

namespace A228121.P17059944406210972311
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003627 (n + 1) + 4 : ℚ) / 3

end

end A228121.P17059944406210972311

namespace A228121

/-- `(A003627(n+1)+4)/3` -/
def P17059944406210972311.Spec : Prop :=
  ∀ n, P17059944406210972311.a n = (A228121 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17059944406210972311.correct : P17059944406210972311.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A228121] [A228121.P17059944406210972311.a, A228121.P1458711502036451659.a] [A003627, A003627.P15428665616045919031.f1, A003627.P15428665616045919031.a, A024893, A024893.P13828910964466952161.a]

end A228121

/-! ## A228121.P14434602430104944432

`A003627(n+1)+1-A034934(n+1)`
-/

namespace A228121.P14434602430104944432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003627 (n + 1) + (1 - A034934 (n + 1))

end

end A228121.P14434602430104944432

namespace A228121

/-- `A003627(n+1)+1-A034934(n+1)` -/
def P14434602430104944432.Spec : Prop :=
  ∀ n, P14434602430104944432.a n = A228121 (n + 1)

end A228121

/-! ## A228121.P5846267764272410657

`A144769(A091177(n+1))+2`
-/

namespace A228121.P5846267764272410657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144769 (A091177 (n + 1)).toNat + 2

end

end A228121.P5846267764272410657

namespace A228121

/-- `A144769(A091177(n+1))+2` -/
def P5846267764272410657.Spec : Prop :=
  ∀ n, P5846267764272410657.a n = A228121 (n + 1)

end A228121

/-! ## A228121.P11858686228893429977

`eq[1, A001222(3*n+2)]+2`
-/

namespace A228121.P11858686228893429977
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (3 * n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 2

end

end A228121.P11858686228893429977

namespace A228121

/-- `eq[1, A001222(3*n+2)]+2` -/
def P11858686228893429977.Spec : Prop :=
  ∀ n, (P11858686228893429977.a n : ℤ) = A228121 (n + 1)

end A228121

/-! ## A228121.P16365749565385916198

`eq[2, A000005(3*n+2)]+2`
-/

namespace A228121.P16365749565385916198
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (3 * n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 2

end

end A228121.P16365749565385916198

namespace A228121

/-- `eq[2, A000005(3*n+2)]+2` -/
def P16365749565385916198.Spec : Prop :=
  ∀ n, (P16365749565385916198.a n : ℤ) = A228121 (n + 1)

end A228121

/-! ## A228121.P15127781164159631726

`lt[n, A020639(3*n+2)]+2`
-/

namespace A228121.P15127781164159631726
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (3 * n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 2

end

end A228121.P15127781164159631726

namespace A228121

/-- `lt[n, A020639(3*n+2)]+2` -/
def P15127781164159631726.Spec : Prop :=
  ∀ n, (P15127781164159631726.a n : ℤ) = A228121 (n + 1)

end A228121

/-! ## A228121.P8806133019367350724

`record[A006530(3*n+2)-2*n]`
-/

namespace A228121.P8806133019367350724
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (3 * n + 2) - (2 * n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A228121.P8806133019367350724

namespace A228121

/-- `record[A006530(3*n+2)-2*n]` -/
def P8806133019367350724.Spec : Prop :=
  ∀ n, P8806133019367350724.a n = A228121 (n + 1)

end A228121

/-! ## A228121.P15247253284768481201

`(record[A000010(2*n+n+2)-n]+3)/2`
-/

namespace A228121.P15247253284768481201
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (2 * n + (n + 2)) - (n : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + 3 : ℚ) / 2

end

end A228121.P15247253284768481201

namespace A228121

/-- `(record[A000010(2*n+n+2)-n]+3)/2` -/
def P15247253284768481201.Spec : Prop :=
  ∀ n, P15247253284768481201.a n = (A228121 (n + 1) : ℚ)

end A228121

/-! ## A228121.P7686728738271131569

`A103391(A034934(n+1)+1)`
-/

namespace A228121.P7686728738271131569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103391 (A034934 (n + 1) + 1).toNat

end

end A228121.P7686728738271131569

namespace A228121

/-- `A103391(A034934(n+1)+1)` -/
def P7686728738271131569.Spec : Prop :=
  ∀ n, P7686728738271131569.a n = A228121 (n + 1)

end A228121

/-! ## A228121.P13227955798288295035

`eq[1, A337135(3*n+2)]+2`
-/

namespace A228121.P13227955798288295035
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337135 (3 * n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 2

end

end A228121.P13227955798288295035

namespace A228121

/-- `eq[1, A337135(3*n+2)]+2` -/
def P13227955798288295035.Spec : Prop :=
  ∀ n, (P13227955798288295035.a n : ℤ) = A228121 (n + 1)

end A228121

/-! ## A228121.P9931622817296963340

`eq[1, ∑{e}[a(n-1)-3, #]]` with `a(0)=4`
-/

namespace A228121.P9931622817296963340
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.rec [4] fun n f3 =>
  f3 (n - 1) - 3

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n).natAbs, Nat.factorization (f3 n).natAbs p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A228121.P9931622817296963340

namespace A228121

/-- `eq[1, ∑{e}[a(n-1)-3, #]]` -/
def P9931622817296963340.Spec : Prop :=
  ∀ n, (P9931622817296963340.a n : ℤ) = A228121 (n + 1)

end A228121

/-! ## A228121.P12805650403071912749

`record[∑{p}[3*n+2, #-2*n]]`
-/

namespace A228121.P12805650403071912749
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n + 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n), ((p : ℤ) - (2 * n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A228121.P12805650403071912749

namespace A228121

/-- `record[∑{p}[3*n+2, #-2*n]]` -/
def P12805650403071912749.Spec : Prop :=
  ∀ n, P12805650403071912749.a n = A228121 (n + 1)

end A228121

/-! ## A228121.P3977269008388081817

`record[(n+2)/∑{e}[3*n+2, #]]`
-/

namespace A228121.P3977269008388081817
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n + 2

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℚ) / ((∑ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p : ℕ) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A228121.P3977269008388081817

namespace A228121

/-- `record[(n+2)/∑{e}[3*n+2, #]]` -/
def P3977269008388081817.Spec : Prop :=
  ∀ n, P3977269008388081817.a n = (A228121 (n + 1) : ℚ)

end A228121

/-! ## A228121.P8932989433333688031

`eq[1, A231776(n+1)]+2`
-/

namespace A228121.P8932989433333688031
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231776 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 2

end

end A228121.P8932989433333688031

namespace A228121

/-- `eq[1, A231776(n+1)]+2` -/
def P8932989433333688031.Spec : Prop :=
  ∀ n, (P8932989433333688031.a n : ℤ) = A228121 (n + 1)

end A228121

/-! ## A228121.P6511217473881355386

`eq[1, A363514(n+1)]+2`
-/

namespace A228121.P6511217473881355386
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363514 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 2

end

end A228121.P6511217473881355386

namespace A228121

/-- `eq[1, A363514(n+1)]+2` -/
def P6511217473881355386.Spec : Prop :=
  ∀ n, (P6511217473881355386.a n : ℤ) = A228121 (n + 1)

end A228121

/-!
# A228123: Number of primes generated from Euler's polynomial x^2 + x + 41 from x = 1 to 10^n.

The programs for A228123, there is no canonical definition to state claims against.
-/

/-! ## A228123.P18378037632185150150

`A331876(n)-1`
-/

namespace A228123.P18378037632185150150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331876 n - 1

end

end A228123.P18378037632185150150

/-! ## A228123.P9614062400490772336

`A331890(A047996(n))+A331876(n)`
-/

namespace A228123.P9614062400490772336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331890 (A047996 n).toNat + A331876 n

end

end A228123.P9614062400490772336

/-! ## A228123.P9714125368265782433

`A346770(A036370(n))+A331876(n)`
-/

namespace A228123.P9714125368265782433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346770 (A036370 n).toNat + A331876 n

end

end A228123.P9714125368265782433

/-! ## A228123.P15412186063374186175

`A331890(A290759(n))+A331876(n)`
-/

namespace A228123.P15412186063374186175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331890 (A290759 n).toNat + A331876 n

end

end A228123.P15412186063374186175

/-!
# A228124: Number of blocks in a Steiner Quadruple System of order A047235(n+1).

The programs for A228124, the canonical program `A228124.P5854160033943678176` is in `Seq.B000.C037`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A228124 has offset 1).

The definition of A228124 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A228124.P5854160033943678176

`ogf((1+13x+13x^2+22x^3+4x^4+x^5)/(1-x-3x^2+3x^3+3x^4-3x^5-x^6+x^7))`

The canonical program, it is in `Seq.B000.C037`.
-/

namespace A228124

/-- `ogf((1+13x+13x^2+22x^3+4x^4+x^5)/(1-x-3x^2+3x^3+3x^4-3x^5-x^6+x^7))` -/
def P5854160033943678176.Spec : Prop :=
  ∀ n, P5854160033943678176.a n = A228124 (n + 1)

theorem P5854160033943678176.correct : P5854160033943678176.Spec := by
  intro n
  simp only [A228124, Nat.add_sub_cancel]

end A228124

/-! ## A228124.P17602552730383351617

`(n+1)*(1+3*(n+1))*(1+3*(-1)^(n+1)+6*(n+1))/16`
-/

namespace A228124.P17602552730383351617
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((n + 1) * (1 + 3 * (n + 1)) : ℤ) * (1 + 3 * (-1) ^ (n + 1) + (6 * (n + 1) : ℤ)) : ℚ) / 16

end

end A228124.P17602552730383351617

namespace A228124

/-- `(n+1)*(1+3*(n+1))*(1+3*(-1)^(n+1)+6*(n+1))/16` -/
def P17602552730383351617.Spec : Prop :=
  ∀ n, P17602552730383351617.a n = (A228124 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P17602552730383351617.correct : P17602552730383351617.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A228124, Nat.add_sub_cancel, A228124.P17602552730383351617.a, A228124.P5854160033943678176.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A228124

/-! ## A228124.P1375372020157655507

`∑[ceil(lcm(2, (n+1+Δ[n²])²)/4)]`
-/

namespace A228124.P1375372020157655507
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Int.lcm 2 (((n + 1 : ℤ) + ((f2 (n + 1) : ℤ) - (f2 n : ℤ))) ^ 2) : ℚ) / 4⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A228124.P1375372020157655507

namespace A228124

/-- `∑[ceil(lcm(2, (n+1+Δ[n²])²)/4)]` -/
def P1375372020157655507.Spec : Prop :=
  ∀ n, P1375372020157655507.a n = A228124 (n + 1)

end A228124

/-! ## A228124.P821457860357220804

`Δ[C(A238377(n), 2)]`
-/

namespace A228124.P821457860357220804
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A238377 n).toNat 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A228124.P821457860357220804

namespace A228124

/-- `Δ[C(A238377(n), 2)]` -/
def P821457860357220804.Spec : Prop :=
  ∀ n, P821457860357220804.a n = A228124 (n + 1)

end A228124

/-! ## A228124.P10234144230389080853

`A001082(n+2)*A032766(n+1)-A001318(n)`
-/

namespace A228124.P10234144230389080853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001082 (n + 2) * A032766 (n + 1) - A001318 n

end

end A228124.P10234144230389080853

namespace A228124

/-- `A001082(n+2)*A032766(n+1)-A001318(n)` -/
def P10234144230389080853.Spec : Prop :=
  ∀ n, P10234144230389080853.a n = A228124 (n + 1)

end A228124

/-! ## A228124.P15910818046181931541

`A000330(∑[1+n%2])`
-/

namespace A228124.P15910818046181931541
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n % 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000330 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A228124.P15910818046181931541

namespace A228124

/-- `A000330(∑[1+n%2])` -/
def P15910818046181931541.Spec : Prop :=
  ∀ n, P15910818046181931541.a n = A228124 (n + 1)

end A228124

/-! ## A228124.P10568197450841850216

`A164765(A007494(n)+1)`
-/

namespace A228124.P10568197450841850216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164765 (A007494 n + 1).toNat

end

end A228124.P10568197450841850216

namespace A228124

/-- `A164765(A007494(n)+1)` -/
def P10568197450841850216.Spec : Prop :=
  ∀ n, P10568197450841850216.a n = A228124 (n + 1)

end A228124

/-! ## A228124.P16803891770040133548

`∩[A164765(n+1), A000330(n)]`
-/

namespace A228124.P16803891770040133548
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164765 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000330 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A228124.P16803891770040133548

namespace A228124

/-- `∩[A164765(n+1), A000330(n)]` -/
def P16803891770040133548.Spec : Prop :=
  ∀ n, (P16803891770040133548.a n : ℤ) = A228124 (n + 1)

end A228124

/-! ## A228124.P5072134788098661285

`∑[A147685(3*n+2)]`
-/

namespace A228124.P5072134788098661285
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147685 (3 * n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A228124.P5072134788098661285

namespace A228124

/-- `∑[A147685(3*n+2)]` -/
def P5072134788098661285.Spec : Prop :=
  ∀ n, P5072134788098661285.a n = A228124 (n + 1)

end A228124

/-! ## A228124.P13277794370272898279

`A006918(A007310(n+1))`
-/

namespace A228124.P13277794370272898279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006918 (A007310 (n + 1)).toNat

end

end A228124.P13277794370272898279

namespace A228124

/-- `A006918(A007310(n+1))` -/
def P13277794370272898279.Spec : Prop :=
  ∀ n, P13277794370272898279.a n = A228124 (n + 1)

end A228124

/-! ## A228124.P1555017277468894332

`A001843(A047235(n+2))`
-/

namespace A228124.P1555017277468894332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001843 (A047235 (n + 2)).toNat

end

end A228124.P1555017277468894332

namespace A228124

/-- `A001843(A047235(n+2))` -/
def P1555017277468894332.Spec : Prop :=
  ∀ n, P1555017277468894332.a n = A228124 (n + 1)

end A228124

/-! ## A228124.P4019901328889642616

`A060422(A047241(n+2))`
-/

namespace A228124.P4019901328889642616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060422 (A047241 (n + 2)).toNat

end

end A228124.P4019901328889642616

namespace A228124

/-- `A060422(A047241(n+2))` -/
def P4019901328889642616.Spec : Prop :=
  ∀ n, P4019901328889642616.a n = A228124 (n + 1)

end A228124

/-! ## A228124.P7438997479902140836

`A363269(A047238(n+2))`
-/

namespace A228124.P7438997479902140836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363269 (A047238 (n + 2)).toNat

end

end A228124.P7438997479902140836

namespace A228124

/-- `A363269(A047238(n+2))` -/
def P7438997479902140836.Spec : Prop :=
  ∀ n, P7438997479902140836.a n = A228124 (n + 1)

end A228124

/-! ## A228124.P922134407588530064

`∩[A164765(n+1), A006918(n)]`
-/

namespace A228124.P922134407588530064
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164765 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006918 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A228124.P922134407588530064

namespace A228124

/-- `∩[A164765(n+1), A006918(n)]` -/
def P922134407588530064.Spec : Prop :=
  ∀ n, (P922134407588530064.a n : ℤ) = A228124 (n + 1)

end A228124

/-! ## A228124.P8902536278791727562

`∩[A036831(n+4), A000330(n)]`
-/

namespace A228124.P8902536278791727562
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036831 (n + 4)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000330 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A228124.P8902536278791727562

namespace A228124

/-- `∩[A036831(n+4), A000330(n)]` -/
def P8902536278791727562.Spec : Prop :=
  ∀ n, (P8902536278791727562.a n : ℤ) = A228124 (n + 1)

end A228124

/-! ## A228124.P17581684185120631672

`∩[A036831(n+4), A006918(n)]`
-/

namespace A228124.P17581684185120631672
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036831 (n + 4)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006918 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A228124.P17581684185120631672

namespace A228124

/-- `∩[A036831(n+4), A006918(n)]` -/
def P17581684185120631672.Spec : Prop :=
  ∀ n, (P17581684185120631672.a n : ℤ) = A228124 (n + 1)

end A228124

/-! ## A228124.P9895902290796700658

`∩[A164765(n+1), A215147(n+1)]`
-/

namespace A228124.P9895902290796700658
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164765 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215147 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A228124.P9895902290796700658

namespace A228124

/-- `∩[A164765(n+1), A215147(n+1)]` -/
def P9895902290796700658.Spec : Prop :=
  ∀ n, (P9895902290796700658.a n : ℤ) = A228124 (n + 1)

end A228124

/-! ## A228124.P11814149925643472688

`∩[A036831(n+4), A164765(n+1)]`
-/

namespace A228124.P11814149925643472688
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036831 (n + 4)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164765 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A228124.P11814149925643472688

namespace A228124

/-- `∩[A036831(n+4), A164765(n+1)]` -/
def P11814149925643472688.Spec : Prop :=
  ∀ n, (P11814149925643472688.a n : ℤ) = A228124 (n + 1)

end A228124

/-! ## A228124.P18279821517758568488

`A032801(A047270(n+2))`
-/

namespace A228124.P18279821517758568488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032801 (A047270 (n + 2)).toNat

end

end A228124.P18279821517758568488

namespace A228124

/-- `A032801(A047270(n+2))` -/
def P18279821517758568488.Spec : Prop :=
  ∀ n, P18279821517758568488.a n = A228124 (n + 1)

end A228124

/-! ## A228124.P15993447361074412902

`A208950(A060819(A123167(A001651(n+2))))`
-/

namespace A228124.P15993447361074412902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208950 (A060819 (A123167 (A001651 (n + 2)).toNat).toNat).toNat

end

end A228124.P15993447361074412902

namespace A228124

/-- `A208950(A060819(A123167(A001651(n+2))))` -/
def P15993447361074412902.Spec : Prop :=
  ∀ n, P15993447361074412902.a n = A228124 (n + 1)

end A228124

/-!
# A228125: Triangle read by rows: T(n,k) = number of semistandard Young tableaux with sum of entries equal to n and shape of tableau a partition of k.

The programs for A228125, there is no canonical definition to state claims against.
-/

/-! ## A228125.P2957539080818776598

`A228128(1+n)+T(n-1,k)` with `a(0)=1`
-/

namespace A228125.P2957539080818776598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A228128 (1 + n) + SequenceMachineLib.triUp a n

end

end A228125.P2957539080818776598

/-! ## A228125.P6997681839815228930

`A117707(A318795(n+1)+A122083(n))`
-/

namespace A228125.P6997681839815228930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117707 (A318795 (n + 1) + A122083 n).toNat

end

end A228125.P6997681839815228930

/-! ## A228125.P1181222348673356068

`ceil(A124460(n)/A127568(n))`
-/

namespace A228125.P1181222348673356068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A124460 n : ℚ) / (A127568 n : ℚ)⌉

end

end A228125.P1181222348673356068

/-! ## A228125.P2974603055868543890

`A007318(n)-A287272(A123125(n))`
-/

namespace A228125.P2974603055868543890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n - A287272 (A123125 n).toNat

end

end A228125.P2974603055868543890

/-! ## A228125.P4570435625705124110

`A034932(n)-A287272(A123125(n))`
-/

namespace A228125.P4570435625705124110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034932 n - A287272 (A123125 n).toNat

end

end A228125.P4570435625705124110

/-!
# A228126: Sum of prime divisors of n (with repetition) is one less than the sum of prime divisors (with repetition) of n+1.

The programs for A228126, there is no canonical definition to state claims against.
-/

/-! ## A228126.P11768256615423652629

`eq[A036288(n+1), A107463(2*n)]`
-/

namespace A228126.P11768256615423652629
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036288 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107463 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A228126.P11768256615423652629

/-! ## A228126.P14889942927508327437

`eq[A001414(n+1)+2, A036288(n+2)]+1`
-/

namespace A228126.P14889942927508327437
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001414 (n + 1) + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036288 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A228126.P14889942927508327437

/-! ## A228126.P2821542195360311264

`eq[A107463(2*n)+1, A001414(n+1)+2]`
-/

namespace A228126.P2821542195360311264
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107463 (2 * n) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001414 (n + 1) + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A228126.P2821542195360311264

/-! ## A228126.P10498350811238357554

`eq[A001414(A004277(n)), A036288(n+1)]`
-/

namespace A228126.P10498350811238357554
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001414 (A004277 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036288 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A228126.P10498350811238357554

/-! ## A228126.P941957570554266480

`eq[A001414(n+1), A036288(A028310(n))]`
-/

namespace A228126.P941957570554266480
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001414 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036288 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A228126.P941957570554266480

/-!
# A228128: T(n,m) = semistandard Young tableau families, headed by a father SSYT with shape a partition of k, containing daughter SSYT of shape equal to once-trimmed father's shape, so that union of families equals all SSYT with sum of entries n.

The programs for A228128, there is no canonical definition to state claims against.
-/

/-! ## A228128.P15972406657993846799

`∑{d}[A374995(A321615(n)), A080570(#)]`
-/

namespace A228128.P15972406657993846799
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374995 (A321615 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A080570 d

end

end A228128.P15972406657993846799

/-! ## A228128.P15416515236317436043

`A103921(A267546(n+2))`
-/

namespace A228128.P15416515236317436043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103921 (A267546 (n + 2)).toNat

end

end A228128.P15416515236317436043

/-! ## A228128.P11638784753706824942

`A178691(A209127(n+2))`
-/

namespace A228128.P11638784753706824942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178691 (A209127 (n + 2)).toNat

end

end A228128.P11638784753706824942

/-!
# A228129: a(n) = number of semistandard Young tableau families, headed by a father SSYT, containing daughter SSYT of shape equal to once-trimmed father's shape, so that union of families equals all SSYT with sum of entries n.

The programs for A228129, there is no canonical definition to state claims against.
-/

/-! ## A228129.P16701980295665987852

`Δ[A003293(n)%(2^n)]`
-/

namespace A228129.P16701980295665987852
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A003293 n) (2 ^ n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A228129.P16701980295665987852

/-! ## A228129.P10889248853482947531

`A000007(n)+Δ[A003293(n)]`
-/

namespace A228129.P10889248853482947531
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003293 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + (f1 (n + 1) - f1 n)

end

end A228129.P10889248853482947531

/-! ## A228129.P5417349696077721504

`Δ[A040000(n)+A003293(n)]`
-/

namespace A228129.P5417349696077721504
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n + A003293 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A228129.P5417349696077721504

/-! ## A228129.P16484604413464900445

`Δ[A057427(n)+A003293(n)]`
-/

namespace A228129.P16484604413464900445
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n + A003293 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A228129.P16484604413464900445

/-! ## A228129.P5796626100965634546

`A112316(n)+Δ[A003293(n)]`
-/

namespace A228129.P5796626100965634546
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003293 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112316 n + (f1 (n + 1) - f1 n)

end

end A228129.P5796626100965634546

/-!
# A228132: First differences of A014311.

The programs for A228132, the canonical program `A228132.P11400734412963309349` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A228132 has offset 1).

The definition of A228132 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A228132.P11400734412963309349

`Δ[A014311(1+n)]`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A228132

/-- `Δ[A014311(1+n)]` -/
def P11400734412963309349.Spec : Prop :=
  ∀ n, P11400734412963309349.a n = A228132 (n + 1)

theorem P11400734412963309349.correct : P11400734412963309349.Spec := by
  intro n
  simp only [A228132, Nat.add_sub_cancel]

end A228132

/-! ## A228132.P14350142419088976463

`A014311(n+2)-A014311(n+1)`
-/

namespace A228132.P14350142419088976463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014311 (n + 2) - A014311 (n + 1)

end

end A228132.P14350142419088976463

namespace A228132

/-- `A014311(n+2)-A014311(n+1)` -/
def P14350142419088976463.Spec : Prop :=
  ∀ n, P14350142419088976463.a n = A228132 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P14350142419088976463.correct : P14350142419088976463.Spec := by
  intro n
  simp only [A228132, Nat.add_sub_cancel, A228132.P14350142419088976463.a, A228132.P11400734412963309349.f1, A228132.P11400734412963309349.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A228132

/-! ## A228132.P4599647071782138645

`A014311(A000027(n+2))%A014311(n+1)`
-/

namespace A228132.P4599647071782138645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A014311 (A000027 (n + 2)).toNat) (A014311 (n + 1))

end

end A228132.P4599647071782138645

namespace A228132

/-- `A014311(A000027(n+2))%A014311(n+1)` -/
def P4599647071782138645.Spec : Prop :=
  ∀ n, P4599647071782138645.a n = A228132 (n + 1)

end A228132

/-! ## A228132.P10433137084225948796

`Δ[record[A014311(A286558(n))]]`
-/

namespace A228132.P10433137084225948796
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014311 (A286558 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A228132.P10433137084225948796

namespace A228132

/-- `Δ[record[A014311(A286558(n))]]` -/
def P10433137084225948796.Spec : Prop :=
  ∀ n, P10433137084225948796.a n = A228132 (n + 1)

end A228132

/-! ## A228132.P587927910796331512

`Δ[record[A014311(A286554(n))]]`
-/

namespace A228132.P587927910796331512
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014311 (A286554 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A228132.P587927910796331512

namespace A228132

/-- `Δ[record[A014311(A286554(n))]]` -/
def P587927910796331512.Spec : Prop :=
  ∀ n, P587927910796331512.a n = A228132 (n + 1)

end A228132

/-! ## A228132.P29811396217508385

`Δ[A048679(A179243(n+1))]`
-/

namespace A228132.P29811396217508385
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048679 (A179243 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A228132.P29811396217508385

namespace A228132

/-- `Δ[A048679(A179243(n+1))]` -/
def P29811396217508385.Spec : Prop :=
  ∀ n, P29811396217508385.a n = A228132 (n + 1)

end A228132

/-! ## A228132.P16757662012015560879

`Δ[eq[8, A001316(n)]]`
-/

namespace A228132.P16757662012015560879
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001316 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A228132.P16757662012015560879

namespace A228132

/-- `Δ[eq[8, A001316(n)]]` -/
def P16757662012015560879.Spec : Prop :=
  ∀ n, P16757662012015560879.a n = A228132 (n + 1)

end A228132

/-! ## A228132.P13664883847935778458

`Δ[eq[3, 2*n-A005187(n)]]`
-/

namespace A228132.P13664883847935778458
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) - A005187 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A228132.P13664883847935778458

namespace A228132

/-- `Δ[eq[3, 2*n-A005187(n)]]` -/
def P13664883847935778458.Spec : Prop :=
  ∀ n, P13664883847935778458.a n = A228132 (n + 1)

end A228132

/-! ## A228132.P10258022985554169044

`Δ[A057168(a(n-1))]` with `a(0)=7`
-/

namespace A228132.P10258022985554169044
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [7] fun n f1 =>
  A057168 (f1 (n - 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A228132.P10258022985554169044

namespace A228132

/-- `Δ[A057168(a(n-1))]` -/
def P10258022985554169044.Spec : Prop :=
  ∀ n, P10258022985554169044.a n = A228132 (n + 1)

end A228132

/-! ## A228132.P13663779888556271034

`A171942(A014311(n+1)+1)`
-/

namespace A228132.P13663779888556271034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171942 (A014311 (n + 1) + 1).toNat

end

end A228132.P13663779888556271034

namespace A228132

/-- `A171942(A014311(n+1)+1)` -/
def P13663779888556271034.Spec : Prop :=
  ∀ n, P13663779888556271034.a n = A228132 (n + 1)

end A228132

/-! ## A228132.P11828736966643204690

`Δ[eq[3, A000120(n)]]`
-/

namespace A228132.P11828736966643204690
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A228132.P11828736966643204690

namespace A228132

/-- `Δ[eq[3, A000120(n)]]` -/
def P11828736966643204690.Spec : Prop :=
  ∀ n, P11828736966643204690.a n = A228132 (n + 1)

end A228132

/-! ## A228132.P12559826290503730995

`Δ[eq[2, A243036(n+1)-2]]`
-/

namespace A228132.P12559826290503730995
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243036 (n + 1) - 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A228132.P12559826290503730995

namespace A228132

/-- `Δ[eq[2, A243036(n+1)-2]]` -/
def P12559826290503730995.Spec : Prop :=
  ∀ n, P12559826290503730995.a n = A228132 (n + 1)

end A228132

/-! ## A228132.P13185625091615016893

`Δ[eq[3, A160385(n)+A160383(n)]]`
-/

namespace A228132.P13185625091615016893
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160385 n + A160383 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A228132.P13185625091615016893

namespace A228132

/-- `Δ[eq[3, A160385(n)+A160383(n)]]` -/
def P13185625091615016893.Spec : Prop :=
  ∀ n, P13185625091615016893.a n = A228132 (n + 1)

end A228132

/-! ## A228132.P3155392183689394637

`Δ[A341910(A043570(n+1))]`
-/

namespace A228132.P3155392183689394637
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341910 (A043570 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A228132.P3155392183689394637

namespace A228132

/-- `Δ[A341910(A043570(n+1))]` -/
def P3155392183689394637.Spec : Prop :=
  ∀ n, P3155392183689394637.a n = A228132 (n + 1)

end A228132

/-! ## A228132.P11958489885756719464

`Δ[eq[3, A005811(A341916(n))]]`
-/

namespace A228132.P11958489885756719464
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005811 (A341916 n).toNat

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A228132.P11958489885756719464

namespace A228132

/-- `Δ[eq[3, A005811(A341916(n))]]` -/
def P11958489885756719464.Spec : Prop :=
  ∀ n, P11958489885756719464.a n = A228132 (n + 1)

end A228132

/-! ## A228132.P10485401331232683475

`Δ[eq[3, A001222(A278222(n))]]`
-/

namespace A228132.P10485401331232683475
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A278222 n).toNat

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A228132.P10485401331232683475

namespace A228132

/-- `Δ[eq[3, A001222(A278222(n))]]` -/
def P10485401331232683475.Spec : Prop :=
  ∀ n, P10485401331232683475.a n = A228132 (n + 1)

end A228132

/-! ## A228132.P12714767587429563490

`Δ[A087808(A173589(n+1))]`
-/

namespace A228132.P12714767587429563490
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087808 (A173589 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A228132.P12714767587429563490

namespace A228132

/-- `Δ[A087808(A173589(n+1))]` -/
def P12714767587429563490.Spec : Prop :=
  ∀ n, P12714767587429563490.a n = A228132 (n + 1)

end A228132

/-! ## A228132.P10068630443869374625

`Δ[A067576(A167614(n+1))]`
-/

namespace A228132.P10068630443869374625
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067576 (A167614 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A228132.P10068630443869374625

namespace A228132

/-- `Δ[A067576(A167614(n+1))]` -/
def P10068630443869374625.Spec : Prop :=
  ∀ n, P10068630443869374625.a n = A228132 (n + 1)

end A228132

/-! ## A228132.P9205708811604390437

`Δ[A066884(A034856(n+2))]`
-/

namespace A228132.P9205708811604390437
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066884 (A034856 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A228132.P9205708811604390437

namespace A228132

/-- `Δ[A066884(A034856(n+2))]` -/
def P9205708811604390437.Spec : Prop :=
  ∀ n, P9205708811604390437.a n = A228132 (n + 1)

end A228132

/-! ## A228132.P3039415013610336607

`Δ[A325985(A226636(n+1))]`
-/

namespace A228132.P3039415013610336607
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325985 (A226636 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A228132.P3039415013610336607

namespace A228132

/-- `Δ[A325985(A226636(n+1))]` -/
def P3039415013610336607.Spec : Prop :=
  ∀ n, P3039415013610336607.a n = A228132 (n + 1)

end A228132

/-!
# A228136: Numbers that give records of A100678.

The programs for A228136, there is no canonical definition to state claims against.
-/

/-! ## A228136.P12124670218720963265

`A061358(A124805(n+1))`
-/

namespace A228136.P12124670218720963265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061358 (A124805 (n + 1)).toNat

end

end A228136.P12124670218720963265

/-! ## A228136.P17581567014853657580

`A092829(A076478(n)+2^n)`
-/

namespace A228136.P17581567014853657580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092829 (A076478 n + (2 ^ n : ℤ)).toNat

end

end A228136.P17581567014853657580

/-! ## A228136.P3381481608058176829

`∩[A131396(n+1), A287636(n+1)]`
-/

namespace A228136.P3381481608058176829
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131396 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287636 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A228136.P3381481608058176829

/-!
# A228137: Numbers that are congruent to {1, 4} mod 12.

The programs for A228137, the canonical program `A228137.P6373566349085021603` is in `Seq.B000.C037`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A228137 has offset 1).

The definition of A228137 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A228137.anchor (n : ℕ) (hn : 1 ≤ n) : A228137 n = (Nat.nth (fun k => k % 12 ∈ ({1, 4} : Finset ℕ)) (n - 1) : ℤ)` in `Proof.A228.A228137`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A228137.P18067903277029132726

`ogf((1+3x+8x^2)/(1-x-x^2+x^3))`
-/

namespace A228137.P18067903277029132726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3, 8] [1, -1, -1, 1] n

end

end A228137.P18067903277029132726

namespace A228137

/-- `ogf((1+3x+8x^2)/(1-x-x^2+x^3))` -/
def P18067903277029132726.Spec : Prop :=
  ∀ n, P18067903277029132726.a n = A228137 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P18067903277029132726.correct : P18067903277029132726.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A228137, Nat.add_sub_cancel, A228137.P18067903277029132726.a, A228137.P6373566349085021603.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A228137

/-! ## A228137.P6373566349085021603

`a(n-1)+a(n-2)-a(n-3)` with `a(0)=1, a(1)=4, a(2)=13`

The canonical program, it is in `Seq.B000.C037`.
-/

namespace A228137

/-- `a(n-1)+a(n-2)-a(n-3)` -/
def P6373566349085021603.Spec : Prop :=
  ∀ n, P6373566349085021603.a n = A228137 (n + 1)

theorem P6373566349085021603.correct : P6373566349085021603.Spec := by
  intro n
  simp only [A228137, Nat.add_sub_cancel]

end A228137

/-! ## A228137.P1953233784239812288

`12+a(n-2)` with `a(0)=1, a(1)=4`
-/

namespace A228137.P1953233784239812288
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 4] fun n a =>
  12 + a (n - 2)

end

end A228137.P1953233784239812288

namespace A228137

/-- `12+a(n-2)` -/
def P1953233784239812288.Spec : Prop :=
  ∀ n, (P1953233784239812288.a n : ℤ) = A228137 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P1953233784239812288.correct : P1953233784239812288.Spec := by
  sequence_tactic Tactics.keepers_merged [A228137] [A228137.P1953233784239812288.a, A228137.P6373566349085021603.a] []

end A228137

/-! ## A228137.P17530721718674725635

`∑[3^gcd(2, n)]-8`
-/

namespace A228137.P17530721718674725635
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ Nat.gcd 2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 8

end

end A228137.P17530721718674725635

namespace A228137

/-- `∑[3^gcd(2, n)]-8` -/
def P17530721718674725635.Spec : Prop :=
  ∀ n, P17530721718674725635.a n = A228137 (n + 1)

end A228137

/-! ## A228137.P10035295288580132154

`1+3*comp[or(2, n)]`
-/

namespace A228137.P10035295288580132154
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 2 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + 3 * SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A228137.P10035295288580132154

namespace A228137

/-- `1+3*comp[or(2, n)]` -/
def P10035295288580132154.Spec : Prop :=
  ∀ n, (P10035295288580132154.a n : ℤ) = A228137 (n + 1)

end A228137

/-! ## A228137.P16226173905967358172

`record[3*or(2, n)-5]`
-/

namespace A228137.P16226173905967358172
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * Nat.lor 2 n : ℤ) - 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A228137.P16226173905967358172

namespace A228137

/-- `record[3*or(2, n)-5]` -/
def P16226173905967358172.Spec : Prop :=
  ∀ n, P16226173905967358172.a n = A228137 (n + 1)

end A228137

/-! ## A228137.P15587136492481440970

`record[3*xor(2, n)-5]`
-/

namespace A228137.P15587136492481440970
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * Nat.xor 2 n : ℤ) - 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A228137.P15587136492481440970

namespace A228137

/-- `record[3*xor(2, n)-5]` -/
def P15587136492481440970.Spec : Prop :=
  ∀ n, P15587136492481440970.a n = A228137 (n + 1)

end A228137

/-! ## A228137.P13251746516177271067

`∑[∏{d}[n, 3-2%#]]`
-/

namespace A228137.P13251746516177271067
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f2 n), (3 - ((2 % d : ℕ) : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A228137.P13251746516177271067

namespace A228137

/-- `∑[∏{d}[n, 3-2%#]]` -/
def P13251746516177271067.Spec : Prop :=
  ∀ n, P13251746516177271067.a n = A228137 (n + 1)

end A228137

/-! ## A228137.P15157701013587898033

`∑[∏{d}[n, C(3, C(2, #))]]`
-/

namespace A228137.P15157701013587898033
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f2 n), Nat.choose 3 (Nat.choose 2 d)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A228137.P15157701013587898033

namespace A228137

/-- `∑[∏{d}[n, C(3, C(2, #))]]` -/
def P15157701013587898033.Spec : Prop :=
  ∀ n, (P15157701013587898033.a n : ℤ) = A228137 (n + 1)

end A228137

/-! ## A228137.P8571115578185581192

`∑[12-a(n-1)]` with `a(0)=1, a(1)=3`
-/

namespace A228137.P8571115578185581192
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n f1 =>
  12 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A228137.P8571115578185581192

namespace A228137

/-- `∑[12-a(n-1)]` -/
def P8571115578185581192.Spec : Prop :=
  ∀ n, P8571115578185581192.a n = A228137 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P8571115578185581192.correct : P8571115578185581192.Spec := by
  sequence_tactic Tactics.keepers_merged [A228137] [A228137.P8571115578185581192.f1, A228137.P8571115578185581192.a, A228137.P6373566349085021603.a] []

end A228137

/-! ## A228137.P17014793821012489540

`3*(or(1, n)+n)-2`
-/

namespace A228137.P17014793821012489540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * (Nat.lor 1 n + n) : ℤ) - 2

end

end A228137.P17014793821012489540

namespace A228137

/-- `3*(or(1, n)+n)-2` -/
def P17014793821012489540.Spec : Prop :=
  ∀ n, P17014793821012489540.a n = A228137 (n + 1)

end A228137

/-! ## A228137.P6647583650274693604

`xor(6*n, and(1, n)+1)`
-/

namespace A228137.P6647583650274693604
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (6 * n) (Nat.land 1 n + 1)

end

end A228137.P6647583650274693604

namespace A228137

/-- `xor(6*n, and(1, n)+1)` -/
def P6647583650274693604.Spec : Prop :=
  ∀ n, (P6647583650274693604.a n : ℤ) = A228137 (n + 1)

end A228137

/-! ## A228137.P15907537350239000727

`3*lt[n, or(2, n)]+1`
-/

namespace A228137.P15907537350239000727
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 2 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A228137.P15907537350239000727

namespace A228137

/-- `3*lt[n, or(2, n)]+1` -/
def P15907537350239000727.Spec : Prop :=
  ∀ n, (P15907537350239000727.a n : ℤ) = A228137 (n + 1)

end A228137

/-! ## A228137.P17960353180160363688

`∑[∑[ogf((1+3x+8x^2)/(1+x))]]`
-/

namespace A228137.P17960353180160363688
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3, 8] [1, 1] n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A228137.P17960353180160363688

namespace A228137

/-- `∑[∑[ogf((1+3x+8x^2)/(1+x))]]` -/
def P17960353180160363688.Spec : Prop :=
  ∀ n, P17960353180160363688.a n = A228137 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P17960353180160363688.correct : P17960353180160363688.Spec := by
  sequence_tactic Tactics.keepers_merged [A228137] [A228137.P17960353180160363688.f2, A228137.P17960353180160363688.f1, A228137.P17960353180160363688.a, A228137.P6373566349085021603.a] []

end A228137

/-! ## A228137.P258467759327307582

`∑[3*a(∑[(-1)^n])]` with `a(0)=1`
-/

namespace A228137.P258467759327307582
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  3 * f1 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A228137.P258467759327307582

namespace A228137

/-- `∑[3*a(∑[(-1)^n])]` -/
def P258467759327307582.Spec : Prop :=
  ∀ n, (P258467759327307582.a n : ℤ) = A228137 (n + 1)

end A228137

/-! ## A228137.P10303691120172602845

`∑[3^((n-1)%2+1)]`
-/

namespace A228137.P10303691120172602845
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) ^ (Int.tmod ((n : ℤ) - 1) 2 + 1 : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A228137.P10303691120172602845

namespace A228137

/-- `∑[3^((n-1)%2+1)]` -/
def P10303691120172602845.Spec : Prop :=
  ∀ n, P10303691120172602845.a n = (A228137 (n + 1) : ℚ)

end A228137

/-! ## A228137.P6751159488774779355

`∑[3^(1-(1-n)%2)]`
-/

namespace A228137.P6751159488774779355
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) ^ (1 - Int.tmod (1 - (n : ℤ)) 2 : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A228137.P6751159488774779355

namespace A228137

/-- `∑[3^(1-(1-n)%2)]` -/
def P6751159488774779355.Spec : Prop :=
  ∀ n, P6751159488774779355.a n = (A228137 (n + 1) : ℚ)

end A228137

/-! ## A228137.P18117744135384238005

`record[3*and(n, n+2)+1]`
-/

namespace A228137.P18117744135384238005
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * Nat.land n (n + 2) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A228137.P18117744135384238005

namespace A228137

/-- `record[3*and(n, n+2)+1]` -/
def P18117744135384238005.Spec : Prop :=
  ∀ n, (P18117744135384238005.a n : ℤ) = A228137 (n + 1)

end A228137

/-! ## A228137.P6698394442346732981

`3*(2*n-n%2)+1`
-/

namespace A228137.P6698394442346732981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * ((2 * n : ℤ) - ((n % 2 : ℕ) : ℤ)) + 1

end

end A228137.P6698394442346732981

namespace A228137

/-- `3*(2*n-n%2)+1` -/
def P6698394442346732981.Spec : Prop :=
  ∀ n, P6698394442346732981.a n = A228137 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P6698394442346732981.correct : P6698394442346732981.Spec := by
  sequence_tactic Tactics.keepers_merged [A228137] [A228137.P6698394442346732981.a, A228137.P6373566349085021603.a] []

end A228137

/-! ## A228137.P295850152688517531

`3*(2*n-and(1, n))+1`
-/

namespace A228137.P295850152688517531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * ((2 * n : ℤ) - (Nat.land 1 n : ℤ)) + 1

end

end A228137.P295850152688517531

namespace A228137

/-- `3*(2*n-and(1, n))+1` -/
def P295850152688517531.Spec : Prop :=
  ∀ n, P295850152688517531.a n = A228137 (n + 1)

end A228137

/-!
# A228138: Number of blocks in a Steiner system S(2, 4, A228137(n+1)).

The programs for A228138, the canonical program `A228138.P16199367071746169246` is in `Seq.B000.C037`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A228138 has offset 1).

The definition of A228138 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A228138.P3103600515042085030

`ogf((4+9x-x^2+12x^3+3x^4-3x^5)/(1-x-2x^2+2x^3+x^4-x^5))`
-/

namespace A228138.P3103600515042085030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, 9, -1, 12, 3, -3] [1, -1, -2, 2, 1, -1] n

end

end A228138.P3103600515042085030

namespace A228138

/-- `ogf((4+9x-x^2+12x^3+3x^4-3x^5)/(1-x-2x^2+2x^3+x^4-x^5))` -/
def P3103600515042085030.Spec : Prop :=
  ∀ n, P3103600515042085030.a n = A228138 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P3103600515042085030.correct : P3103600515042085030.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A228138, Nat.add_sub_cancel, A228138.P3103600515042085030.a, A228138.P16199367071746169246.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A228138

/-! ## A228138.P16199367071746169246

`a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` with `a(0)=4, a(1)=13, a(2)=20, a(3)=50, a(4)=63, a(5)=111`

The canonical program, it is in `Seq.B000.C037`.
-/

namespace A228138

/-- `a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` -/
def P16199367071746169246.Spec : Prop :=
  ∀ n, P16199367071746169246.a n = A228138 (n + 1)

theorem P16199367071746169246.correct : P16199367071746169246.Spec := by
  intro n
  simp only [A228138, Nat.add_sub_cancel]

end A228138

/-! ## A228138.P1052032735043986313

`A184533(n+1)+A005449(A131055(n+1))`
-/

namespace A228138.P1052032735043986313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184533 (n + 1) + A005449 (A131055 (n + 1)).toNat

end

end A228138.P1052032735043986313

namespace A228138

/-- `A184533(n+1)+A005449(A131055(n+1))` -/
def P1052032735043986313.Spec : Prop :=
  ∀ n, P1052032735043986313.a n = A228138 (n + 1)

end A228138

/-! ## A228138.P14253451797450718764

`A184533(n+1)+A005449(Δ[A333574(n+1)])`
-/

namespace A228138.P14253451797450718764
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333574 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184533 (n + 1) + A005449 (f1 (n + 1) - f1 n).toNat

end

end A228138.P14253451797450718764

namespace A228138

/-- `A184533(n+1)+A005449(Δ[A333574(n+1)])` -/
def P14253451797450718764.Spec : Prop :=
  ∀ n, P14253451797450718764.a n = A228138 (n + 1)

end A228138

/-! ## A228138.P13801479295335517851

`A005449(A131055(n+1))+n²+A265284(n)+1`
-/

namespace A228138.P13801479295335517851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005449 (A131055 (n + 1)).toNat + ((n ^ 2 : ℤ) + (A265284 n + 1))

end

end A228138.P13801479295335517851

namespace A228138

/-- `A005449(A131055(n+1))+n²+A265284(n)+1` -/
def P13801479295335517851.Spec : Prop :=
  ∀ n, P13801479295335517851.a n = A228138 (n + 1)

end A228138

/-! ## A228138.P883506554617091371

`A005449(A131055(n+1))+A080476(n+1)+(n+1)²`
-/

namespace A228138.P883506554617091371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005449 (A131055 (n + 1)).toNat + (A080476 (n + 1) + ((n + 1) ^ 2 : ℤ))

end

end A228138.P883506554617091371

namespace A228138

/-- `A005449(A131055(n+1))+A080476(n+1)+(n+1)²` -/
def P883506554617091371.Spec : Prop :=
  ∀ n, P883506554617091371.a n = A228138 (n + 1)

end A228138

/-! ## A228138.P4036722633708514169

`A005449(A131055(n+1))+A265284(n)+A002522(n)`
-/

namespace A228138.P4036722633708514169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005449 (A131055 (n + 1)).toNat + (A265284 n + A002522 n)

end

end A228138.P4036722633708514169

namespace A228138

/-- `A005449(A131055(n+1))+A265284(n)+A002522(n)` -/
def P4036722633708514169.Spec : Prop :=
  ∀ n, P4036722633708514169.a n = A228138 (n + 1)

end A228138

/-! ## A228138.P9364966621269927498

`A005449(A131055(n+1))+A266221(n)+A245524(n+1)`
-/

namespace A228138.P9364966621269927498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005449 (A131055 (n + 1)).toNat + (A266221 n + A245524 (n + 1))

end

end A228138.P9364966621269927498

namespace A228138

/-- `A005449(A131055(n+1))+A266221(n)+A245524(n+1)` -/
def P9364966621269927498.Spec : Prop :=
  ∀ n, P9364966621269927498.a n = A228138 (n + 1)

end A228138

/-! ## A228138.P16810312148491272397

`∑[A008486(n)+A008486(A266220(n))]`
-/

namespace A228138.P16810312148491272397
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008486 n + A008486 (A266220 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A228138.P16810312148491272397

namespace A228138

/-- `∑[A008486(n)+A008486(A266220(n))]` -/
def P16810312148491272397.Spec : Prop :=
  ∀ n, P16810312148491272397.a n = A228138 (n + 1)

end A228138

/-! ## A228138.P5557839005430907024

`A266221(A131055(n+1)+n)+A245524(n+1)`
-/

namespace A228138.P5557839005430907024
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266221 (A131055 (n + 1) + (n : ℤ)).toNat + A245524 (n + 1)

end

end A228138.P5557839005430907024

namespace A228138

/-- `A266221(A131055(n+1)+n)+A245524(n+1)` -/
def P5557839005430907024.Spec : Prop :=
  ∀ n, P5557839005430907024.a n = A228138 (n + 1)

end A228138

/-! ## A228138.P6567047660668477367

`record[A254667(n+1)+A014682(A000124(n+2))]`
-/

namespace A228138.P6567047660668477367
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254667 (n + 1) + A014682 (A000124 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A228138.P6567047660668477367

namespace A228138

/-- `record[A254667(n+1)+A014682(A000124(n+2))]` -/
def P6567047660668477367.Spec : Prop :=
  ∀ n, P6567047660668477367.a n = A228138 (n + 1)

end A228138

/-! ## A228138.P12342903203056768437

`record[A319701(A268581(n)-A134869(n+1))]`
-/

namespace A228138.P12342903203056768437
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319701 (A268581 n - A134869 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A228138.P12342903203056768437

namespace A228138

/-- `record[A319701(A268581(n)-A134869(n+1))]` -/
def P12342903203056768437.Spec : Prop :=
  ∀ n, P12342903203056768437.a n = A228138 (n + 1)

end A228138

/-!
# A228139: Primes such that the product of their digits subtracted from the prime number is another prime.

The programs for A228139, the canonical program `A228139.P2229959096761443829` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A228139 has offset 1).

The definition of A228139 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A228139.P2229959096761443829

`∩[A038618(n+1), A229221(n+1)]`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A228139

/-- `∩[A038618(n+1), A229221(n+1)]` -/
def P2229959096761443829.Spec : Prop :=
  ∀ n, (P2229959096761443829.a n : ℤ) = A228139 (n + 1)

theorem P2229959096761443829.correct : P2229959096761443829.Spec := by
  intro n
  simp only [A228139, Nat.add_sub_cancel]

end A228139

/-! ## A228139.P1622632551936032979

`∩[p?[A125290(n+1)], A229221(n+1)]`
-/

namespace A228139.P1622632551936032979
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125290 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229221 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f3 j = (x : ℤ)) n

end

end A228139.P1622632551936032979

namespace A228139

/-- `∩[p?[A125290(n+1)], A229221(n+1)]` -/
def P1622632551936032979.Spec : Prop :=
  ∀ n, (P1622632551936032979.a n : ℤ) = A228139 (n + 1)

end A228139

/-! ## A228139.P1748649143989651370

`record[A004719(p?[A229221(n+1)])]`
-/

namespace A228139.P1748649143989651370
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229221 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004719 (f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A228139.P1748649143989651370

namespace A228139

/-- `record[A004719(p?[A229221(n+1)])]` -/
def P1748649143989651370.Spec : Prop :=
  ∀ n, P1748649143989651370.a n = A228139 (n + 1)

end A228139

/-! ## A228139.P797437075401628527

`record[A004719(A225319(n+1))]`
-/

namespace A228139.P797437075401628527
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004719 (A225319 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A228139.P797437075401628527

namespace A228139

/-- `record[A004719(A225319(n+1))]` -/
def P797437075401628527.Spec : Prop :=
  ∀ n, P797437075401628527.a n = A228139 (n + 1)

end A228139

/-! ## A228139.P4628100357365338234

`filter[A225319(n+1), A168046(#)]`
-/

namespace A228139.P4628100357365338234
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225319 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A168046 (f1 j).toNat = 1) n)

end

end A228139.P4628100357365338234

namespace A228139

/-- `filter[A225319(n+1), A168046(#)]` -/
def P4628100357365338234.Spec : Prop :=
  ∀ n, P4628100357365338234.a n = A228139 (n + 1)

end A228139

/-!
# A228140: Numbers k such that k^2 - 2 is not squarefree.

The programs for A228140, there is no canonical definition to state claims against.
-/

/-! ## A228140.P4296025802988104498

`eq[0, A008683(abs(2-n²))]`
-/

namespace A228140.P4296025802988104498
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 |2 - (n ^ 2 : ℤ)|.toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A228140.P4296025802988104498

/-! ## A228140.P11665491557197089429

`lt[A008966(abs(2-n²)), 1]`
-/

namespace A228140.P11665491557197089429
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008966 |2 - (n ^ 2 : ℤ)|.toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A228140.P11665491557197089429

/-! ## A228140.P18193021901615030247

`eq[0, A008683((n+2)²-2)]+2`
-/

namespace A228140.P18193021901615030247
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 ((n + 2) ^ 2 - 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 2

end

end A228140.P18193021901615030247

/-! ## A228140.P12528214059519454748

`lt[A008683(abs(4-n²)+2)², 1]`
-/

namespace A228140.P12528214059519454748
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (|4 - (n ^ 2 : ℤ)| + 2).toNat ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A228140.P12528214059519454748

/-! ## A228140.P13669969804046860688

`lt[A008683(n*(n+3)+n+2)², 1]+2`
-/

namespace A228140.P13669969804046860688
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (n * (n + 3) + (n + 2)) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 2

end

end A228140.P13669969804046860688

/-!
# A228141: Numbers that are congruent to {1, 5} mod 20.

The programs for A228141, the canonical program `A228141.P1067301133373405374` is in `Seq.B000.C037`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A228141 has offset 1).

The definition of A228141 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A228141.anchor (n : ℕ) (hn : 1 ≤ n) : A228141 n = (Nat.nth (fun k => k % 20 ∈ ({1, 5} : Finset ℕ)) (n - 1) : ℤ)` in `Proof.A228.A228141`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A228141.P3403232808636594714

`ogf((1+4x+15x^2)/(1-x-x^2+x^3))`
-/

namespace A228141.P3403232808636594714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 4, 15] [1, -1, -1, 1] n

end

end A228141.P3403232808636594714

namespace A228141

/-- `ogf((1+4x+15x^2)/(1-x-x^2+x^3))` -/
def P3403232808636594714.Spec : Prop :=
  ∀ n, P3403232808636594714.a n = A228141 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P3403232808636594714.correct : P3403232808636594714.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A228141, Nat.add_sub_cancel, A228141.P3403232808636594714.a, A228141.P1067301133373405374.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A228141

/-! ## A228141.P1067301133373405374

`a(n-1)+a(n-2)-a(n-3)` with `a(0)=1, a(1)=5, a(2)=21`

The canonical program, it is in `Seq.B000.C037`.
-/

namespace A228141

/-- `a(n-1)+a(n-2)-a(n-3)` -/
def P1067301133373405374.Spec : Prop :=
  ∀ n, P1067301133373405374.a n = A228141 (n + 1)

theorem P1067301133373405374.correct : P1067301133373405374.Spec := by
  intro n
  simp only [A228141, Nat.add_sub_cancel]

end A228141

/-! ## A228141.P4895377433361900397

`20+a(n-2)` with `a(0)=1, a(1)=5`
-/

namespace A228141.P4895377433361900397
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 5] fun n a =>
  20 + a (n - 2)

end

end A228141.P4895377433361900397

namespace A228141

/-- `20+a(n-2)` -/
def P4895377433361900397.Spec : Prop :=
  ∀ n, (P4895377433361900397.a n : ℤ) = A228141 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P4895377433361900397.correct : P4895377433361900397.Spec := by
  sequence_tactic Tactics.keepers_merged [A228141] [A228141.P4895377433361900397.a, A228141.P1067301133373405374.a] []

end A228141

/-! ## A228141.P17835439678386147564

`or(1, 5*comp[or(2, n)])`
-/

namespace A228141.P17835439678386147564
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 2 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (5 * SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A228141.P17835439678386147564

namespace A228141

/-- `or(1, 5*comp[or(2, n)])` -/
def P17835439678386147564.Spec : Prop :=
  ∀ n, (P17835439678386147564.a n : ℤ) = A228141 (n + 1)

end A228141

/-! ## A228141.P647992257156868074

`∑[abs(a(n-2))]` with `a(0)=1, a(1)=4, a(2)=16`
-/

namespace A228141.P647992257156868074
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 4, 16] fun n f1 =>
  f1 (n - 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A228141.P647992257156868074

namespace A228141

/-- `∑[abs(a(n-2))]` -/
def P647992257156868074.Spec : Prop :=
  ∀ n, (P647992257156868074.a n : ℤ) = A228141 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P647992257156868074.correct : P647992257156868074.Spec := by
  sequence_tactic Tactics.keepers_merged [A228141] [A228141.P647992257156868074.f1, A228141.P647992257156868074.a, A228141.P1067301133373405374.a] []

end A228141

/-! ## A228141.P1721142442588593296

`∑[20-a(n-1)]` with `a(0)=1, a(1)=4`
-/

namespace A228141.P1721142442588593296
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n f1 =>
  20 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A228141.P1721142442588593296

namespace A228141

/-- `∑[20-a(n-1)]` -/
def P1721142442588593296.Spec : Prop :=
  ∀ n, P1721142442588593296.a n = A228141 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P1721142442588593296.correct : P1721142442588593296.Spec := by
  sequence_tactic Tactics.keepers_merged [A228141] [A228141.P1721142442588593296.f1, A228141.P1721142442588593296.a, A228141.P1067301133373405374.a] []

end A228141

/-! ## A228141.P10333489698155780044

`∑[4*a(∑[(-1)^n])]` with `a(0)=1`
-/

namespace A228141.P10333489698155780044
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  4 * f1 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A228141.P10333489698155780044

namespace A228141

/-- `∑[4*a(∑[(-1)^n])]` -/
def P10333489698155780044.Spec : Prop :=
  ∀ n, (P10333489698155780044.a n : ℤ) = A228141 (n + 1)

end A228141

/-! ## A228141.P547144977895442411

`∑[4^((n-1)%2+1)]`
-/

namespace A228141.P547144977895442411
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 : ℚ) ^ (Int.tmod ((n : ℤ) - 1) 2 + 1 : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A228141.P547144977895442411

namespace A228141

/-- `∑[4^((n-1)%2+1)]` -/
def P547144977895442411.Spec : Prop :=
  ∀ n, P547144977895442411.a n = (A228141 (n + 1) : ℚ)

end A228141

/-! ## A228141.P13901656267974308593

`∑[4^(1-(1-n)%2)]`
-/

namespace A228141.P13901656267974308593
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 : ℚ) ^ (1 - Int.tmod (1 - (n : ℤ)) 2 : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A228141.P13901656267974308593

namespace A228141

/-- `∑[4^(1-(1-n)%2)]` -/
def P13901656267974308593.Spec : Prop :=
  ∀ n, P13901656267974308593.a n = (A228141 (n + 1) : ℚ)

end A228141

/-! ## A228141.P12120209388803216651

`∑[4^gcd(n, 2%(n+1))]`
-/

namespace A228141.P12120209388803216651
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 ^ Nat.gcd n (2 % (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A228141.P12120209388803216651

namespace A228141

/-- `∑[4^gcd(n, 2%(n+1))]` -/
def P12120209388803216651.Spec : Prop :=
  ∀ n, (P12120209388803216651.a n : ℤ) = A228141 (n + 1)

end A228141

/-! ## A228141.P6007819285391105375

`∑[a(∑[(-1)^n])²]+3` with `a(0)=-2`
-/

namespace A228141.P6007819285391105375
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n

def f1 : ℕ → ℤ := SequenceMachineLib.rec [-2] fun n f1 =>
  f1 (∑ j ∈ Finset.range (n + 1), f2 j).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 3

end

end A228141.P6007819285391105375

namespace A228141

/-- `∑[a(∑[(-1)^n])²]+3` -/
def P6007819285391105375.Spec : Prop :=
  ∀ n, P6007819285391105375.a n = A228141 (n + 1)

end A228141

/-! ## A228141.P9315239664845619350

`∑[gcd(2*n, 4%(n+3))²]`
-/

namespace A228141.P9315239664845619350
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd (2 * n) (4 % (n + 3)) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A228141.P9315239664845619350

namespace A228141

/-- `∑[gcd(2*n, 4%(n+3))²]` -/
def P9315239664845619350.Spec : Prop :=
  ∀ n, (P9315239664845619350.a n : ℤ) = A228141 (n + 1)

end A228141

/-! ## A228141.P10403355572908571919

`∑[4^A134451(n)]`
-/

namespace A228141.P10403355572908571919
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 : ℚ) ^ (A134451 n : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A228141.P10403355572908571919

namespace A228141

/-- `∑[4^A134451(n)]` -/
def P10403355572908571919.Spec : Prop :=
  ∀ n, P10403355572908571919.a n = (A228141 (n + 1) : ℚ)

end A228141

/-! ## A228141.P11573001544259790646

`∑[(2-A168428(n))²]`
-/

namespace A228141.P11573001544259790646
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - A168428 n) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A228141.P11573001544259790646

namespace A228141

/-- `∑[(2-A168428(n))²]` -/
def P11573001544259790646.Spec : Prop :=
  ∀ n, P11573001544259790646.a n = A228141 (n + 1)

end A228141

/-! ## A228141.P14580613625320873034

`∑[A040003(n)²]-3`
-/

namespace A228141.P14580613625320873034
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040003 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 3

end

end A228141.P14580613625320873034

namespace A228141

/-- `∑[A040003(n)²]-3` -/
def P14580613625320873034.Spec : Prop :=
  ∀ n, P14580613625320873034.a n = A228141 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14580613625320873034.correct : P14580613625320873034.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A228141] [A228141.P14580613625320873034.f1, A228141.P14580613625320873034.a, A228141.P1067301133373405374.a] [A040003, A040003.P17959955022393177192.a]

end A228141

/-! ## A228141.P3978023731894281075

`∑[dr(2-A040137(n))²]`
-/

namespace A228141.P3978023731894281075
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (2 - A040137 n) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A228141.P3978023731894281075

namespace A228141

/-- `∑[dr(2-A040137(n))²]` -/
def P3978023731894281075.Spec : Prop :=
  ∀ n, (P3978023731894281075.a n : ℤ) = A228141 (n + 1)

end A228141

/-! ## A228141.P14577128466702017794

`4*A008851(n+1)+1`
-/

namespace A228141.P14577128466702017794
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A008851 (n + 1) + 1

end

end A228141.P14577128466702017794

namespace A228141

/-- `4*A008851(n+1)+1` -/
def P14577128466702017794.Spec : Prop :=
  ∀ n, P14577128466702017794.a n = A228141 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14577128466702017794.correct : P14577128466702017794.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A228141] [A228141.P14577128466702017794.a, A228141.P1067301133373405374.a] [A008851, A008851.P13943248388909222760.a]

end A228141

/-! ## A228141.P36084131664619753

`4*A047216(n+1)-3`
-/

namespace A228141.P36084131664619753
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A047216 (n + 1) - 3

end

end A228141.P36084131664619753

namespace A228141

/-- `4*A047216(n+1)-3` -/
def P36084131664619753.Spec : Prop :=
  ∀ n, P36084131664619753.a n = A228141 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P36084131664619753.correct : P36084131664619753.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A228141] [A228141.P36084131664619753.a, A228141.P1067301133373405374.a] [A047216, A047216.P8081485729369326129.a]

end A228141

/-! ## A228141.P10708440355157580730

`3*A047225(n+1)+n+1`
-/

namespace A228141.P10708440355157580730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A047225 (n + 1) + (n + 1 : ℤ)

end

end A228141.P10708440355157580730

namespace A228141

/-- `3*A047225(n+1)+n+1` -/
def P10708440355157580730.Spec : Prop :=
  ∀ n, P10708440355157580730.a n = A228141 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10708440355157580730.correct : P10708440355157580730.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A228141] [A228141.P10708440355157580730.a, A228141.P1067301133373405374.a] [A047225, A047225.P18263311134364995427.a]

end A228141

/-!
# A228142: Number of blocks in a Steiner system S(2, 5, A228141(n+1)).

The programs for A228142, the canonical program `A228142.P5946189835722604226` is in `Seq.B000.C037`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A228142 has offset 1).

The definition of A228142 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A228142.P10084122690060819466

`ogf((1+20x+7x^2+12x^3)/(1-x-2x^2+2x^3+x^4-x^5))`
-/

namespace A228142.P10084122690060819466
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 20, 7, 12] [1, -1, -2, 2, 1, -1] n

end

end A228142.P10084122690060819466

namespace A228142

/-- `ogf((1+20x+7x^2+12x^3)/(1-x-2x^2+2x^3+x^4-x^5))` -/
def P10084122690060819466.Spec : Prop :=
  ∀ n, P10084122690060819466.a n = A228142 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P10084122690060819466.correct : P10084122690060819466.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A228142, Nat.add_sub_cancel, A228142.P10084122690060819466.a, A228142.P5946189835722604226.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A228142

/-! ## A228142.P5946189835722604226

`a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` with `a(0)=1, a(1)=21, a(2)=30, a(3)=82, a(4)=99`

The canonical program, it is in `Seq.B000.C037`.
-/

namespace A228142

/-- `a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` -/
def P5946189835722604226.Spec : Prop :=
  ∀ n, P5946189835722604226.a n = A228142 (n + 1)

theorem P5946189835722604226.correct : P5946189835722604226.Spec := by
  intro n
  simp only [A228142, Nat.add_sub_cancel]

end A228142

/-! ## A228142.P502500226162890221

`∑[(2*n+2*n+1)*gcd(2, n+1)²]`
-/

namespace A228142.P502500226162890221
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n + (2 * n + 1)) * Nat.gcd 2 (n + 1) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A228142.P502500226162890221

namespace A228142

/-- `∑[(2*n+2*n+1)*gcd(2, n+1)²]` -/
def P502500226162890221.Spec : Prop :=
  ∀ n, (P502500226162890221.a n : ℤ) = A228142 (n + 1)

end A228142

/-! ## A228142.P5518033792287301887

`∑[gcd(2, n+1)²*A016813(n)]`
-/

namespace A228142.P5518033792287301887
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.gcd 2 (n + 1) ^ 2 : ℤ) * A016813 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A228142.P5518033792287301887

namespace A228142

/-- `∑[gcd(2, n+1)²*A016813(n)]` -/
def P5518033792287301887.Spec : Prop :=
  ∀ n, P5518033792287301887.a n = A228142 (n + 1)

end A228142

/-! ## A228142.P12183111162014659434

`∑[Δ[C(2*n, 2)]*A010685(n)]`
-/

namespace A228142.P12183111162014659434
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 * n) 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((f2 (n + 1) : ℤ) - (f2 n : ℤ)) * A010685 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A228142.P12183111162014659434

namespace A228142

/-- `∑[Δ[C(2*n, 2)]*A010685(n)]` -/
def P12183111162014659434.Spec : Prop :=
  ∀ n, P12183111162014659434.a n = A228142 (n + 1)

end A228142

/-! ## A228142.P4964340722200718349

`∑[A010685(n)*A016813(n)]`
-/

namespace A228142.P4964340722200718349
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010685 n * A016813 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A228142.P4964340722200718349

namespace A228142

/-- `∑[A010685(n)*A016813(n)]` -/
def P4964340722200718349.Spec : Prop :=
  ∀ n, P4964340722200718349.a n = A228142 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4964340722200718349.correct : P4964340722200718349.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A228142] [A228142.P4964340722200718349.f1, A228142.P4964340722200718349.a, A228142.P5946189835722604226.a] [A010685, A010685.P2143068417057673313.a, A016813, A016813.P15626904835145642280.a]

end A228142

/-! ## A228142.P17960746258491562782

`(A047208(n+1)+1)²-A219190(n+1)`
-/

namespace A228142.P17960746258491562782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A047208 (n + 1) + 1) ^ 2 - A219190 (n + 1)

end

end A228142.P17960746258491562782

namespace A228142

/-- `(A047208(n+1)+1)²-A219190(n+1)` -/
def P17960746258491562782.Spec : Prop :=
  ∀ n, P17960746258491562782.a n = A228142 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17960746258491562782.correct : P17960746258491562782.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A228142] [A228142.P17960746258491562782.a, A228142.P5946189835722604226.a] [A047208, A047208.P14497428806713299572.a, A219190, A219190.P13474629478793536524.a]

end A228142

/-! ## A228142.P11707478527003129703

`A008851(n+2)+2*A132356(n)`
-/

namespace A228142.P11707478527003129703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008851 (n + 2) + 2 * A132356 n

end

end A228142.P11707478527003129703

namespace A228142

/-- `A008851(n+2)+2*A132356(n)` -/
def P11707478527003129703.Spec : Prop :=
  ∀ n, P11707478527003129703.a n = A228142 (n + 1)

end A228142

/-! ## A228142.P16227498450906095780

`A008851(n+2)*A008851(n+2)-A219190(n+1)`
-/

namespace A228142.P16227498450906095780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008851 (n + 2) * A008851 (n + 2) - A219190 (n + 1)

end

end A228142.P16227498450906095780

namespace A228142

/-- `A008851(n+2)*A008851(n+2)-A219190(n+1)` -/
def P16227498450906095780.Spec : Prop :=
  ∀ n, P16227498450906095780.a n = A228142 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16227498450906095780.correct : P16227498450906095780.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A228142] [A228142.P16227498450906095780.a, A228142.P5946189835722604226.a] [A008851, A008851.P13943248388909222760.a, A219190, A219190.P13474629478793536524.a]

end A228142

/-! ## A228142.P14938215390945269506

`A000326(A042948(n+1))-∑[A042948(n)]`
-/

namespace A228142.P14938215390945269506
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042948 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000326 (A042948 (n + 1)).toNat - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A228142.P14938215390945269506

namespace A228142

/-- `A000326(A042948(n+1))-∑[A042948(n)]` -/
def P14938215390945269506.Spec : Prop :=
  ∀ n, P14938215390945269506.a n = A228142 (n + 1)

end A228142

/-! ## A228142.P15265477309014341502

`A001318(A047522(n+1))-A011848(2*n+1)`
-/

namespace A228142.P15265477309014341502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001318 (A047522 (n + 1)).toNat - A011848 (2 * n + 1)

end

end A228142.P15265477309014341502

namespace A228142

/-- `A001318(A047522(n+1))-A011848(2*n+1)` -/
def P15265477309014341502.Spec : Prop :=
  ∀ n, P15265477309014341502.a n = A228142 (n + 1)

end A228142

/-! ## A228142.P17377592245567845208

`A001057(A090771(n+1))²-A219190(n+1)`
-/

namespace A228142.P17377592245567845208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001057 (A090771 (n + 1)).toNat ^ 2 - A219190 (n + 1)

end

end A228142.P17377592245567845208

namespace A228142

/-- `A001057(A090771(n+1))²-A219190(n+1)` -/
def P17377592245567845208.Spec : Prop :=
  ∀ n, P17377592245567845208.a n = A228142 (n + 1)

end A228142

/-! ## A228142.P12483402628622956664

`∑[A266491(A042963(A266491(2*n+1)))]`
-/

namespace A228142.P12483402628622956664
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266491 (A042963 (A266491 (2 * n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A228142.P12483402628622956664

namespace A228142

/-- `∑[A266491(A042963(A266491(2*n+1)))]` -/
def P12483402628622956664.Spec : Prop :=
  ∀ n, P12483402628622956664.a n = A228142 (n + 1)

end A228142

/-! ## A228142.P2649164436479177312

`∑[A266491(A266491(2*n+1)+A266491(2*n))]`
-/

namespace A228142.P2649164436479177312
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266491 (A266491 (2 * n + 1) + A266491 (2 * n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A228142.P2649164436479177312

namespace A228142

/-- `∑[A266491(A266491(2*n+1)+A266491(2*n))]` -/
def P2649164436479177312.Spec : Prop :=
  ∀ n, P2649164436479177312.a n = A228142 (n + 1)

end A228142

/-! ## A228142.P2765944178870751436

`A011873(A228141(n+2))`
-/

namespace A228142.P2765944178870751436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011873 (A228141 (n + 2)).toNat

end

end A228142.P2765944178870751436

namespace A228142

/-- `A011873(A228141(n+2))` -/
def P2765944178870751436.Spec : Prop :=
  ∀ n, P2765944178870751436.a n = A228142 (n + 1)

end A228142

/-!
# A228144: Smallest k > n such that j*10^k + m*10^n - 1 is a prime number for at least a pair {j,m} with 0 < j < 10 and 0 < m < 10.

The programs for A228144, there is no canonical definition to state claims against.
-/

/-! ## A228144.P9009849629879155759

`A323022(A121980(n+1)+n+1)+1+n`
-/

namespace A228144.P9009849629879155759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323022 (A121980 (n + 1) + (n : ℤ) + 1).toNat + 1 + (n : ℤ)

end

end A228144.P9009849629879155759

/-! ## A228144.P16033643952914590515

`2+A025466(A255294(n))+n`
-/

namespace A228144.P16033643952914590515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 + A025466 (A255294 n).toNat + (n : ℤ)

end

end A228144.P16033643952914590515

/-! ## A228144.P6918469752672575722

`A288120(A207190(n+1))+1+n`
-/

namespace A228144.P6918469752672575722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288120 (A207190 (n + 1)).toNat + (1 + n : ℤ)

end

end A228144.P6918469752672575722

/-! ## A228144.P16305692041554012957

`A107846(A324104(n+1))+2+n`
-/

namespace A228144.P16305692041554012957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107846 (A324104 (n + 1)).toNat + 2 + (n : ℤ)

end

end A228144.P16305692041554012957

/-! ## A228144.P1857027682396385937

`p?[A144790(A090191(n+1)+1)]+n`
-/

namespace A228144.P1857027682396385937
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144790 (A090191 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + (n : ℤ)

end

end A228144.P1857027682396385937

/-! ## A228144.P4891164023032187796

`floor(A332929(n)/A332925(n+1))²+n+2`
-/

namespace A228144.P4891164023032187796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A332929 n : ℚ) / (A332925 (n + 1) : ℚ)⌋ ^ 2 + (n : ℤ) + 2

end

end A228144.P4891164023032187796

/-! ## A228144.P16900158662433064156

`gcd(A006466(n+1), A006466(A299287(n)))+n+1`
-/

namespace A228144.P16900158662433064156
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A006466 (n + 1)) (A006466 (A299287 n).toNat) + (n + 1)

end

end A228144.P16900158662433064156

/-! ## A228144.P7466067787280182313

`A185709(A254763(n+1))+2+n`
-/

namespace A228144.P7466067787280182313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185709 (A254763 (n + 1)).toNat + 2 + (n : ℤ)

end

end A228144.P7466067787280182313

/-! ## A228144.P16545649286384454529

`A295884(A334185(n+1))+2+n`
-/

namespace A228144.P16545649286384454529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295884 (A334185 (n + 1)).toNat + 2 + (n : ℤ)

end

end A228144.P16545649286384454529

/-!
# A228148: a(n) is the smallest n-digit prime which remains prime whenever a 1 is inserted, appended or prepended, or 0 if no such prime exists.

The programs for A228148, there is no canonical definition to state claims against.
-/

/-! ## A228148.P5819671812416217842

`A290838(A290813(n)+1)`
-/

namespace A228148.P5819671812416217842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290838 (A290813 n + 1).toNat

end

end A228148.P5819671812416217842

/-!
# A228149: a(n) is the smallest n-digit prime which remains prime whenever a 7 is inserted, appended or prepended, or 0 if no such prime exists.

The programs for A228149, there is no canonical definition to state claims against.
-/

/-! ## A228149.P10554033934082195549

`A215420(A193822(n)+A000225(n))`
-/

namespace A228149.P10554033934082195549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215420 (A193822 n + A000225 n).toNat

end

end A228149.P10554033934082195549

/-!
# A228151: Denominators of r(n) = r(n-1) + r(n-2) + B_(n-2), where B_n is the n-th Bernoulli number A027641(n)/A027642(n).

The programs for A228151, there is no canonical definition to state claims against.
-/

/-! ## A228151.P17392458245822868743

`∏{p}[n!, lcm(n, #)/n]`
-/

namespace A228151.P17392458245822868743
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), (Nat.lcm n p : ℚ) / (n : ℚ)

end

end A228151.P17392458245822868743

/-! ## A228151.P4979669500874111171

`∏{p}[n!, #/gcd(n, #)]`
-/

namespace A228151.P4979669500874111171
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), (p : ℚ) / (Nat.gcd n p : ℚ)

end

end A228151.P4979669500874111171

/-! ## A228151.P11682765581023562381

`∏{p}[n!, #]/∏{p}[n, #]`
-/

namespace A228151.P11682765581023562381
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) / ((∏ p ∈ Nat.primeFactors (f2 n), p : ℕ) : ℚ)

end

end A228151.P11682765581023562381

/-! ## A228151.P18274500448807075520

`∏{p}[A000142(n), #]/∏{p}[n, #]`
-/

namespace A228151.P18274500448807075520
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ p ∈ Nat.primeFactors (f1 n).natAbs, p : ℕ) : ℚ) / ((∏ p ∈ Nat.primeFactors (f2 n), p : ℕ) : ℚ)

end

end A228151.P18274500448807075520

/-! ## A228151.P15712014988975099117

`A066838(A246617(n)+n)`
-/

namespace A228151.P15712014988975099117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066838 (A246617 n + (n : ℤ)).toNat

end

end A228151.P15712014988975099117

/-!
# A228152: Triangle read by rows: T(n,k) = maximal external path length of AVL trees of height n with k (leaf-) nodes, n>=0, fibonacci(n+2)<=k<=2^n.

The programs for A228152, there is no canonical definition to state claims against.
-/

/-! ## A228152.P2153642844993835576

`A228153(lt[A005577(3*(n+1)), A000252(n+1)])`
-/

namespace A228152.P2153642844993835576
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005577 (3 * (n + 1))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000252 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228153 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A228152.P2153642844993835576

/-! ## A228152.P7167895214406506497

`A228153(A347457(A043320(n+1)))`
-/

namespace A228152.P7167895214406506497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228153 (A347457 (A043320 (n + 1)).toNat).toNat

end

end A228152.P7167895214406506497

/-! ## A228152.P2497857096799874924

`A228153(A077168(n))`
-/

namespace A228152.P2497857096799874924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228153 (A077168 n).toNat

end

end A228152.P2497857096799874924

/-!
# A228154: T(n,k) is the number of s in {1,...,n}^n having longest contiguous subsequence with the same value of length k; triangle T(n,k), n>=1, 1<=k<=n, read by rows.

The programs for A228154, there is no canonical definition to state claims against.
-/

/-! ## A228154.P177695817634486437

`A190295(A024646(n+1))`
-/

namespace A228154.P177695817634486437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190295 (A024646 (n + 1)).toNat

end

end A228154.P177695817634486437

/-!
# A228155: Maximal external path length of AVL trees with n (leaf-) nodes.

The programs for A228155, there is no canonical definition to state claims against.
-/

/-! ## A228155.P6062218657471373426

`∑[A000523(A332073(A314964(n)))]`
-/

namespace A228155.P6062218657471373426
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000523 (A332073 (A314964 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A228155.P6062218657471373426

/-! ## A228155.P12597476805889315479

`A256966(n+1)-A277818(A145115(n))`
-/

namespace A228155.P12597476805889315479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256966 (n + 1) - A277818 (A145115 n).toNat

end

end A228155.P12597476805889315479

/-! ## A228155.P3869942870084244428

`∑[A108852(n)-A007895(A187829(n+1))]`
-/

namespace A228155.P3869942870084244428
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108852 n - A007895 (A187829 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A228155.P3869942870084244428

/-! ## A228155.P6586259074072571919

`A392517(n+1)-A000122(A074257(n+1))`
-/

namespace A228155.P6586259074072571919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392517 (n + 1) - A000122 (A074257 (n + 1)).toNat

end

end A228155.P6586259074072571919

/-! ## A228155.P3558368828983364003

`A256966(n+1)-A327483(A002949(2*n+1))`
-/

namespace A228155.P3558368828983364003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256966 (n + 1) - A327483 (A002949 (2 * n + 1)).toNat

end

end A228155.P3558368828983364003

/-!
# A228157: Numbers k which are anagrams of k+9.

The programs for A228157, the canonical program `A228157.P599935649191545123` is in `Seq.B000.C037`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A228157 has offset 1).

The definition of A228157 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A228157.P4520983535075943669

`ogf((12+11x+11x^2+11x^3+11x^4+11x^5+11x^6+11x^7+12x^8-x^9)/(1-x-x^9+x^10))`
-/

namespace A228157.P4520983535075943669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [12, 11, 11, 11, 11, 11, 11, 11, 12, -1] [1, -1, 0, 0, 0, 0, 0, 0, 0, -1, 1] n

end

end A228157.P4520983535075943669

namespace A228157

/-- `ogf((12+11x+11x^2+11x^3+11x^4+11x^5+11x^6+11x^7+12x^8-x^9)/(1-x-x^9+x^10))` -/
def P4520983535075943669.Spec : Prop :=
  ∀ n, P4520983535075943669.a n = A228157 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P4520983535075943669.correct : P4520983535075943669.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A228157, Nat.add_sub_cancel, A228157.P4520983535075943669.a, A228157.P599935649191545123.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 10 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 10) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 10 - 1 = m + 9 by omega, show m + 9 < m + 10 by omega, show m + 10 - 9 = m + 1 by omega, show m + 1 < m + 10 by omega, show m + 10 - 10 = m by omega, show m < m + 10 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 10) _ _ (by simp)]
        simp only [show m + 10 - 1 = m + 9 by omega, show m + 9 < m + 10 by omega, show m + 10 - 9 = m + 1 by omega, show m + 1 < m + 10 by omega, show m + 10 - 10 = m by omega, show m < m + 10 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A228157

/-! ## A228157.P599935649191545123

`a(n-1)+a(n-9)-a(n-10)` with `a(0)=12, a(1)=23, a(2)=34, a(3)=45, a(4)=56, a(5)=67, a(6)=78, a(7)=89, a(8)=101, a(9)=112`

The canonical program, it is in `Seq.B000.C037`.
-/

namespace A228157

/-- `a(n-1)+a(n-9)-a(n-10)` -/
def P599935649191545123.Spec : Prop :=
  ∀ n, P599935649191545123.a n = A228157 (n + 1)

theorem P599935649191545123.correct : P599935649191545123.Spec := by
  intro n
  simp only [A228157, Nat.add_sub_cancel]

end A228157

/-! ## A228157.P13650445868908744281

`floor((n+1)*100/9)+1`
-/

namespace A228157.P13650445868908744281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((n + 1) * 100 : ℚ) / 9⌋ + 1

end

end A228157.P13650445868908744281

namespace A228157

/-- `floor((n+1)*100/9)+1` -/
def P13650445868908744281.Spec : Prop :=
  ∀ n, P13650445868908744281.a n = A228157 (n + 1)

end A228157

/-! ## A228157.P11354815559330373860

`ceil(A158128(n+1)/9)`
-/

namespace A228157.P11354815559330373860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A158128 (n + 1) : ℚ) / 9⌉

end

end A228157.P11354815559330373860

namespace A228157

/-- `ceil(A158128(n+1)/9)` -/
def P11354815559330373860.Spec : Prop :=
  ∀ n, P11354815559330373860.a n = A228157 (n + 1)

end A228157

/-! ## A228157.P1756769505199896908

`A067251(10*(n+1)+1)`
-/

namespace A228157.P1756769505199896908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067251 (10 * (n + 1) + 1)

end

end A228157.P1756769505199896908

namespace A228157

/-- `A067251(10*(n+1)+1)` -/
def P1756769505199896908.Spec : Prop :=
  ∀ n, P1756769505199896908.a n = A228157 (n + 1)

end A228157

/-! ## A228157.P1929447164818369203

`A241157(A017293(n+1))`
-/

namespace A228157.P1929447164818369203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241157 (A017293 (n + 1)).toNat

end

end A228157.P1929447164818369203

namespace A228157

/-- `A241157(A017293(n+1))` -/
def P1929447164818369203.Spec : Prop :=
  ∀ n, P1929447164818369203.a n = A228157 (n + 1)

end A228157

/-! ## A228157.P10045345996352136910

`A342851(A008592(n+1)+2)`
-/

namespace A228157.P10045345996352136910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342851 (A008592 (n + 1) + 2).toNat

end

end A228157.P10045345996352136910

namespace A228157

/-- `A342851(A008592(n+1)+2)` -/
def P10045345996352136910.Spec : Prop :=
  ∀ n, P10045345996352136910.a n = A228157 (n + 1)

end A228157

/-!
# A228158: Numbers n such that the cardinality of (natural numbers <=n with a first digit of 1) = n/2.

The programs for A228158, the canonical program `A228158.P12879717010019372854` is in `Seq.B000.C037`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A228158 has offset 1).

The definition of A228158 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A228158.P12879717010019372854

`ogf((2+16x)/(1-11x^2+10x^4))`

The canonical program, it is in `Seq.B000.C037`.
-/

namespace A228158

/-- `ogf((2+16x)/(1-11x^2+10x^4))` -/
def P12879717010019372854.Spec : Prop :=
  ∀ n, P12879717010019372854.a n = A228158 (n + 1)

theorem P12879717010019372854.correct : P12879717010019372854.Spec := by
  intro n
  simp only [A228158, Nat.add_sub_cancel]

end A228158

/-! ## A228158.P17878900358789664223

`∑[10*a(n-2)]-a(n-1)` with `a(0)=2, a(1)=16`
-/

namespace A228158.P17878900358789664223
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 16] fun n f1 =>
  10 * f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 16] fun n a =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - a (n - 1)

end

end A228158.P17878900358789664223

namespace A228158

/-- `∑[10*a(n-2)]-a(n-1)` -/
def P17878900358789664223.Spec : Prop :=
  ∀ n, P17878900358789664223.a n = A228158 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P17878900358789664223.correct : P17878900358789664223.Spec := by
  sequence_tactic Tactics.keepers_merged [A228158] [A228158.P17878900358789664223.f1, A228158.P17878900358789664223.a, A228158.P12879717010019372854.a] []

end A228158

/-! ## A228158.P12927071157083099047

`A152966(A056020(1+n))`
-/

namespace A228158.P12927071157083099047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152966 (A056020 (1 + n)).toNat

end

end A228158.P12927071157083099047

namespace A228158

/-- `A152966(A056020(1+n))` -/
def P12927071157083099047.Spec : Prop :=
  ∀ n, P12927071157083099047.a n = A228158 (n + 1)

end A228158

/-! ## A228158.P6537333512336700223

`A040063(n+1)*A289404(n)`
-/

namespace A228158.P6537333512336700223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040063 (n + 1) * A289404 n

end

end A228158.P6537333512336700223

namespace A228158

/-- `A040063(n+1)*A289404(n)` -/
def P6537333512336700223.Spec : Prop :=
  ∀ n, P6537333512336700223.a n = A228158 (n + 1)

end A228158

/-! ## A228158.P13498556297594648663

`lcm(A040063(n+3), A289404(n))`
-/

namespace A228158.P13498556297594648663
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A040063 (n + 3)) (A289404 n)

end

end A228158.P13498556297594648663

namespace A228158

/-- `lcm(A040063(n+3), A289404(n))` -/
def P13498556297594648663.Spec : Prop :=
  ∀ n, (P13498556297594648663.a n : ℤ) = A228158 (n + 1)

end A228158

/-! ## A228158.P778468777511275841

`∪[4*A002278(n+1), A002276(n+1)]`
-/

namespace A228158.P778468777511275841
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A002278 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002276 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A228158.P778468777511275841

namespace A228158

/-- `∪[4*A002278(n+1), A002276(n+1)]` -/
def P778468777511275841.Spec : Prop :=
  ∀ n, (P778468777511275841.a n : ℤ) = A228158 (n + 1)

end A228158

/-!
# A228159: Number of labeled rooted identity trees on n nodes (rooted trees that admit n! labelings).

The programs for A228159, there is no canonical definition to state claims against.
-/

/-! ## A228159.P4994921667044656355

`n!*A004111(n)`
-/

namespace A228159.P4994921667044656355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) * A004111 n

end

end A228159.P4994921667044656355

/-! ## A228159.P11187709315835772915

`n!*A255517(∑[n+2]-1)`
-/

namespace A228159.P11187709315835772915
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) * A255517 (∑ j ∈ Finset.range (n + 1), f1 j - 1)

end

end A228159.P11187709315835772915

/-! ## A228159.P13070781421224600633

`n!*Δ[A196118(round(sqrt(n²+1))-1)]`
-/

namespace A228159.P13070781421224600633
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196118 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ)) - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) * (f1 (n + 1) - f1 n)

end

end A228159.P13070781421224600633

/-! ## A228159.P17287097329100451886

`A000142(n)*A004111(n)`
-/

namespace A228159.P17287097329100451886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 n * A004111 n

end

end A228159.P17287097329100451886

/-! ## A228159.P15208132959715322308

`A004111(n)*A047920(∑[n])`
-/

namespace A228159.P15208132959715322308
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004111 n * A047920 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A228159.P15208132959715322308

/-! ## A228159.P8044095117636622315

`Δ[A003422(n)]*A004111(n)`
-/

namespace A228159.P8044095117636622315
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003422 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A004111 n

end

end A228159.P8044095117636622315

/-! ## A228159.P13215638176776556947

`A004111(n)*A081123(2*n)`
-/

namespace A228159.P13215638176776556947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004111 n * A081123 (2 * n)

end

end A228159.P13215638176776556947

/-! ## A228159.P18018789605198195899

`A004111(n)*A245334(A000096(n))`
-/

namespace A228159.P18018789605198195899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004111 n * A245334 (A000096 n).toNat

end

end A228159.P18018789605198195899

/-! ## A228159.P6902006214719160324

`A004111(n)*A178126(A161680(n))`
-/

namespace A228159.P6902006214719160324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004111 n * A178126 (A161680 n).toNat

end

end A228159.P6902006214719160324

/-!
# A228160: Number of sets (forests) of labeled identity trees (trees enumerated by A228159) with n nodes.

The programs for A228160, there is no canonical definition to state claims against.
-/

/-! ## A228160.P11735680699847540394

`or(1, A082023(A007289(n)))`
-/

namespace A228160.P11735680699847540394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A082023 (A007289 n).toNat)

end

end A228160.P11735680699847540394

/-! ## A228160.P6991265187782250248

`or(1, A004001(A228923(n)))`
-/

namespace A228160.P6991265187782250248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A004001 (A228923 n).toNat)

end

end A228160.P6991265187782250248

/-!
# A228161: Number triangle associated to Chebyshev polynomials of the second kind.

The programs for A228161, there is no canonical definition to state claims against.
-/

/-! ## A228161.P14106818345329302653

`A323182(A061579(n))`
-/

namespace A228161.P14106818345329302653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323182 (A061579 n).toNat

end

end A228161.P14106818345329302653

/-! ## A228161.P2840284874938762000

`(A228637(n)+A228356(n))/2`
-/

namespace A228161.P2840284874938762000
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A228637 n + A228356 n : ℚ) / 2

end

end A228161.P2840284874938762000

/-!
# A228162: Number of bangbangs (!!) in shell substitution when starting with : '!!' and : "!!" '!!'.

The programs for A228162, there is no canonical definition to state claims against.
-/

/-! ## A228162.P6376047344199708926

`A364464(floor(2^(n-1)))+floor(n^(1/3))^3`
-/

namespace A228162.P6376047344199708926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364464 ⌊(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋.toNat + ⌊(n : ℝ) ^ ((1 : ℚ) / 3 : ℝ)⌋ ^ 3

end

end A228162.P6376047344199708926

/-! ## A228162.P9641426224903552007

`∑[A352829(A026621(n))]`
-/

namespace A228162.P9641426224903552007
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352829 (A026621 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A228162.P9641426224903552007

/-! ## A228162.P9049043018625494738

`A086161(∑[∏[A187741(n)]])`
-/

namespace A228162.P9049043018625494738
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187741 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086161 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A228162.P9049043018625494738

/-!
# A228164: Numbers n having at least two distinct symmetrical pairs of divisors (a, b) and (b', a') such that n = a*b = b'*a' with a' = reverse(a) and b' = reverse(b).

The programs for A228164, there is no canonical definition to state claims against.
-/

/-! ## A228164.P6285325178358872497

`A262873(A065033(n)+A032551(n+1))`
-/

namespace A228164.P6285325178358872497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262873 (A065033 n + A032551 (n + 1)).toNat

end

end A228164.P6285325178358872497

/-! ## A228164.P17042199286778775245

`A262873(∑[A093101(n)!])`
-/

namespace A228164.P17042199286778775245
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A093101 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262873 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A228164.P17042199286778775245

/-!
# A228169: Irregular triangle read by rows: T(n,k) is the number of binary pattern classes in the (10,n)-rectangular grid with k '1's and (10n-k) '0's: two patterns are in the same class if one of them can be obtained by a reflection or 180-degree rotation of the other.

The programs for A228169, there is no canonical definition to state claims against.
-/

/-! ## A228169.P16445594337482751334

`A061391(A251573(n))`
-/

namespace A228169.P16445594337482751334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061391 (A251573 n).toNat

end

end A228169.P16445594337482751334

/-!
# A228170: The least semiprime (A001358) such that between it and the next n semiprimes, but not the next n+1 semiprimes, there are no primes.

The programs for A228170, there is no canonical definition to state claims against.
-/

/-! ## A228170.P5788857418083705777

`A233583(A228171(n+2)+3)`
-/

namespace A228170.P5788857418083705777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233583 (A228171 (n + 2) + 3).toNat

end

end A228170.P5788857418083705777

/-! ## A228170.P15015251962676596373

`A228171(n+2)+A040000(A120083(n))`
-/

namespace A228170.P15015251962676596373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228171 (n + 2) + A040000 (A120083 n).toNat

end

end A228170.P15015251962676596373

/-!
# A228171: Least prime such that between it and the next prime there are exactly n semiprimes.

The programs for A228171, there is no canonical definition to state claims against.
-/

/-! ## A228171.P16177508749071759024

`A000040(A103669(1+n))`
-/

namespace A228171.P16177508749071759024
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A103669 (1 + n)).toNat

end

end A228171.P16177508749071759024

/-! ## A228171.P16701452419133534649

`A008578(A103669(n+1)+1)`
-/

namespace A228171.P16701452419133534649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A103669 (n + 1) + 1).toNat

end

end A228171.P16701452419133534649

/-! ## A228171.P5099648489256470913

`A182986(A103669(n+1)+1)`
-/

namespace A228171.P5099648489256470913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (A103669 (n + 1) + 1).toNat

end

end A228171.P5099648489256470913

/-! ## A228171.P15721758966527979849

`A158611(A103669(n+1)+2)`
-/

namespace A228171.P15721758966527979849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (A103669 (n + 1) + 2).toNat

end

end A228171.P15721758966527979849

/-! ## A228171.P10451825944004535577

`A109763(2*A103669(n+1))`
-/

namespace A228171.P10451825944004535577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109763 (2 * A103669 (n + 1)).toNat

end

end A228171.P10451825944004535577

/-!
# A228172: Number of integer pairs (x,y) such that 0<=y<=x, x>0, and x^2+y^2<=n^2.

The programs for A228172, the canonical program `A228172.P14776185888272787991` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A228172 has offset 1).

The definition of A228172 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A211340, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A228172.P14776185888272787991

`A211340(n+1)+n+1`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A228172

/-- `A211340(n+1)+n+1` -/
def P14776185888272787991.Spec : Prop :=
  ∀ n, P14776185888272787991.a n = A228172 (n + 1)

theorem P14776185888272787991.correct : P14776185888272787991.Spec := by
  intro n
  simp only [A228172, Nat.add_sub_cancel]

end A228172

/-! ## A228172.P3271266505798112812

`∑[floor(A036694(n+1)/2)+1]`
-/

namespace A228172.P3271266505798112812
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A036694 (n + 1) : ℚ) / 2⌋ + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A228172.P3271266505798112812

namespace A228172

/-- `∑[floor(A036694(n+1)/2)+1]` -/
def P3271266505798112812.Spec : Prop :=
  ∀ n, P3271266505798112812.a n = A228172 (n + 1)

end A228172

/-! ## A228172.P12508168047483298884

`∑[A036703(1+n)]`
-/

namespace A228172.P12508168047483298884
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036703 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A228172.P12508168047483298884

namespace A228172

/-- `∑[A036703(1+n)]` -/
def P12508168047483298884.Spec : Prop :=
  ∀ n, P12508168047483298884.a n = A228172 (n + 1)

end A228172

/-! ## A228172.P14891802129775750557

`∑[abs(Δ[A036702(n)])]`
-/

namespace A228172.P14891802129775750557
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036702 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A228172.P14891802129775750557

namespace A228172

/-- `∑[abs(Δ[A036702(n)])]` -/
def P14891802129775750557.Spec : Prop :=
  ∀ n, P14891802129775750557.a n = A228172 (n + 1)

end A228172

/-! ## A228172.P16355468454147812978

`A036702(1+n)-1`
-/

namespace A228172.P16355468454147812978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036702 (1 + n) - 1

end

end A228172.P16355468454147812978

namespace A228172

/-- `A036702(1+n)-1` -/
def P16355468454147812978.Spec : Prop :=
  ∀ n, P16355468454147812978.a n = A228172 (n + 1)

end A228172

/-! ## A228172.P9579641063476920336

`∑[ceil(A036696(n+1)/4)]`
-/

namespace A228172.P9579641063476920336
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A036696 (n + 1) : ℚ) / 4⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A228172.P9579641063476920336

namespace A228172

/-- `∑[ceil(A036696(n+1)/4)]` -/
def P9579641063476920336.Spec : Prop :=
  ∀ n, P9579641063476920336.a n = A228172 (n + 1)

end A228172

/-! ## A228172.P9918074230755564350

`A049472(n+1)+A036700(n+1)`
-/

namespace A228172.P9918074230755564350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049472 (n + 1) + A036700 (n + 1)

end

end A228172.P9918074230755564350

namespace A228172

/-- `A049472(n+1)+A036700(n+1)` -/
def P9918074230755564350.Spec : Prop :=
  ∀ n, P9918074230755564350.a n = A228172 (n + 1)

end A228172

/-! ## A228172.P7494596586619216233

`A049472(n+1)+∑[A036701(n+1)]`
-/

namespace A228172.P7494596586619216233
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036701 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049472 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A228172.P7494596586619216233

namespace A228172

/-- `A049472(n+1)+∑[A036701(n+1)]` -/
def P7494596586619216233.Spec : Prop :=
  ∀ n, P7494596586619216233.a n = A228172 (n + 1)

end A228172

/-! ## A228172.P1373045326020146022

`∑[A036697(n+1)]-A036700(n+1)`
-/

namespace A228172.P1373045326020146022
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036697 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A036700 (n + 1)

end

end A228172.P1373045326020146022

namespace A228172

/-- `∑[A036697(n+1)]-A036700(n+1)` -/
def P1373045326020146022.Spec : Prop :=
  ∀ n, P1373045326020146022.a n = A228172 (n + 1)

end A228172

/-! ## A228172.P13139958078122532020

`∑[A036697(n+1)-A036701(n+1)]`
-/

namespace A228172.P13139958078122532020
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036697 (n + 1) - A036701 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A228172.P13139958078122532020

namespace A228172

/-- `∑[A036697(n+1)-A036701(n+1)]` -/
def P13139958078122532020.Spec : Prop :=
  ∀ n, P13139958078122532020.a n = A228172 (n + 1)

end A228172

/-! ## A228172.P12083604075356451109

`A211340(n+1)+1+n`
-/

namespace A228172.P12083604075356451109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211340 (n + 1) + 1 + (n : ℤ)

end

end A228172.P12083604075356451109

namespace A228172

/-- `A211340(n+1)+1+n` -/
def P12083604075356451109.Spec : Prop :=
  ∀ n, P12083604075356451109.a n = A228172 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P12083604075356451109.correct : P12083604075356451109.Spec := by
  intro n
  simp only [A228172, Nat.add_sub_cancel, A228172.P12083604075356451109.a, A228172.P14776185888272787991.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A228172

/-! ## A228172.P10825393120392046065

`∑[A065033(Δ[A000603(n)])]`
-/

namespace A228172.P10825393120392046065
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000603 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A228172.P10825393120392046065

namespace A228172

/-- `∑[A065033(Δ[A000603(n)])]` -/
def P10825393120392046065.Spec : Prop :=
  ∀ n, P10825393120392046065.a n = A228172 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P10825393120392046065.correct : P10825393120392046065.Spec := by
  sequence_tactic Tactics.window7_closers_references [A228172] [A228172.P10825393120392046065.f2, A228172.P10825393120392046065.f1, A228172.P10825393120392046065.a, A228172.P14776185888272787991.a] [A000603, A000603.P12166941224756733855.a, A065033, A065033.P13150710762287634520.a, A211340, A211340.P16114889334648700281.f2, A211340.P16114889334648700281.f1, A211340.P16114889334648700281.a, A028310, A028310.P18130301328277559831.a, A136483, A136483.P16439643101318144746.f1, A136483.P16439643101318144746.a]

end A228172

/-! ## A228172.P16699445673255689524

`∑[A110654(Δ[A000603(n)])]`
-/

namespace A228172.P16699445673255689524
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000603 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A228172.P16699445673255689524

namespace A228172

/-- `∑[A110654(Δ[A000603(n)])]` -/
def P16699445673255689524.Spec : Prop :=
  ∀ n, P16699445673255689524.a n = A228172 (n + 1)

end A228172

/-! ## A228172.P17177893525988312120

`∑[A008619(A036694(n+1))]`
-/

namespace A228172.P17177893525988312120
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A036694 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A228172.P17177893525988312120

namespace A228172

/-- `∑[A008619(A036694(n+1))]` -/
def P17177893525988312120.Spec : Prop :=
  ∀ n, P17177893525988312120.a n = A228172 (n + 1)

end A228172

/-! ## A228172.P9382080865563872604

`∑[A110654(A036697(n+1))]`
-/

namespace A228172.P9382080865563872604
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (A036697 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A228172.P9382080865563872604

namespace A228172

/-- `∑[A110654(A036697(n+1))]` -/
def P9382080865563872604.Spec : Prop :=
  ∀ n, P9382080865563872604.a n = A228172 (n + 1)

end A228172

/-! ## A228172.P15097796646271917318

`∑[A008621(Δ[A036695(n)])]`
-/

namespace A228172.P15097796646271917318
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036695 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008621 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A228172.P15097796646271917318

namespace A228172

/-- `∑[A008621(Δ[A036695(n)])]` -/
def P15097796646271917318.Spec : Prop :=
  ∀ n, P15097796646271917318.a n = A228172 (n + 1)

end A228172

/-! ## A228172.P8368892969860572632

`∑[A008621(A036696(n+1))]`
-/

namespace A228172.P8368892969860572632
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008621 (A036696 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A228172.P8368892969860572632

namespace A228172

/-- `∑[A008621(A036696(n+1))]` -/
def P8368892969860572632.Spec : Prop :=
  ∀ n, P8368892969860572632.a n = A228172 (n + 1)

end A228172

/-! ## A228172.P3916166889117189755

`A394684(n+1)+A046080(n+1)`
-/

namespace A228172.P3916166889117189755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394684 (n + 1) + A046080 (n + 1)

end

end A228172.P3916166889117189755

namespace A228172

/-- `A394684(n+1)+A046080(n+1)` -/
def P3916166889117189755.Spec : Prop :=
  ∀ n, P3916166889117189755.a n = A228172 (n + 1)

end A228172

/-! ## A228172.P2568274709213162806

`fp[A283303(n+1)]`
-/

namespace A228172.P2568274709213162806
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283303 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A228172.P2568274709213162806

namespace A228172

/-- `fp[A283303(n+1)]` -/
def P2568274709213162806.Spec : Prop :=
  ∀ n, (P2568274709213162806.a n : ℤ) = A228172 (n + 1)

end A228172

/-! ## A228172.P700385386834551759

`eq[char[(8*n)²], A283304(n+1)]`
-/

namespace A228172.P700385386834551759
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (8 * n) ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283304 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A228172.P700385386834551759

namespace A228172

/-- `eq[char[(8*n)²], A283304(n+1)]` -/
def P700385386834551759.Spec : Prop :=
  ∀ n, (P700385386834551759.a n : ℤ) = A228172 (n + 1)

end A228172

/-!
# A228173: E.g.f. satisfies: A(x) = 1+x - exp(-A(x)^2).

The programs for A228173, there is no canonical definition to state claims against.
-/

/-! ## A228173.P1966043110463577505

`n!*A000006(A109792(n+1))`
-/

namespace A228173.P1966043110463577505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) * A000006 (A109792 (n + 1)).toNat

end

end A228173.P1966043110463577505

/-! ## A228173.P3955610018684779800

`A004911(n+1)!*A238236(n)`
-/

namespace A228173.P3955610018684779800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (A004911 (n + 1)).toNat : ℤ) * A238236 n

end

end A228173.P3955610018684779800

/-!
# A228174: Numbers representable as x^x * y^y, with x > y > 1.

The programs for A228174, there is no canonical definition to state claims against.
-/

/-! ## A228174.P2667776744326616017

`A122405(A325868(n+1)+A001358(n+1))`
-/

namespace A228174.P2667776744326616017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122405 (A325868 (n + 1) + A001358 (n + 1)).toNat

end

end A228174.P2667776744326616017

/-!
# A228176: Floor(n*(sqrt(10)+sqrt(3))).

The programs for A228176, the canonical program `A228176.P757319003944590094` is in `Seq.B000.C037`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A228176 has offset 0).

The definition of A228176 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(n*(sqrt(10)+sqrt(3)))` (program `A228176.P757319003944590094`, by `A228176.P757319003944590094.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A228176.P757319003944590094

`floor(n*(sqrt(10)+sqrt(3)))`

The canonical program, it is in `Seq.B000.C037`.
-/

namespace A228176

/-- `floor(n*(sqrt(10)+sqrt(3)))` -/
def P757319003944590094.Spec : Prop :=
  ∀ n, P757319003944590094.a n = A228176 n

theorem P757319003944590094.correct : P757319003944590094.Spec := by
  intro n
  simp only [A228176]

end A228176

/-! ## A228176.P6347426431719072893

`row(A056108(2*n)-A325509(3*n))`
-/

namespace A228176.P6347426431719072893
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (A056108 (2 * n) - A325509 (3 * n)).toNat

end

end A228176.P6347426431719072893

namespace A228176

/-- `row(A056108(2*n)-A325509(3*n))` -/
def P6347426431719072893.Spec : Prop :=
  ∀ n, (P6347426431719072893.a n : ℤ) = A228176 n

end A228176

/-! ## A228176.P1245258098536691445

`A202304(A008527(n)-A001316(n))`
-/

namespace A228176.P1245258098536691445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202304 (A008527 n - A001316 n).toNat

end

end A228176.P1245258098536691445

namespace A228176

/-- `A202304(A008527(n)-A001316(n))` -/
def P1245258098536691445.Spec : Prop :=
  ∀ n, P1245258098536691445.a n = A228176 n

end A228176

/-! ## A228176.P6262705129249233047

`A339183(A158638(n))`
-/

namespace A228176.P6262705129249233047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339183 (A158638 n).toNat

end

end A228176.P6262705129249233047

namespace A228176

/-- `A339183(A158638(n))` -/
def P6262705129249233047.Spec : Prop :=
  ∀ n, P6262705129249233047.a n = A228176 n

end A228176

/-!
# A228177: Floor(n*(sqrt(6)+sqrt(5))).

The programs for A228177, the canonical program `A228177.P15584196693862429658` is in `Seq.B000.C037`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A228177 has offset 0).

The definition of A228177 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(n*(sqrt(6)+sqrt(5)))` (program `A228177.P15584196693862429658`, by `A228177.P15584196693862429658.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A228177.P15584196693862429658

`floor(n*(sqrt(6)+sqrt(5)))`

The canonical program, it is in `Seq.B000.C037`.
-/

namespace A228177

/-- `floor(n*(sqrt(6)+sqrt(5)))` -/
def P15584196693862429658.Spec : Prop :=
  ∀ n, P15584196693862429658.a n = A228177 n

theorem P15584196693862429658.correct : P15584196693862429658.Spec := by
  intro n
  simp only [A228177]

end A228177

/-! ## A228177.P5163465751402730966

`ceil(n*(sqrt(6)+sqrt(5))-n²%(n+1))`
-/

namespace A228177.P5163465751402730966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℝ) * (Real.sqrt (6 : ℝ) + Real.sqrt (5 : ℝ)) - ((n ^ 2 % (n + 1) : ℕ) : ℝ)⌉

end

end A228177.P5163465751402730966

namespace A228177

/-- `ceil(n*(sqrt(6)+sqrt(5))-n²%(n+1))` -/
def P5163465751402730966.Spec : Prop :=
  ∀ n, P5163465751402730966.a n = A228177 n

end A228177

/-! ## A228177.P17324556645845513701

`A003056(A231559(3*n+4))+n-4`
-/

namespace A228177.P17324556645845513701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (A231559 (3 * n + 4)).toNat + ((n : ℤ) - 4)

end

end A228177.P17324556645845513701

namespace A228177

/-- `A003056(A231559(3*n+4))+n-4` -/
def P17324556645845513701.Spec : Prop :=
  ∀ n, P17324556645845513701.a n = A228177 n

end A228177

/-! ## A228177.P17046427901287230854

`A003056(A219257(2*n+1))`
-/

namespace A228177.P17046427901287230854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (A219257 (2 * n + 1)).toNat

end

end A228177.P17046427901287230854

namespace A228177

/-- `A003056(A219257(2*n+1))` -/
def P17046427901287230854.Spec : Prop :=
  ∀ n, P17046427901287230854.a n = A228177 n

end A228177

/-!
# A228178: The number of boundary edges for all ordered trees with n edges.

The programs for A228178, the canonical program `A228178.P3911483444974939938` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A228178 has offset 0).

The definition of A228178 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 170 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A228178.P3911483444974939938

`∑[A071722(n)]`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A228178

/-- `∑[A071722(n)]` -/
def P3911483444974939938.Spec : Prop :=
  ∀ n, P3911483444974939938.a n = A228178 n

theorem P3911483444974939938.correct : P3911483444974939938.Spec := by
  intro n
  simp only [A228178]

end A228178

/-! ## A228178.P10011535679202330948

`∑[record[Δ[A005508(n)]]]`
-/

namespace A228178.P10011535679202330948
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005508 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A228178.P10011535679202330948

namespace A228178

/-- `∑[record[Δ[A005508(n)]]]` -/
def P10011535679202330948.Spec : Prop :=
  ∀ n, P10011535679202330948.a n = A228178 n

end A228178

/-! ## A228178.P5506637371921198252

`∑[A070031(n)-Δ[(4-6/(n+1))*a(n-1)]]` with `a(0)=1`
-/

namespace A228178.P5506637371921198252
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f2 =>
  (4 - 6 / (n + 1 : ℚ)) * f2 (n - 1)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A070031 n : ℚ) - (f2 (n + 1) - f2 n)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A228178.P5506637371921198252

namespace A228178

/-- `∑[A070031(n)-Δ[(4-6/(n+1))*a(n-1)]]` -/
def P5506637371921198252.Spec : Prop :=
  ∀ n, P5506637371921198252.a n = (A228178 n : ℚ)

end A228178

/-! ## A228178.P13612345789297387915

`∑[A099376(n)+A026012(n)]`
-/

namespace A228178.P13612345789297387915
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099376 n + A026012 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A228178.P13612345789297387915

namespace A228178

/-- `∑[A099376(n)+A026012(n)]` -/
def P13612345789297387915.Spec : Prop :=
  ∀ n, P13612345789297387915.a n = A228178 n

end A228178

/-! ## A228178.P12729856173710473174

`A002057(n)-∑[A000588(n)]`
-/

namespace A228178.P12729856173710473174
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000588 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002057 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A228178.P12729856173710473174

namespace A228178

/-- `A002057(n)-∑[A000588(n)]` -/
def P12729856173710473174.Spec : Prop :=
  ∀ n, P12729856173710473174.a n = A228178 n

end A228178

/-! ## A228178.P9187248139645254354

`∑[Δ[A099376(n)]-A000588(n)]`
-/

namespace A228178.P9187248139645254354
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099376 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n - A000588 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A228178.P9187248139645254354

namespace A228178

/-- `∑[Δ[A099376(n)]-A000588(n)]` -/
def P9187248139645254354.Spec : Prop :=
  ∀ n, P9187248139645254354.a n = A228178 n

end A228178

/-! ## A228178.P13825229602598381250

`∑[A026016(n+1)-A000588(n)]`
-/

namespace A228178.P13825229602598381250
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026016 (n + 1) - A000588 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A228178.P13825229602598381250

namespace A228178

/-- `∑[A026016(n+1)-A000588(n)]` -/
def P13825229602598381250.Spec : Prop :=
  ∀ n, P13825229602598381250.a n = A228178 n

end A228178

/-! ## A228178.P10838923703558726328

`A143955(n+1)+A001453(n+2)`
-/

namespace A228178.P10838923703558726328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143955 (n + 1) + A001453 (n + 2)

end

end A228178.P10838923703558726328

namespace A228178

/-- `A143955(n+1)+A001453(n+2)` -/
def P10838923703558726328.Spec : Prop :=
  ∀ n, P10838923703558726328.a n = A228178 n

end A228178

/-! ## A228178.P16214934156492431632

`A228180(n+2)-A000108(n+1)`
-/

namespace A228178.P16214934156492431632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228180 (n + 2) - A000108 (n + 1)

end

end A228178.P16214934156492431632

namespace A228178

/-- `A228180(n+2)-A000108(n+1)` -/
def P16214934156492431632.Spec : Prop :=
  ∀ n, P16214934156492431632.a n = A228178 n

end A228178

/-! ## A228178.P14422297741598312490

`∑[A005508(2*n+1)-A005508(2*n)]`
-/

namespace A228178.P14422297741598312490
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005508 (2 * n + 1) - A005508 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A228178.P14422297741598312490

namespace A228178

/-- `∑[A005508(2*n+1)-A005508(2*n)]` -/
def P14422297741598312490.Spec : Prop :=
  ∀ n, P14422297741598312490.a n = A228178 n

end A228178

/-! ## A228178.P5764759226096846145

`A014138(n+1)+A112308(n)-A070857(n)`
-/

namespace A228178.P5764759226096846145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014138 (n + 1) + (A112308 n - A070857 n)

end

end A228178.P5764759226096846145

namespace A228178

/-- `A014138(n+1)+A112308(n)-A070857(n)` -/
def P5764759226096846145.Spec : Prop :=
  ∀ n, P5764759226096846145.a n = A228178 n

end A228178

/-! ## A228178.P2230410137825204468

`A000245(n+1)+A000245(n+1)-A014137(n)`
-/

namespace A228178.P2230410137825204468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000245 (n + 1) + (A000245 (n + 1) - A014137 n)

end

end A228178.P2230410137825204468

namespace A228178

/-- `A000245(n+1)+A000245(n+1)-A014137(n)` -/
def P2230410137825204468.Spec : Prop :=
  ∀ n, P2230410137825204468.a n = A228178 n

end A228178

/-! ## A228178.P14637503081793717446

`A228180(n+1)+A306423(n+4)-A071736(n+1)`
-/

namespace A228178.P14637503081793717446
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228180 (n + 1) + (A306423 (n + 4) - A071736 (n + 1))

end

end A228178.P14637503081793717446

namespace A228178

/-- `A228180(n+1)+A306423(n+4)-A071736(n+1)` -/
def P14637503081793717446.Spec : Prop :=
  ∀ n, P14637503081793717446.a n = A228178 n

end A228178

/-!
# A228179: Irregular table where the n-th row consists of the square roots of 1 in Z_n.

The programs for A228179, the canonical program `A228179.P8496173092229865919` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A228179 has offset 2).

The definition of A228179 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 506 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A228179.P18323305038684455721

`A020652(eq[A038566(n+1), A124224(n+1)])`
-/

namespace A228179.P18323305038684455721
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038566 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124224 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020652 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A228179.P18323305038684455721

namespace A228179

/-- `A020652(eq[A038566(n+1), A124224(n+1)])` -/
def P18323305038684455721.Spec : Prop :=
  ∀ n, P18323305038684455721.a n = A228179 (n + 2)

end A228179

/-! ## A228179.P2985984835611444508

`A038566(eq[A038566(n+1), A124224(n+1)]+1)`
-/

namespace A228179.P2985984835611444508
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038566 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124224 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038566 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1)

end

end A228179.P2985984835611444508

namespace A228179

/-- `A038566(eq[A038566(n+1), A124224(n+1)]+1)` -/
def P2985984835611444508.Spec : Prop :=
  ∀ n, P2985984835611444508.a n = A228179 (n + 2)

end A228179

/-! ## A228179.P8496173092229865919

`A128227(eq[1, A048152(n+1)])`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A228179

/-- `A128227(eq[1, A048152(n+1)])` -/
def P8496173092229865919.Spec : Prop :=
  ∀ n, P8496173092229865919.a n = A228179 (n + 2)

theorem P8496173092229865919.correct : P8496173092229865919.Spec := by
  intro n
  simp only [A228179, Nat.add_sub_cancel]

end A228179

/-! ## A228179.P15289321228610539019

`A193738(eq[1, A048152(n+1)])`
-/

namespace A228179.P15289321228610539019
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048152 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193738 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A228179.P15289321228610539019

namespace A228179

/-- `A193738(eq[1, A048152(n+1)])` -/
def P15289321228610539019.Spec : Prop :=
  ∀ n, P15289321228610539019.a n = A228179 (n + 2)

end A228179

/-! ## A228179.P12433599671281731435

`A002262(eq[1, A048152(n+1)]+1)`
-/

namespace A228179.P12433599671281731435
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048152 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A228179.P12433599671281731435

namespace A228179

/-- `A002262(eq[1, A048152(n+1)]+1)` -/
def P12433599671281731435.Spec : Prop :=
  ∀ n, P12433599671281731435.a n = A228179 (n + 2)

end A228179

/-! ## A228179.P11202985341332183604

`A191532(eq[1, A048152(n+1)])+1`
-/

namespace A228179.P11202985341332183604
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048152 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191532 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n) + 1

end

end A228179.P11202985341332183604

namespace A228179

/-- `A191532(eq[1, A048152(n+1)])+1` -/
def P11202985341332183604.Spec : Prop :=
  ∀ n, P11202985341332183604.a n = A228179 (n + 2)

end A228179

/-! ## A228179.P15486008995637087517

`A002260(eq[1, A191532(n)²%A002024(n+1)])`
-/

namespace A228179.P15486008995637087517
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A191532 n ^ 2) (A002024 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A228179.P15486008995637087517

namespace A228179

/-- `A002260(eq[1, A191532(n)²%A002024(n+1)])` -/
def P15486008995637087517.Spec : Prop :=
  ∀ n, P15486008995637087517.a n = A228179 (n + 2)

end A228179

/-!
# A228180: The number of single edges on the boundary of ordered trees with n edges.

The programs for A228180, the canonical program `A228180.P57070728468080363` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A228180 has offset 0).

The definition of A228180 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 172 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A228180.P3586644928268355027

`or(1, A068875(n))-A155587(n)`
-/

namespace A228180.P3586644928268355027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A068875 n) - A155587 n

end

end A228180.P3586644928268355027

namespace A228180

/-- `or(1, A068875(n))-A155587(n)` -/
def P3586644928268355027.Spec : Prop :=
  ∀ n, P3586644928268355027.a n = A228180 n

end A228180

/-! ## A228180.P57070728468080363

`A131428(n)-abs(∑[A115140(n)])`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A228180

/-- `A131428(n)-abs(∑[A115140(n)])` -/
def P57070728468080363.Spec : Prop :=
  ∀ n, P57070728468080363.a n = A228180 n

theorem P57070728468080363.correct : P57070728468080363.Spec := by
  intro n
  simp only [A228180]

end A228180

/-! ## A228180.P10382149925992612008

`A191307(A005843(n))%A068875(n)`
-/

namespace A228180.P10382149925992612008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A191307 (A005843 n).toNat) (A068875 n)

end

end A228180.P10382149925992612008

namespace A228180

/-- `A191307(A005843(n))%A068875(n)` -/
def P10382149925992612008.Spec : Prop :=
  ∀ n, P10382149925992612008.a n = A228180 n

end A228180

/-! ## A228180.P18295144825224010410

`A068875(n)-A091491(A000124(n))`
-/

namespace A228180.P18295144825224010410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068875 n - A091491 (A000124 n).toNat

end

end A228180.P18295144825224010410

namespace A228180

/-- `A068875(n)-A091491(A000124(n))` -/
def P18295144825224010410.Spec : Prop :=
  ∀ n, P18295144825224010410.a n = A228180 n

end A228180

/-! ## A228180.P5713387805203491887

`A068875(n)-A125177(∑[A028310(n)])`
-/

namespace A228180.P5713387805203491887
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068875 n - A125177 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A228180.P5713387805203491887

namespace A228180

/-- `A068875(n)-A125177(∑[A028310(n)])` -/
def P5713387805203491887.Spec : Prop :=
  ∀ n, P5713387805203491887.a n = A228180 n

end A228180

/-!
# A228183: Semiprimes generated by the Euler polynomial x^2 + x + 41.

The programs for A228183, there is no canonical definition to state claims against.
-/

/-! ## A228183.P153073808890674298

`A202018(A228184(1+n))`
-/

namespace A228183.P153073808890674298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202018 (A228184 (1 + n)).toNat

end

end A228183.P153073808890674298

/-! ## A228183.P18391420367898104849

`A342253(A228184(1+n)+5)`
-/

namespace A228183.P18391420367898104849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342253 (A228184 (1 + n) + 5).toNat

end

end A228183.P18391420367898104849

/-! ## A228183.P12646788553302633932

`A060566(A228184(1+n)+40)`
-/

namespace A228183.P12646788553302633932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060566 (A228184 (1 + n) + 40).toNat

end

end A228183.P12646788553302633932

/-!
# A228184: Numbers k such that k^2 + k + 41 is semiprime.

The programs for A228184, there is no canonical definition to state claims against.
-/

/-! ## A228184.P16272779210703744708

`floor(sqrt(A228183(1+n)-1))`
-/

namespace A228184.P16272779210703744708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A228183 (1 + n) - 1)

end

end A228184.P16272779210703744708

/-! ## A228184.P2695794403321172814

`ceil(sqrt(A228183(n+1)))-1`
-/

namespace A228184.P2695794403321172814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A228183 (n + 1) : ℝ)⌉ - 1

end

end A228184.P2695794403321172814

/-! ## A228184.P1436581919338715851

`A023443(ceil(sqrt(A228183(n+1))))`
-/

namespace A228184.P1436581919338715851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 ⌈Real.sqrt (A228183 (n + 1) : ℝ)⌉.toNat

end

end A228184.P1436581919338715851

/-! ## A228184.P15784879922648562213

`A233583(ceil(sqrt(A228183(n+1))))`
-/

namespace A228184.P15784879922648562213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233583 ⌈Real.sqrt (A228183 (n + 1) : ℝ)⌉.toNat

end

end A228184.P15784879922648562213

/-!
# A228186: a(n) is the smallest natural number k such that (k+n+1)!*(k-n-2)! < 2*k!*(k-1)!.

The programs for A228186, the canonical program `A228186.P13334698060010825662` is in `Seq.B000.C037`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A228186 has offset 0).

The definition of A228186 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 101 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A228186.P13334698060010825662

`floor((3+n)*n/log(2))+4`

The canonical program, it is in `Seq.B000.C037`.
-/

namespace A228186

/-- `floor((3+n)*n/log(2))+4` -/
def P13334698060010825662.Spec : Prop :=
  ∀ n, P13334698060010825662.a n = A228186 n

theorem P13334698060010825662.correct : P13334698060010825662.Spec := by
  intro n
  simp only [A228186]

end A228186

/-! ## A228186.P6798222905193153266

`A104136(A006324(n+1)+1)`
-/

namespace A228186.P6798222905193153266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104136 (A006324 (n + 1) + 1).toNat

end

end A228186.P6798222905193153266

namespace A228186

/-- `A104136(A006324(n+1)+1)` -/
def P6798222905193153266.Spec : Prop :=
  ∀ n, P6798222905193153266.a n = A228186 n

end A228186

/-! ## A228186.P4579382342801116211

`A257839(∑[A246171(3*(n+1))]+1)`
-/

namespace A228186.P4579382342801116211
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246171 (3 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257839 (∑ j ∈ Finset.range (n + 1), f1 j + 1).toNat

end

end A228186.P4579382342801116211

namespace A228186

/-- `A257839(∑[A246171(3*(n+1))]+1)` -/
def P4579382342801116211.Spec : Prop :=
  ∀ n, P4579382342801116211.a n = A228186 n

end A228186

/-! ## A228186.P62092054511919692

`A377028(A001779(n+1))`
-/

namespace A228186.P62092054511919692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377028 (A001779 (n + 1)).toNat

end

end A228186.P62092054511919692

namespace A228186

/-- `A377028(A001779(n+1))` -/
def P62092054511919692.Spec : Prop :=
  ∀ n, P62092054511919692.a n = A228186 n

end A228186

/-! ## A228186.P13305281719111379866

`A130855(A257602(n+1))`
-/

namespace A228186.P13305281719111379866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130855 (A257602 (n + 1)).toNat

end

end A228186.P13305281719111379866

namespace A228186

/-- `A130855(A257602(n+1))` -/
def P13305281719111379866.Spec : Prop :=
  ∀ n, P13305281719111379866.a n = A228186 n

end A228186

/-!
# A228187: Positive numbers which when decremented by the product of their digits produce a square.

The programs for A228187, the canonical program `A228187.P1035965118323279461` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A228187 has offset 1).

The definition of A228187 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 103 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A228187.P1035965118323279461

`eq[A000038(n), A053186(A070565(n))]`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A228187

/-- `eq[A000038(n), A053186(A070565(n))]` -/
def P1035965118323279461.Spec : Prop :=
  ∀ n, (P1035965118323279461.a n : ℤ) = A228187 (n + 1)

theorem P1035965118323279461.correct : P1035965118323279461.Spec := by
  intro n
  simp only [A228187, Nat.add_sub_cancel]

end A228187

/-! ## A228187.P13211571650442313839

`record[A010052(A070565(n))*A028310(n)]`
-/

namespace A228187.P13211571650442313839
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010052 (A070565 n).toNat * A028310 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A228187.P13211571650442313839

namespace A228187

/-- `record[A010052(A070565(n))*A028310(n)]` -/
def P13211571650442313839.Spec : Prop :=
  ∀ n, P13211571650442313839.a n = A228187 (n + 1)

end A228187

/-! ## A228187.P3481804755090990070

`eq[A010052(A070565(n)), A057427(n)]`
-/

namespace A228187.P3481804755090990070
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010052 (A070565 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A228187.P3481804755090990070

namespace A228187

/-- `eq[A010052(A070565(n)), A057427(n)]` -/
def P3481804755090990070.Spec : Prop :=
  ∀ n, (P3481804755090990070.a n : ℤ) = A228187 (n + 1)

end A228187

/-! ## A228187.P13733406514054407648

`record[(A000007(n)+n)*A010052(A070565(n))]`
-/

namespace A228187.P13733406514054407648
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000007 n + (n : ℤ)) * A010052 (A070565 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A228187.P13733406514054407648

namespace A228187

/-- `record[(A000007(n)+n)*A010052(A070565(n))]` -/
def P13733406514054407648.Spec : Prop :=
  ∀ n, P13733406514054407648.a n = A228187 (n + 1)

end A228187

/-! ## A228187.P8808814144579028483

`record[A010052(A070565(n))*A065033(2*n)]`
-/

namespace A228187.P8808814144579028483
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010052 (A070565 n).toNat * A065033 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A228187.P8808814144579028483

namespace A228187

/-- `record[A010052(A070565(n))*A065033(2*n)]` -/
def P8808814144579028483.Spec : Prop :=
  ∀ n, P8808814144579028483.a n = A228187 (n + 1)

end A228187

/-!
# A228188: Smallest triangular number divisible by 10^n.

The programs for A228188, there is no canonical definition to state claims against.
-/

/-! ## A228188.P17223705052684345547

`A228191(n+1)*(A228191(n+1)+1)/2`
-/

namespace A228188.P17223705052684345547
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A228191 (n + 1) * (A228191 (n + 1) + 1) : ℚ) / 2

end

end A228188.P17223705052684345547

/-! ## A228188.P13473397630139470944

`C(A228191(n+1)+1, 2)`
-/

namespace A228188.P13473397630139470944
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A228191 (n + 1) + 1).toNat 2

end

end A228188.P13473397630139470944

/-! ## A228188.P1921686347638013039

`C(∩[A179782(n+1), A046831(n+2)], 2)`
-/

namespace A228188.P1921686347638013039
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179782 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046831 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n) 2

end

end A228188.P1921686347638013039

/-! ## A228188.P6792542748328503569

`C(A067270(n+3), A067293(A067284(n+3)))`
-/

namespace A228188.P6792542748328503569
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A067270 (n + 3)).toNat (A067293 (A067284 (n + 3)).toNat).toNat

end

end A228188.P6792542748328503569

/-!
# A228189: Volume of right circular cone (rounded down) with the diameter of base and height equal to n.

The programs for A228189, the canonical program `A228189.P3518099185761291124` is in `Seq.B000.C037`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A228189 has offset 1).

The definition of A228189 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A228189.P3518099185761291124

`floor(π*(n+1)^3/12)`

The canonical program, it is in `Seq.B000.C037`.
-/

namespace A228189

/-- `floor(π*(n+1)^3/12)` -/
def P3518099185761291124.Spec : Prop :=
  ∀ n, P3518099185761291124.a n = A228189 (n + 1)

theorem P3518099185761291124.correct : P3518099185761291124.Spec := by
  intro n
  simp only [A228189, Nat.add_sub_cancel]

end A228189

/-! ## A228189.P4017102463514991942

`and(-2, A228272(n+1))/2`
-/

namespace A228189.P4017102463514991942
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.land (-2) (A228272 (n + 1)) : ℚ) / 2

end

end A228189.P4017102463514991942

namespace A228189

/-- `and(-2, A228272(n+1))/2` -/
def P4017102463514991942.Spec : Prop :=
  ∀ n, P4017102463514991942.a n = (A228189 (n + 1) : ℚ)

end A228189

/-! ## A228189.P283307474671910129

`A004526(A228272(n+1))`
-/

namespace A228189.P283307474671910129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A228272 (n + 1)).toNat

end

end A228189.P283307474671910129

namespace A228189

/-- `A004526(A228272(n+1))` -/
def P283307474671910129.Spec : Prop :=
  ∀ n, P283307474671910129.a n = A228189 (n + 1)

end A228189

/-! ## A228189.P1970560835888126327

`A152467(A228391(n+1))`
-/

namespace A228189.P1970560835888126327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152467 (A228391 (n + 1)).toNat

end

end A228189.P1970560835888126327

namespace A228189

/-- `A152467(A228391(n+1))` -/
def P1970560835888126327.Spec : Prop :=
  ∀ n, P1970560835888126327.a n = A228189 (n + 1)

end A228189

/-! ## A228189.P1014734579877928051

`A342696(A114378(n+1))`
-/

namespace A228189.P1014734579877928051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342696 (A114378 (n + 1)).toNat

end

end A228189.P1014734579877928051

namespace A228189

/-- `A342696(A114378(n+1))` -/
def P1014734579877928051.Spec : Prop :=
  ∀ n, P1014734579877928051.a n = A228189 (n + 1)

end A228189

/-!
# A228190: a(n) = sum_{i=1..n} prime(i) + product_{i=1..n} prime(i).

The programs for A228190, there is no canonical definition to state claims against.
-/

/-! ## A228190.P10974318485256992066

`A002110(n+1)+∑[eq[1, ∑{e}[n, #]]]`
-/

namespace A228190.P10974318485256992066
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f4 n), Nat.factorization (f4 n) p

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002110 (n + 1) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A228190.P10974318485256992066

/-! ## A228190.P16175243597663225684

`A352002(1+n)+A007504(n)`
-/

namespace A228190.P16175243597663225684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352002 (1 + n) + A007504 n

end

end A228190.P16175243597663225684

/-! ## A228190.P9695587916732172913

`A007504(1+n)+A002110(n+1)`
-/

namespace A228190.P9695587916732172913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 (1 + n) + A002110 (n + 1)

end

end A228190.P9695587916732172913

/-! ## A228190.P6126654510708252619

`A057588(n+1)+A014284(n+2)`
-/

namespace A228190.P6126654510708252619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057588 (n + 1) + A014284 (n + 2)

end

end A228190.P6126654510708252619

/-! ## A228190.P8118835190264218521

`Δ[A143293(n)]+∑[A000040(n+1)]`
-/

namespace A228190.P8118835190264218521
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143293 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + ∑ j ∈ Finset.range (n + 1), f2 j

end

end A228190.P8118835190264218521

/-! ## A228190.P1704143083120701649

`A007504(n+1)+∏[Δ[A007504(n)]]`
-/

namespace A228190.P1704143083120701649
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 (n + 1) + ∏ j ∈ Finset.range (n + 1), f1 j

end

end A228190.P1704143083120701649

/-! ## A228190.P17603845798453163080

`A002110(n+1)+∑[p?[A001057(n)]]`
-/

namespace A228190.P17603845798453163080
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001057 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002110 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A228190.P17603845798453163080

/-! ## A228190.P12403828886855250120

`A002110(n+1)+∑[A000040(n+1)]`
-/

namespace A228190.P12403828886855250120
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002110 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A228190.P12403828886855250120

/-! ## A228190.P3769001328519739024

`A002110(n+1)+∑[A008578(n+2)]`
-/

namespace A228190.P3769001328519739024
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002110 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A228190.P3769001328519739024

/-! ## A228190.P4128246332843783183

`A007504(n+1)+∏[A000040(n+1)]`
-/

namespace A228190.P4128246332843783183
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 (n + 1) + ∏ j ∈ Finset.range (n + 1), f1 j

end

end A228190.P4128246332843783183

/-!
# A228191: a(n) is the smallest number m such that the m-th triangular number ends in n zeros.

The programs for A228191, there is no canonical definition to state claims against.
-/

/-! ## A228191.P15126823677302663397

`A067270(n+3)-A051953(A033844(n))`
-/

namespace A228191.P15126823677302663397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067270 (n + 3) - A051953 (A033844 n).toNat

end

end A228191.P15126823677302663397

/-! ## A228191.P5990192119272185193

`A067270(n+3)-A053865(A067260(n+1))`
-/

namespace A228191.P5990192119272185193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067270 (n + 3) - A053865 (A067260 (n + 1)).toNat

end

end A228191.P5990192119272185193

/-! ## A228191.P9593238222590934402

`A067270(n+3)-A069288(A362957(n+1))`
-/

namespace A228191.P9593238222590934402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067270 (n + 3) - A069288 (A362957 (n + 1)).toNat

end

end A228191.P9593238222590934402

/-! ## A228191.P17748967588931579211

`A067270(n+3)-A318360(A349461(n+2))`
-/

namespace A228191.P17748967588931579211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067270 (n + 3) - A318360 (A349461 (n + 2)).toNat

end

end A228191.P17748967588931579211

/-! ## A228191.P7904239294115210788

`A067270(n+3)-A063994(A000079(n+3))`
-/

namespace A228191.P7904239294115210788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067270 (n + 3) - A063994 (A000079 (n + 3)).toNat

end

end A228191.P7904239294115210788

/-!
# A228192: a(n) = A001850(n^2), where A001850 forms the central Delannoy numbers.

The programs for A228192, the canonical program `A228192.P1282458228068176169` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A228192 has offset 0).

The definition of A228192 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A001850(n²)` (program `A228192.P1282458228068176169`, by `A228192.P1282458228068176169.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A228192.P4298448737167731565

`∑{#}[n², C(n², #)*C(n²+#, #)]`
-/

namespace A228192.P4298448737167731565
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose (n ^ 2) k * Nat.choose (n ^ 2 + k) k

end

end A228192.P4298448737167731565

namespace A228192

/-- `∑{#}[n², C(n², #)*C(n²+#, #)]` -/
def P4298448737167731565.Spec : Prop :=
  ∀ n, (P4298448737167731565.a n : ℤ) = A228192 n

end A228192

/-! ## A228192.P1282458228068176169

`A001850(n²)`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A228192

/-- `A001850(n²)` -/
def P1282458228068176169.Spec : Prop :=
  ∀ n, P1282458228068176169.a n = A228192 n

theorem P1282458228068176169.correct : P1282458228068176169.Spec := by
  intro n
  simp only [A228192]

end A228192

/-! ## A228192.P12570954948102256295

`A026003(2*n²)`
-/

namespace A228192.P12570954948102256295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026003 (2 * n ^ 2)

end

end A228192.P12570954948102256295

namespace A228192

/-- `A026003(2*n²)` -/
def P12570954948102256295.Spec : Prop :=
  ∀ n, P12570954948102256295.a n = A228192 n

end A228192

/-!
# A228194: Sum of lengths of longest contiguous subsequences with the same value over all s in {1,...,n}^n.

The programs for A228194, there is no canonical definition to state claims against.
-/

/-! ## A228194.P12107709482062260632

`∑{#}[n-1, (#+1)*A228154(C(n, 2)+#+1)]`
-/

namespace A228194.P12107709482062260632
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (k + 1 : ℤ) * A228154 (Nat.choose n 2 + (k + 1))

end

end A228194.P12107709482062260632

/-! ## A228194.P12007646527236742443

`A228250(∑[4*n])`
-/

namespace A228194.P12007646527236742443
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228250 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A228194.P12007646527236742443

/-! ## A228194.P15110904700526300518

`record[A228250(xor(1, A008818(n)))]`
-/

namespace A228194.P15110904700526300518
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228250 (Int.xor 1 (A008818 n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A228194.P15110904700526300518

/-! ## A228194.P18416615873701243868

`record[A228250(n*A003982(n))]`
-/

namespace A228194.P18416615873701243868
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228250 ((n : ℤ) * A003982 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A228194.P18416615873701243868

/-!
# A228197: Number of n-edge ordered trees with bicolored boundary edges.

The programs for A228197, the canonical program `A228197.P17697013685017105407` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A228197 has offset 0).

The definition of A228197 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 167 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A228197.P17697013685017105407

`A126966(n)+A068551(n)`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A228197

/-- `A126966(n)+A068551(n)` -/
def P17697013685017105407.Spec : Prop :=
  ∀ n, P17697013685017105407.a n = A228197 n

theorem P17697013685017105407.correct : P17697013685017105407.Spec := by
  intro n
  simp only [A228197]

end A228197

/-! ## A228197.P8632751593787140598

`4^n+A000984(n)-A082590(n)`
-/

namespace A228197.P8632751593787140598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 ^ n : ℤ) + (A000984 n - A082590 n)

end

end A228197.P8632751593787140598

namespace A228197

/-- `4^n+A000984(n)-A082590(n)` -/
def P8632751593787140598.Spec : Prop :=
  ∀ n, P8632751593787140598.a n = A228197 n

/-- Found by the tactic `unfold_references`. -/
theorem P8632751593787140598.correct : P8632751593787140598.Spec := by
  intro n
  simp only [A228197, Nat.add_sub_cancel, A228197.P8632751593787140598.a, A228197.P17697013685017105407.a, A000984, A000984.P7946844122574426130.a, A068551, A068551.P9885926519989286116.a, A082590, A082590.P7859453275478296131.f1, A082590.P7859453275478296131.a, A126966, A126966.P12794021674090702556.a, A028329, A028329.P2723209719397665586.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A228197

/-! ## A228197.P1417725470492577472

`4*a(n-1)+A002420(n)-A126966(n)` with `a(0)=1`
-/

namespace A228197.P1417725470492577472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  4 * a (n - 1) + A002420 n - A126966 n

end

end A228197.P1417725470492577472

namespace A228197

/-- `4*a(n-1)+A002420(n)-A126966(n)` -/
def P1417725470492577472.Spec : Prop :=
  ∀ n, P1417725470492577472.a n = A228197 n

end A228197

/-! ## A228197.P15912878387558276750

`A126966(n)+A247281(n)-A286033(n+1)`
-/

namespace A228197.P15912878387558276750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126966 n + (A247281 n - A286033 (n + 1))

end

end A228197.P15912878387558276750

namespace A228197

/-- `A126966(n)+A247281(n)-A286033(n+1)` -/
def P15912878387558276750.Spec : Prop :=
  ∀ n, P15912878387558276750.a n = A228197 n

end A228197

/-! ## A228197.P13833971834209097735

`A000079(n)²+A001405(2*n)-A082590(n)`
-/

namespace A228197.P13833971834209097735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n ^ 2 + (A001405 (2 * n) - A082590 n)

end

end A228197.P13833971834209097735

namespace A228197

/-- `A000079(n)²+A001405(2*n)-A082590(n)` -/
def P13833971834209097735.Spec : Prop :=
  ∀ n, P13833971834209097735.a n = A228197 n

end A228197

/-! ## A228197.P9617218441745546825

`A000079(2*n)+A001405(2*n)-A082590(n)`
-/

namespace A228197.P9617218441745546825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (2 * n) + (A001405 (2 * n) - A082590 n)

end

end A228197.P9617218441745546825

namespace A228197

/-- `A000079(2*n)+A001405(2*n)-A082590(n)` -/
def P9617218441745546825.Spec : Prop :=
  ∀ n, P9617218441745546825.a n = A228197 n

end A228197

/-!
# A228198: Smallest of five consecutive primes whose sum is not a prime.

The programs for A228198, the canonical program `A228198.P4684972850257953238` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A228198 has offset 1).

The definition of A228198 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1126 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A228198.P4684972850257953238

`p?[A006093(n+1)+A005171(A034964(n+1))]`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A228198

/-- `p?[A006093(n+1)+A005171(A034964(n+1))]` -/
def P4684972850257953238.Spec : Prop :=
  ∀ n, P4684972850257953238.a n = A228198 (n + 1)

theorem P4684972850257953238.correct : P4684972850257953238.Spec := by
  intro n
  simp only [A228198, Nat.add_sub_cancel]

end A228198

/-! ## A228198.P16195787474581412151

`A000040(record[(n+1)*A005171(A034964(n+1))])`
-/

namespace A228198.P16195787474581412151
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A005171 (A034964 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A228198.P16195787474581412151

namespace A228198

/-- `A000040(record[(n+1)*A005171(A034964(n+1))])` -/
def P16195787474581412151.Spec : Prop :=
  ∀ n, P16195787474581412151.a n = A228198 (n + 1)

end A228198

/-! ## A228198.P745035547736134015

`p?[A008864(n+1)-A005171(A034964(n+1))]`
-/

namespace A228198.P745035547736134015
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008864 (n + 1) - A005171 (A034964 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A228198.P745035547736134015

namespace A228198

/-- `p?[A008864(n+1)-A005171(A034964(n+1))]` -/
def P745035547736134015.Spec : Prop :=
  ∀ n, P745035547736134015.a n = A228198 (n + 1)

end A228198

/-! ## A228198.P3674304952174108312

`p?[A000040(n+1)*A005171(A034964(n+1))]`
-/

namespace A228198.P3674304952174108312
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) * A005171 (A034964 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A228198.P3674304952174108312

namespace A228198

/-- `p?[A000040(n+1)*A005171(A034964(n+1))]` -/
def P3674304952174108312.Spec : Prop :=
  ∀ n, P3674304952174108312.a n = A228198 (n + 1)

end A228198

/-! ## A228198.P8857868095880301798

`record[A005171(A034964(n+1))*A008578(n+2)]`
-/

namespace A228198.P8857868095880301798
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005171 (A034964 (n + 1)).toNat * A008578 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A228198.P8857868095880301798

namespace A228198

/-- `record[A005171(A034964(n+1))*A008578(n+2)]` -/
def P8857868095880301798.Spec : Prop :=
  ∀ n, P8857868095880301798.a n = A228198 (n + 1)

end A228198

/-!
# A228199: Smallest of 7 consecutive primes whose sum is not a prime.

The programs for A228199, there is no canonical definition to state claims against.
-/

/-! ## A228199.P10665258172965803611

`eq[A018783(n), A136762(A023895(n))]`
-/

namespace A228199.P10665258172965803611
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018783 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136762 (A023895 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A228199.P10665258172965803611

/-! ## A228199.P11787474582261580825

`eq[A074206(n), A088534(A331913(n+1))]`
-/

namespace A228199.P11787474582261580825
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074206 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088534 (A331913 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A228199.P11787474582261580825

/-! ## A228199.P310641493076017337

`eq[A117677(n+1), A219347(A019565(n))]+1`
-/

namespace A228199.P310641493076017337
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117677 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219347 (A019565 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A228199.P310641493076017337

/-! ## A228199.P17008589012382955110

`lt[A003415(n), A212172(A373329(2*(n+1)))]`
-/

namespace A228199.P17008589012382955110
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212172 (A373329 (2 * (n + 1))).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A228199.P17008589012382955110

/-! ## A228199.P8166160687847339635

`A000040(lt[A239537(2*(n+2)), A144677(2*n+3)])`
-/

namespace A228199.P8166160687847339635
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239537 (2 * (n + 2))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144677 (2 * n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A228199.P8166160687847339635

