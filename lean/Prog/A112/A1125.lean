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
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C041
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C048
import Seq.B000.C050
import Seq.B000.C052
import Seq.B000.C053
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C003
import Seq.B001.C005
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C009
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
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C004
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C000
import Seq.B006.C001
import Seq.B006.C002
import Seq.B007.C000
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
import Tactics.offset_window_closers
import Tactics.offset_window_closers_references
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A112500: Triangle of column sequences with a certain o.g.f. pattern.

The programs for A112500, there is no canonical definition to state claims against.
-/

/-! ## A112500.P7988202503854571910

`A168287(n)+A016346(A107635(n))`
-/

namespace A112500.P7988202503854571910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168287 n + A016346 (A107635 n).toNat

end

end A112500.P7988202503854571910

/-! ## A112500.P7868602729465893254

`A168287(n)-A025465(A000129(n))`
-/

namespace A112500.P7868602729465893254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168287 n - A025465 (A000129 n).toNat

end

end A112500.P7868602729465893254

/-! ## A112500.P2661086582652198724

`A168287(n)-A102683(A002940(n+1))`
-/

namespace A112500.P2661086582652198724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168287 n - A102683 (A002940 (n + 1)).toNat

end

end A112500.P2661086582652198724

/-!
# A112501: Row sums of triangle A112500.

The programs for A112501, there is no canonical definition to state claims against.
-/

/-! ## A112501.P6933965789499905424

`A364272(A241466(n+2))+A297196(n+2)`
-/

namespace A112501.P6933965789499905424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364272 (A241466 (n + 2)).toNat + A297196 (n + 2)

end

end A112501.P6933965789499905424

/-! ## A112501.P2698098430386090872

`∑[A226190(A209801(n))]`
-/

namespace A112501.P2698098430386090872
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226190 (A209801 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A112501.P2698098430386090872

/-!
# A112502: Third column of triangle A112500.

The programs for A112502, the canonical program `A112502.P1019428407983730079` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A112502 has offset 0).

The definition of A112502 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 207 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A112502.P1019428407983730079

`∑[∑[∑[A066810(2+n)]]]`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A112502

/-- `∑[∑[∑[A066810(2+n)]]]` -/
def P1019428407983730079.Spec : Prop :=
  ∀ n, P1019428407983730079.a n = A112502 n

theorem P1019428407983730079.correct : P1019428407983730079.Spec := by
  intro n
  simp only [A112502]

end A112502

/-! ## A112502.P8025047486720088265

`A222993(n)+a(n-1)` with `a(0)=1`
-/

namespace A112502.P8025047486720088265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A222993 n + a (n - 1)

end

end A112502.P8025047486720088265

namespace A112502

/-- `A222993(n)+a(n-1)` -/
def P8025047486720088265.Spec : Prop :=
  ∀ n, P8025047486720088265.a n = A112502 n

end A112502

/-! ## A112502.P7321570194348671085

`A045889(n)+3*a(n-1)` with `a(0)=1`
-/

namespace A112502.P7321570194348671085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A045889 n + 3 * a (n - 1)

end

end A112502.P7321570194348671085

namespace A112502

/-- `A045889(n)+3*a(n-1)` -/
def P7321570194348671085.Spec : Prop :=
  ∀ n, P7321570194348671085.a n = A112502 n

end A112502

/-! ## A112502.P3151762128208116656

`∑[A222993(n%(2*a(n-1)))]` with `a(0)=1`
-/

namespace A112502.P3151762128208116656
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A222993 (Int.tmod (n : ℤ) (2 * f1 (n - 1))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A112502.P3151762128208116656

namespace A112502

/-- `∑[A222993(n%(2*a(n-1)))]` -/
def P3151762128208116656.Spec : Prop :=
  ∀ n, P3151762128208116656.a n = A112502 n

end A112502

/-! ## A112502.P9444021870000445718

`∑[A353047(n+5)/12]`
-/

namespace A112502.P9444021870000445718
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A353047 (n + 5) : ℚ) / 12

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A112502.P9444021870000445718

namespace A112502

/-- `∑[A353047(n+5)/12]` -/
def P9444021870000445718.Spec : Prop :=
  ∀ n, P9444021870000445718.a n = (A112502 n : ℚ)

end A112502

/-!
# A112503: Fourth column of triangle A112500.

The programs for A112503, there is no canonical definition to state claims against.
-/

/-! ## A112503.P3040522024953730734

`A112500(∑[n+3]+6)`
-/

namespace A112503.P3040522024953730734
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112500 (∑ j ∈ Finset.range (n + 1), f1 j + 6)

end

end A112503.P3040522024953730734

/-!
# A112504: Fifth column of triangle A112500.

The programs for A112504, there is no canonical definition to state claims against.
-/

/-! ## A112504.P16069198727657309499

`A112500(A155212(n)+12)`
-/

namespace A112504.P16069198727657309499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112500 (A155212 n + 12).toNat

end

end A112504.P16069198727657309499

/-!
# A112505: Number of primitive prime factors of 10^n-1.

The programs for A112505, there is no canonical definition to state claims against.
-/

/-! ## A112505.P17955392777414223324

`∑{d}[n+1, A008683(#)*A102347((n+1)/#)]`
-/

namespace A112505.P17955392777414223324
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008683 d * A102347 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A112505.P17955392777414223324

/-! ## A112505.P10657178918193299181

`runs[A046108(1+n)]`
-/

namespace A112505.P10657178918193299181
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046108 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A112505.P10657178918193299181

/-! ## A112505.P14611187496694817224

`floor(log2(A064126(1+n)))`
-/

namespace A112505.P14611187496694817224
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (A064126 (1 + n)).toNat

end

end A112505.P14611187496694817224

/-! ## A112505.P5652204518518065030

`∑{e}[A064126(n+1), #]`
-/

namespace A112505.P5652204518518065030
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064126 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A112505.P5652204518518065030

/-! ## A112505.P8757343329771599760

`A000523(A064126(n+1))`
-/

namespace A112505.P8757343329771599760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000523 (A064126 (n + 1)).toNat

end

end A112505.P8757343329771599760

/-! ## A112505.P15468850662563473456

`∑{d}[A064126(n+1), A001221(#)]`
-/

namespace A112505.P15468850662563473456
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064126 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A001221 d

end

end A112505.P15468850662563473456

/-! ## A112505.P11480584781059656216

`A001222(A064126(n+1)²)/2`
-/

namespace A112505.P11480584781059656216
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001222 (A064126 (n + 1) ^ 2).toNat : ℚ) / 2

end

end A112505.P11480584781059656216

/-!
# A112508: Counts the objects described in A047969 and A089246 when grouped by minimum part. (Row sums give A047970).

The programs for A112508, there is no canonical definition to state claims against.
-/

/-! ## A112508.P14327736494967092281

`A112532(col(n))`
-/

namespace A112508.P14327736494967092281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112532 (SequenceMachineLib.triCol n)

end

end A112508.P14327736494967092281

/-! ## A112508.P11267016988670073679

`row(A356394(col(n)))`
-/

namespace A112508.P11267016988670073679
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (A356394 (SequenceMachineLib.triCol n)).toNat

end

end A112508.P11267016988670073679

/-! ## A112508.P9829726679872333007

`A399106(col(n)^col(n))`
-/

namespace A112508.P9829726679872333007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399106 (SequenceMachineLib.triCol n ^ SequenceMachineLib.triCol n)

end

end A112508.P9829726679872333007

/-! ## A112508.P2080003298740226026

`A148941(n-C(∑[char[∑[n]]], 2))`
-/

namespace A112508.P2080003298740226026
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A148941 (n - Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j) 2)

end

end A112508.P2080003298740226026

/-! ## A112508.P15485477259155462548

`A050253(2*(n-C(∑[char[∑[n]]], 2)))`
-/

namespace A112508.P15485477259155462548
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050253 (2 * ((n : ℤ) - (Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j) 2 : ℤ))).toNat

end

end A112508.P15485477259155462548

/-!
# A112509: Maximum number of numbers represented by substrings of an n-bit number's binary representation.

The programs for A112509, there is no canonical definition to state claims against.
-/

/-! ## A112509.P8061215586955792718

`∑[1+n]-A156023(n+1)`
-/

namespace A112509.P8061215586955792718
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A156023 (n + 1)

end

end A112509.P8061215586955792718

/-! ## A112509.P8313544426135821397

`ceil(A156022(n+1)+abs(sin(n)))`
-/

namespace A112509.P8313544426135821397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A156022 (n + 1) : ℝ) + |Real.sin (n : ℝ)|⌉

end

end A112509.P8313544426135821397

/-! ## A112509.P18112657051392879193

`A065475(A156022(1+n))`
-/

namespace A112509.P18112657051392879193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065475 (A156022 (1 + n)).toNat

end

end A112509.P18112657051392879193

/-! ## A112509.P18313090252057231960

`A181440(A156022(n+1)+1)`
-/

namespace A112509.P18313090252057231960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181440 (A156022 (n + 1) + 1).toNat

end

end A112509.P18313090252057231960

/-! ## A112509.P8536710270976699955

`A156022(n+1)+A057427(n)`
-/

namespace A112509.P8536710270976699955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156022 (n + 1) + A057427 n

end

end A112509.P8536710270976699955

/-! ## A112509.P9242384638303057797

`A178334(n)+A156022(n+1)`
-/

namespace A112509.P9242384638303057797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178334 n + A156022 (n + 1)

end

end A112509.P9242384638303057797

/-! ## A112509.P16400908160565013368

`A156022(n+1)-A057428(n)`
-/

namespace A112509.P16400908160565013368
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156022 (n + 1) - A057428 n

end

end A112509.P16400908160565013368

/-! ## A112509.P1936742467820090319

`A211666(n+1)+A156022(n+1)`
-/

namespace A112509.P1936742467820090319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211666 (n + 1) + A156022 (n + 1)

end

end A112509.P1936742467820090319

/-! ## A112509.P3259803313442015045

`A134869(n+1)-A156024(n+1)`
-/

namespace A112509.P3259803313442015045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134869 (n + 1) - A156024 (n + 1)

end

end A112509.P3259803313442015045

/-! ## A112509.P3662127193727333615

`A156022(n+1)+A156024(n+1)-A156023(n+1)`
-/

namespace A112509.P3662127193727333615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156022 (n + 1) + (A156024 (n + 1) - A156023 (n + 1))

end

end A112509.P3662127193727333615

/-!
# A112510: Least n-bit number whose binary representation's substrings represent the maximal number (A112509(n)) of distinct integers.

The programs for A112510, there is no canonical definition to state claims against.
-/

/-! ## A112510.P10360412677439303677

`and(-2, A292924(A156022(n+1)))`
-/

namespace A112510.P10360412677439303677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-2) (A292924 (A156022 (n + 1)).toNat)

end

end A112510.P10360412677439303677

/-! ## A112510.P14931317076560757887

`A292924(A156022(n+1))-A000007(n)`
-/

namespace A112510.P14931317076560757887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292924 (A156022 (n + 1)).toNat - A000007 n

end

end A112510.P14931317076560757887

/-! ## A112510.P7399869961331084602

`A057427(n)*A292924(A156022(n+1))`
-/

namespace A112510.P7399869961331084602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n * A292924 (A156022 (n + 1)).toNat

end

end A112510.P7399869961331084602

/-! ## A112510.P14087614129632425529

`A292924(A156022(n+1))%A053209(n)`
-/

namespace A112510.P14087614129632425529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A292924 (A156022 (n + 1)).toNat) (A053209 n)

end

end A112510.P14087614129632425529

/-! ## A112510.P3754173442040976682

`char[A007318(n)]*A292924(A156022(n+1))`
-/

namespace A112510.P3754173442040976682
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A292924 (A156022 (n + 1)).toNat

end

end A112510.P3754173442040976682

/-!
# A112511: Greatest n-bit number whose binary representation's substrings represent the maximal number (A112509(n)) of distinct integers.

The programs for A112511, there is no canonical definition to state claims against.
-/

/-! ## A112511.P14065964632667569434

`A026819(A037568(n+1)-1)`
-/

namespace A112511.P14065964632667569434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026819 (A037568 (n + 1) - 1).toNat

end

end A112511.P14065964632667569434

/-! ## A112511.P2394472060288351746

`A046155(A037568(n+1)-1)`
-/

namespace A112511.P2394472060288351746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046155 (A037568 (n + 1) - 1).toNat

end

end A112511.P2394472060288351746

/-! ## A112511.P8979633672356195200

`A175949(A049962(n+1))`
-/

namespace A112511.P8979633672356195200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175949 (A049962 (n + 1)).toNat

end

end A112511.P8979633672356195200

/-!
# A112513: Same as A063850, Say what you see in previous term, but starting with 3.

The programs for A112513, there is no canonical definition to state claims against.
-/

/-! ## A112513.P437428372197965396

`A118628(n+1)+A097599(n!)`
-/

namespace A112513.P437428372197965396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118628 (n + 1) + A097599 (Nat.factorial n)

end

end A112513.P437428372197965396

/-!
# A112514: Say what you see in previous term, same as A063850 but starting with 4.

The programs for A112514, there is no canonical definition to state claims against.
-/

/-! ## A112514.P17427593628058976918

`A112515(n+1)-A000120(A000302(n))`
-/

namespace A112514.P17427593628058976918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112515 (n + 1) - A000120 (A000302 n).toNat

end

end A112514.P17427593628058976918

/-!
# A112515: Say what you see in previous term, same as A063850 but starting with 5.

The programs for A112515, there is no canonical definition to state claims against.
-/

/-! ## A112515.P10973182595029918810

`A112514(∑[A255985(n)])+1`
-/

namespace A112515.P10973182595029918810
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255985 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112514 (∑ j ∈ Finset.range (n + 1), f1 j).toNat + 1

end

end A112515.P10973182595029918810

/-!
# A112517: Riordan array (1, x*(1+x)*(1-x*(1+x))).

The programs for A112517, there is no canonical definition to state claims against.
-/

/-! ## A112517.P2554751452557232508

`A178090(n)-A001222(A347811(n))`
-/

namespace A112517.P2554751452557232508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178090 n - A001222 (A347811 n).toNat

end

end A112517.P2554751452557232508

/-! ## A112517.P2562026831588701287

`A030216(A101030(n+2))-A001222(A347811(n))`
-/

namespace A112517.P2562026831588701287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030216 (A101030 (n + 2)).toNat - A001222 (A347811 n).toNat

end

end A112517.P2562026831588701287

/-! ## A112517.P9800990901035663556

`(A339207(A001222(2^n))%(n+3))%3-A001222(A347811(n))`
-/

namespace A112517.P9800990901035663556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Int.tmod (A339207 (A001222 (2 ^ n)).toNat) (n + 3 : ℤ)) 3 - A001222 (A347811 n).toNat

end

end A112517.P9800990901035663556

/-! ## A112517.P12417965702271387131

`2-A334968(A348210(n+2)²)`
-/

namespace A112517.P12417965702271387131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A334968 (A348210 (n + 2) ^ 2).toNat

end

end A112517.P12417965702271387131

/-! ## A112517.P13296533289296368014

`A147311(n)-A186746(A004468(n))`
-/

namespace A112517.P13296533289296368014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147311 n - A186746 (A004468 n).toNat

end

end A112517.P13296533289296368014

/-!
# A112518: Expansion of g.f. 1/(1 - x + 2*x^3 + x^4).

The programs for A112518, the canonical program `A112518.P14006129081556837613` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A112518 has offset 0).

The definition of A112518 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-x+2x^3+x^4))` (program `A112518.P14006129081556837613`, by `A112518.P14006129081556837613.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A112518.P14006129081556837613

`ogf(1/(1-x+2x^3+x^4))`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A112518

/-- `ogf(1/(1-x+2x^3+x^4))` -/
def P14006129081556837613.Spec : Prop :=
  ∀ n, P14006129081556837613.a n = A112518 n

theorem P14006129081556837613.correct : P14006129081556837613.Spec := by
  intro n
  simp only [A112518]

end A112518

/-! ## A112518.P3797118926562142130

`a(n-1)-2*a(n-3)-a(n-4)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=-1`
-/

namespace A112518.P3797118926562142130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1, -1] fun n a =>
  a (n - 1) - 2 * a (n - 3) - a (n - 4)

end

end A112518.P3797118926562142130

namespace A112518

/-- `a(n-1)-2*a(n-3)-a(n-4)` -/
def P3797118926562142130.Spec : Prop :=
  ∀ n, P3797118926562142130.a n = A112518 n

/-- Found by the tactic `generating_function`. -/
theorem P3797118926562142130.correct : P3797118926562142130.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A112518, Nat.add_sub_cancel, A112518.P3797118926562142130.a, A112518.P14006129081556837613.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A112518

/-!
# A112519: Riordan array (1, x*c(x)*c(-x*c(x))), c(x) the g.f. of A000108.

The programs for A112519, there is no canonical definition to state claims against.
-/

/-! ## A112519.P8315148357339790628

`A002487(A156788(n)^A320955(n))`
-/

namespace A112519.P8315148357339790628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002487 (SequenceMachineLib.roundAway ((A156788 n : ℚ) ^ (A320955 n : ℤ))).toNat

end

end A112519.P8315148357339790628

/-! ## A112519.P17202903537277418943

`or(A281442(n), A321411(A026758(n)))`
-/

namespace A112519.P17202903537277418943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A281442 n) (A321411 (A026758 n).toNat)

end

end A112519.P17202903537277418943

/-! ## A112519.P14729972138459024649

`A023416(A025581(n)^A318754(n+1))`
-/

namespace A112519.P14729972138459024649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023416 (SequenceMachineLib.roundAway ((A025581 n : ℚ) ^ (A318754 (n + 1) : ℤ))).toNat

end

end A112519.P14729972138459024649

/-! ## A112519.P13619496884674086177

`A259100(A058710(n+1))`
-/

namespace A112519.P13619496884674086177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259100 (A058710 (n + 1)).toNat

end

end A112519.P13619496884674086177

/-! ## A112519.P12073336930463771872

`A328081(A393142(n+1))`
-/

namespace A112519.P12073336930463771872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328081 (A393142 (n + 1)).toNat

end

end A112519.P12073336930463771872

/-!
# A112521: Sequence related to NOR bracketings.

The programs for A112521, there is no canonical definition to state claims against.
-/

/-! ## A112521.P16339327201189613649

`n*A055392(A028310(n))`
-/

namespace A112521.P16339327201189613649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A055392 (A028310 n).toNat

end

end A112521.P16339327201189613649

/-! ## A112521.P14843623815757065330

`A055392(A065033(2*n))*n`
-/

namespace A112521.P14843623815757065330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055392 (A065033 (2 * n)).toNat * (n : ℤ)

end

end A112521.P14843623815757065330

/-! ## A112521.P6901776859875335316

`n*A055392(A000038(n)+n)`
-/

namespace A112521.P6901776859875335316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A055392 (A000038 n + (n : ℤ)).toNat

end

end A112521.P6901776859875335316

/-! ## A112521.P4358769100973410696

`n*A055392(gcd(n, A008706(n)))`
-/

namespace A112521.P4358769100973410696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A055392 (Int.gcd (n : ℤ) (A008706 n))

end

end A112521.P4358769100973410696

/-! ## A112521.P14636064325247198508

`n*A112519(A000124(n))`
-/

namespace A112521.P14636064325247198508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A112519 (A000124 n).toNat

end

end A112521.P14636064325247198508

/-! ## A112521.P7998474411813069247

`n*A055392(A193891(∑[n]))`
-/

namespace A112521.P7998474411813069247
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A055392 (A193891 (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A112521.P7998474411813069247

/-!
# A112522: Expansion of (1+3*x+14*x^2-10*x^3-10*x^4+16*x^5+15*x^6-15*x^7-2*x^8+4*x^9+8*x^10) / ((1+4*x^2)*(1-x^2+x^4)*(1+x^2)^2).

The programs for A112522, the canonical program `A112522.P8748412185959616913` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A112522 has offset 0).

The definition of A112522 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+3x+14x^2-10x^3-10x^4+16x^5+15x^6-15x^7-2x^8+4x^9+8x^10)/(1+5x^2+4x^4+x^6+5x^8+4x^10))` (program `A112522.P8748412185959616913`, by `A112522.P8748412185959616913.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A112522.P8748412185959616913

`ogf((1+3x+14x^2-10x^3-10x^4+16x^5+15x^6-15x^7-2x^8+4x^9+8x^10)/(1+5x^2+4x^4+x^6+5x^8+4x^10))`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A112522

/-- `ogf((1+3x+14x^2-10x^3-10x^4+16x^5+15x^6-15x^7-2x^8+4x^9+8x^10)/(1+5x^2+4x^4+x^6+5x^8+4x^10))` -/
def P8748412185959616913.Spec : Prop :=
  ∀ n, P8748412185959616913.a n = A112522 n

theorem P8748412185959616913.correct : P8748412185959616913.Spec := by
  intro n
  simp only [A112522]

end A112522

/-!
# A112523: Expansion of x*(1+3*x-4*x^2-5*x^3-4*x^6+4*x^5+3*x^4) / ((1+4*x^2)*(1+x^2)*(1-x^2+x^4)).

The programs for A112523, the canonical program `A112523.P9837410505506166677` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A112523 has offset 0).

The definition of A112523 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((x+3x^2-4x^3-5x^4+3x^5+4x^6-4x^7)/(1+4x^2+x^6+4x^8))` (program `A112523.P9837410505506166677`, by `A112523.P9837410505506166677.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A112523.P9837410505506166677

`ogf((x+3x^2-4x^3-5x^4+3x^5+4x^6-4x^7)/(1+4x^2+x^6+4x^8))`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A112523

/-- `ogf((x+3x^2-4x^3-5x^4+3x^5+4x^6-4x^7)/(1+4x^2+x^6+4x^8))` -/
def P9837410505506166677.Spec : Prop :=
  ∀ n, P9837410505506166677.a n = A112523 n

theorem P9837410505506166677.correct : P9837410505506166677.Spec := by
  intro n
  simp only [A112523]

end A112523

/-! ## A112523.P6535100202666777397

`(1-A033138(n+1))*A087960(n)`
-/

namespace A112523.P6535100202666777397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A033138 (n + 1)) * A087960 n

end

end A112523.P6535100202666777397

namespace A112523

/-- `(1-A033138(n+1))*A087960(n)` -/
def P6535100202666777397.Spec : Prop :=
  ∀ n, P6535100202666777397.a n = A112523 n

end A112523

/-! ## A112523.P9604972988801883448

`A004777(A000079(n))*A087960(n+2)`
-/

namespace A112523.P9604972988801883448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004777 (A000079 n).toNat * A087960 (n + 2)

end

end A112523.P9604972988801883448

namespace A112523

/-- `A004777(A000079(n))*A087960(n+2)` -/
def P9604972988801883448.Spec : Prop :=
  ∀ n, P9604972988801883448.a n = A112523 n

end A112523

/-!
# A112524: a(n) = a(n-1) + 2*n^2 with a(1) = 1.

The programs for A112524, the canonical program `A112524.P17556665395746600245` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A112524 has offset 1).

The definition of A112524 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+2*(n+1)²` (program `A112524.P17556665395746600245`, by `A112524.P17556665395746600245.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A112524.P16382268332792534017

`ogf((1+5x-3x^2+x^3)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A112524.P16382268332792534017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 5, -3, 1] [1, -4, 6, -4, 1] n

end

end A112524.P16382268332792534017

namespace A112524

/-- `ogf((1+5x-3x^2+x^3)/(1-4x+6x^2-4x^3+x^4))` -/
def P16382268332792534017.Spec : Prop :=
  ∀ n, P16382268332792534017.a n = A112524 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P16382268332792534017.correct : P16382268332792534017.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A112524, Nat.add_sub_cancel, A112524.P16382268332792534017.a, A112524.P17556665395746600245.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A112524

/-! ## A112524.P17556665395746600245

`a(n-1)+2*(n+1)²` with `a(0)=1`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A112524

/-- `a(n-1)+2*(n+1)²` -/
def P17556665395746600245.Spec : Prop :=
  ∀ n, (P17556665395746600245.a n : ℤ) = A112524 (n + 1)

theorem P17556665395746600245.correct : P17556665395746600245.Spec := by
  intro n
  simp only [A112524, Nat.add_sub_cancel]

end A112524

/-! ## A112524.P2189883607414322939

`(n+1)*(n+2)*(2*(n+1)+1)/3-1`
-/

namespace A112524.P2189883607414322939
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1) * (n + 2) * (2 * (n + 1) + 1) : ℚ) / 3 - 1

end

end A112524.P2189883607414322939

namespace A112524

/-- `(n+1)*(n+2)*(2*(n+1)+1)/3-1` -/
def P2189883607414322939.Spec : Prop :=
  ∀ n, P2189883607414322939.a n = (A112524 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P2189883607414322939.correct : P2189883607414322939.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A112524, Nat.add_sub_cancel, A112524.P2189883607414322939.a, A112524.P17556665395746600245.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A112524, Nat.add_sub_cancel, A112524.P2189883607414322939.a, A112524.P17556665395746600245.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A112524

/-! ## A112524.P17666177506173101361

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=1, a(1)=9, a(2)=27, a(3)=59`
-/

namespace A112524.P17666177506173101361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 9, 27, 59] fun n a =>
  4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) - a (n - 4)

end

end A112524.P17666177506173101361

namespace A112524

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P17666177506173101361.Spec : Prop :=
  ∀ n, P17666177506173101361.a n = A112524 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P17666177506173101361.correct : P17666177506173101361.Spec := by
  sequence_tactic Tactics.keepers_merged [A112524] [A112524.P17666177506173101361.a, A112524.P17556665395746600245.a] []

end A112524

/-! ## A112524.P15602251991709007827

`∑[∑[or(2, 4*n)]]-1`
-/

namespace A112524.P15602251991709007827
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 2 (4 * n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 1

end

end A112524.P15602251991709007827

namespace A112524

/-- `∑[∑[or(2, 4*n)]]-1` -/
def P15602251991709007827.Spec : Prop :=
  ∀ n, P15602251991709007827.a n = A112524 (n + 1)

end A112524

/-! ## A112524.P1371216585909510168

`∑[∑[xor(2, 4*n)]]-1`
-/

namespace A112524.P1371216585909510168
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 2 (4 * n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 1

end

end A112524.P1371216585909510168

namespace A112524

/-- `∑[∑[xor(2, 4*n)]]-1` -/
def P1371216585909510168.Spec : Prop :=
  ∀ n, P1371216585909510168.a n = A112524 (n + 1)

end A112524

/-! ## A112524.P1448951151855585050

`∑[∑[lcm(2, Δ[n²])]]-1`
-/

namespace A112524.P1448951151855585050
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 2 ((f3 (n + 1) : ℤ) - (f3 n : ℤ))

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 1

end

end A112524.P1448951151855585050

namespace A112524

/-- `∑[∑[lcm(2, Δ[n²])]]-1` -/
def P1448951151855585050.Spec : Prop :=
  ∀ n, P1448951151855585050.a n = A112524 (n + 1)

end A112524

/-! ## A112524.P15466024992813285460

`∑[record[2*(n-1)²]]-1`
-/

namespace A112524.P15466024992813285460
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ((n : ℤ) - 1) ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A112524.P15466024992813285460

namespace A112524

/-- `∑[record[2*(n-1)²]]-1` -/
def P15466024992813285460.Spec : Prop :=
  ∀ n, P15466024992813285460.a n = A112524 (n + 1)

end A112524

/-! ## A112524.P6373362093761601039

`∑[∑[record[xor(3, n)]-1]]-1`
-/

namespace A112524.P6373362093761601039
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 3 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n) : ℤ) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A112524.P6373362093761601039

namespace A112524

/-- `∑[∑[record[xor(3, n)]-1]]-1` -/
def P6373362093761601039.Spec : Prop :=
  ∀ n, P6373362093761601039.a n = A112524 (n + 1)

end A112524

/-! ## A112524.P9269730280967614985

`row(C(∑[∑[4*n+2]], 2))`
-/

namespace A112524.P9269730280967614985
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n + 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j) 2)

end

end A112524.P9269730280967614985

namespace A112524

/-- `row(C(∑[∑[4*n+2]], 2))` -/
def P9269730280967614985.Spec : Prop :=
  ∀ n, (P9269730280967614985.a n : ℤ) = A112524 (n + 1)

end A112524

/-! ## A112524.P15169644387892971794

`∑[∑[a(n-1)+4]]` with `a(0)=1, a(1)=7, a(2)=10`
-/

namespace A112524.P15169644387892971794
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 7, 10] fun n f2 =>
  f2 (n - 1) + 4

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A112524.P15169644387892971794

namespace A112524

/-- `∑[∑[a(n-1)+4]]` -/
def P15169644387892971794.Spec : Prop :=
  ∀ n, (P15169644387892971794.a n : ℤ) = A112524 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P15169644387892971794.correct : P15169644387892971794.Spec := by
  sequence_tactic Tactics.offset_window_closers [A112524] [A112524.P15169644387892971794.f2, A112524.P15169644387892971794.f1, A112524.P15169644387892971794.a, A112524.P17556665395746600245.a] []

end A112524

/-! ## A112524.P3790701203924418151

`∑[2*C(n+1, n)²]-1`
-/

namespace A112524.P3790701203924418151
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * Nat.choose (n + 1) n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 1

end

end A112524.P3790701203924418151

namespace A112524

/-- `∑[2*C(n+1, n)²]-1` -/
def P3790701203924418151.Spec : Prop :=
  ∀ n, P3790701203924418151.a n = A112524 (n + 1)

end A112524

/-! ## A112524.P9897832965032720045

`∑[∑[or(1, 4*n)]+n]+n`
-/

namespace A112524.P9897832965032720045
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (4 * n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + n

end

end A112524.P9897832965032720045

namespace A112524

/-- `∑[∑[or(1, 4*n)]+n]+n` -/
def P9897832965032720045.Spec : Prop :=
  ∀ n, (P9897832965032720045.a n : ℤ) = A112524 (n + 1)

end A112524

/-! ## A112524.P17510404273412732246

`∑[(n+1)²*ceil(atan(n+1))]`
-/

namespace A112524.P17510404273412732246
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) * ⌈Real.arctan (n + 1 : ℝ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A112524.P17510404273412732246

namespace A112524

/-- `∑[(n+1)²*ceil(atan(n+1))]` -/
def P17510404273412732246.Spec : Prop :=
  ∀ n, P17510404273412732246.a n = A112524 (n + 1)

end A112524

/-! ## A112524.P13943732843549109653

`Δ[(n+1)*(C(n+2, 3)-1)]`
-/

namespace A112524.P13943732843549109653
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * ((Nat.choose (n + 2) 3 : ℤ) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A112524.P13943732843549109653

namespace A112524

/-- `Δ[(n+1)*(C(n+2, 3)-1)]` -/
def P13943732843549109653.Spec : Prop :=
  ∀ n, P13943732843549109653.a n = A112524 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P13943732843549109653.correct : P13943732843549109653.Spec := by
  sequence_tactic Tactics.offset_window_closers [A112524] [A112524.P13943732843549109653.f1, A112524.P13943732843549109653.a, A112524.P17556665395746600245.a] []

end A112524

/-! ## A112524.P17831111564697625470

`∑[(n+1)²*ceil(acot(acot(n+1)))]`
-/

namespace A112524.P17831111564697625470
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) * ⌈SequenceMachineLib.acot (SequenceMachineLib.acot (n + 1 : ℝ))⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A112524.P17831111564697625470

namespace A112524

/-- `∑[(n+1)²*ceil(acot(acot(n+1)))]` -/
def P17831111564697625470.Spec : Prop :=
  ∀ n, P17831111564697625470.a n = A112524 (n + 1)

end A112524

/-! ## A112524.P16794271678998906502

`∑[gcd(2*(n+1)², C(2, n+2))]`
-/

namespace A112524.P16794271678998906502
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd (2 * (n + 1) ^ 2) (Nat.choose 2 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A112524.P16794271678998906502

namespace A112524

/-- `∑[gcd(2*(n+1)², C(2, n+2))]` -/
def P16794271678998906502.Spec : Prop :=
  ∀ n, (P16794271678998906502.a n : ℤ) = A112524 (n + 1)

end A112524

/-! ## A112524.P12563905604233497568

`xor(1, ∑[(n+2)*2*n]+2*n)`
-/

namespace A112524.P12563905604233497568
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 2) * (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (∑ j ∈ Finset.range (n + 1), f1 j + 2 * n)

end

end A112524.P12563905604233497568

namespace A112524

/-- `xor(1, ∑[(n+2)*2*n]+2*n)` -/
def P12563905604233497568.Spec : Prop :=
  ∀ n, (P12563905604233497568.a n : ℤ) = A112524 (n + 1)

end A112524

/-! ## A112524.P4655007988681230113

`∑[(n+1)*(n+1)*ceil(atan(n+1))]`
-/

namespace A112524.P4655007988681230113
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * ((n + 1 : ℤ) * ⌈Real.arctan (n + 1 : ℝ)⌉)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A112524.P4655007988681230113

namespace A112524

/-- `∑[(n+1)*(n+1)*ceil(atan(n+1))]` -/
def P4655007988681230113.Spec : Prop :=
  ∀ n, P4655007988681230113.a n = A112524 (n + 1)

end A112524

/-! ## A112524.P6603501835186390737

`(C(2*(n+2), 2*n+1)-2)/2`
-/

namespace A112524.P6603501835186390737
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((Nat.choose (2 * (n + 2)) (2 * n + 1) : ℤ) - 2 : ℚ) / 2

end

end A112524.P6603501835186390737

namespace A112524

/-- `(C(2*(n+2), 2*n+1)-2)/2` -/
def P6603501835186390737.Spec : Prop :=
  ∀ n, P6603501835186390737.a n = (A112524 (n + 1) : ℚ)

end A112524

/-!
# A112525: Expansion of 1/(1 - 100*x^2 - 100*x^3).

The programs for A112525, the canonical program `A112525.P2504760002879683094` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A112525 has offset 0).

The definition of A112525 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-100x^2-100x^3))` (program `A112525.P2504760002879683094`, by `A112525.P2504760002879683094.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A112525.P2504760002879683094

`ogf(1/(1-100x^2-100x^3))`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A112525

/-- `ogf(1/(1-100x^2-100x^3))` -/
def P2504760002879683094.Spec : Prop :=
  ∀ n, P2504760002879683094.a n = A112525 n

theorem P2504760002879683094.correct : P2504760002879683094.Spec := by
  intro n
  simp only [A112525]

end A112525

/-! ## A112525.P17715287824039513727

`gcd(1-n, floor(n/2))*A008833(10^n)`
-/

namespace A112525.P17715287824039513727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd (1 - (n : ℤ)) ⌊(n : ℚ) / 2⌋ : ℤ) * A008833 (10 ^ n)

end

end A112525.P17715287824039513727

namespace A112525

/-- `gcd(1-n, floor(n/2))*A008833(10^n)` -/
def P17715287824039513727.Spec : Prop :=
  ∀ n, P17715287824039513727.a n = A112525 n

end A112525

/-!
# A112526: Characteristic function for powerful numbers.

The programs for A112526, the canonical program `A112526.P14971334434262120700` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A112526 has offset 1).

The definition of A112526 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A112526.P14971334434262120700

`∑{d}[n+1, A005361(#)*A008683((n+1)/#)]`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A112526

/-- `∑{d}[n+1, A005361(#)*A008683((n+1)/#)]` -/
def P14971334434262120700.Spec : Prop :=
  ∀ n, P14971334434262120700.a n = A112526 (n + 1)

theorem P14971334434262120700.correct : P14971334434262120700.Spec := by
  intro n
  simp only [A112526, Nat.add_sub_cancel]

end A112526

/-! ## A112526.P9338361499408242023

`∏{e}[n+1, floor(atan(#))]`
-/

namespace A112526.P9338361499408242023
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), ⌊Real.arctan (Nat.factorization (f1 n) p : ℝ)⌋

end

end A112526.P9338361499408242023

namespace A112526

/-- `∏{e}[n+1, floor(atan(#))]` -/
def P9338361499408242023.Spec : Prop :=
  ∀ n, P9338361499408242023.a n = A112526 (n + 1)

end A112526

/-! ## A112526.P6099953842635029568

`char[n*∏{p}[n, #]-1]`
-/

namespace A112526.P6099953842635029568
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n * (∏ p ∈ Nat.primeFactors (f2 n), p) : ℕ) : ℤ) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A112526.P6099953842635029568

namespace A112526

/-- `char[n*∏{p}[n, #]-1]` -/
def P6099953842635029568.Spec : Prop :=
  ∀ n, (P6099953842635029568.a n : ℤ) = A112526 (n + 1)

end A112526

/-! ## A112526.P7505018031402027914

`ceil(sin(∏{e}[n+1, log(#)]))`
-/

namespace A112526.P7505018031402027914
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sin (∏ p ∈ Nat.primeFactors (f1 n), Real.log (Nat.factorization (f1 n) p : ℝ))⌉

end

end A112526.P7505018031402027914

namespace A112526

/-- `ceil(sin(∏{e}[n+1, log(#)]))` -/
def P7505018031402027914.Spec : Prop :=
  ∀ n, P7505018031402027914.a n = A112526 (n + 1)

end A112526

/-! ## A112526.P6117343829088247623

`round(atan(∏{e}[n+1, log2(#)]))`
-/

namespace A112526.P6117343829088247623
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.arctan (∏ p ∈ Nat.primeFactors (f1 n), Real.logb 2 (Nat.factorization (f1 n) p : ℝ)))

end

end A112526.P6117343829088247623

namespace A112526

/-- `round(atan(∏{e}[n+1, log2(#)]))` -/
def P6117343829088247623.Spec : Prop :=
  ∀ n, P6117343829088247623.a n = A112526 (n + 1)

end A112526

/-! ## A112526.P554377410694204795

`ceil(tanh(∏{e}[n+1, log(#)]))`
-/

namespace A112526.P554377410694204795
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.tanh (∏ p ∈ Nat.primeFactors (f1 n), Real.log (Nat.factorization (f1 n) p : ℝ))⌉

end

end A112526.P554377410694204795

namespace A112526

/-- `ceil(tanh(∏{e}[n+1, log(#)]))` -/
def P554377410694204795.Spec : Prop :=
  ∀ n, P554377410694204795.a n = A112526 (n + 1)

end A112526

/-! ## A112526.P5744608430720533359

`round(tanh(∏{e}[n+1, log2(#)]))`
-/

namespace A112526.P5744608430720533359
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.tanh (∏ p ∈ Nat.primeFactors (f1 n), Real.logb 2 (Nat.factorization (f1 n) p : ℝ)))

end

end A112526.P5744608430720533359

namespace A112526

/-- `round(tanh(∏{e}[n+1, log2(#)]))` -/
def P5744608430720533359.Spec : Prop :=
  ∀ n, P5744608430720533359.a n = A112526 (n + 1)

end A112526

/-! ## A112526.P8386683316653637223

`floor(tan(∏{e}[n+1, tanh(#)]))`
-/

namespace A112526.P8386683316653637223
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.tan (∏ p ∈ Nat.primeFactors (f1 n), Real.tanh (Nat.factorization (f1 n) p : ℝ))⌋

end

end A112526.P8386683316653637223

namespace A112526

/-- `floor(tan(∏{e}[n+1, tanh(#)]))` -/
def P8386683316653637223.Spec : Prop :=
  ∀ n, P8386683316653637223.a n = A112526 (n + 1)

end A112526

/-! ## A112526.P14482258434433760204

`floor(asin(∏{e}[n+1, tanh(#)]))`
-/

namespace A112526.P14482258434433760204
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.arcsin (∏ p ∈ Nat.primeFactors (f1 n), Real.tanh (Nat.factorization (f1 n) p : ℝ))⌋

end

end A112526.P14482258434433760204

namespace A112526

/-- `floor(asin(∏{e}[n+1, tanh(#)]))` -/
def P14482258434433760204.Spec : Prop :=
  ∀ n, P14482258434433760204.a n = A112526 (n + 1)

end A112526

/-! ## A112526.P1532662871123967471

`floor(sinh(∏{e}[n+1, tanh(#)]))`
-/

namespace A112526.P1532662871123967471
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sinh (∏ p ∈ Nat.primeFactors (f1 n), Real.tanh (Nat.factorization (f1 n) p : ℝ))⌋

end

end A112526.P1532662871123967471

namespace A112526

/-- `floor(sinh(∏{e}[n+1, tanh(#)]))` -/
def P1532662871123967471.Spec : Prop :=
  ∀ n, P1532662871123967471.a n = A112526 (n + 1)

end A112526

/-! ## A112526.P9678413385243085703

`∏{e}[n+1, (#+1)%#]`
-/

namespace A112526.P9678413385243085703
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1) % Nat.factorization (f1 n) p

end

end A112526.P9678413385243085703

namespace A112526

/-- `∏{e}[n+1, (#+1)%#]` -/
def P9678413385243085703.Spec : Prop :=
  ∀ n, (P9678413385243085703.a n : ℤ) = A112526 (n + 1)

end A112526

/-! ## A112526.P9109089998146475845

`∏{e}[n+1, 1-floor(1/#)]`
-/

namespace A112526.P9109089998146475845
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), (1 - ⌊1 / (Nat.factorization (f1 n) p : ℚ)⌋)

end

end A112526.P9109089998146475845

namespace A112526

/-- `∏{e}[n+1, 1-floor(1/#)]` -/
def P9109089998146475845.Spec : Prop :=
  ∀ n, P9109089998146475845.a n = A112526 (n + 1)

end A112526

/-! ## A112526.P7786433982011351257

`ceil(∏{e}[n+1, 1-1/#])`
-/

namespace A112526.P7786433982011351257
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈∏ p ∈ Nat.primeFactors (f1 n), (1 - 1 / (Nat.factorization (f1 n) p : ℚ))⌉

end

end A112526.P7786433982011351257

namespace A112526

/-- `ceil(∏{e}[n+1, 1-1/#])` -/
def P7786433982011351257.Spec : Prop :=
  ∀ n, P7786433982011351257.a n = A112526 (n + 1)

end A112526

/-! ## A112526.P10372276761429305185

`and(1, ∏{e}[n+1, #!+1])`
-/

namespace A112526.P10372276761429305185
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 (∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorial (Nat.factorization (f1 n) p) + 1))

end

end A112526.P10372276761429305185

namespace A112526

/-- `and(1, ∏{e}[n+1, #!+1])` -/
def P10372276761429305185.Spec : Prop :=
  ∀ n, (P10372276761429305185.a n : ℤ) = A112526 (n + 1)

end A112526

/-! ## A112526.P8888023053289919800

`C(2, ∑{e}[n+1, C(3, #²)])`
-/

namespace A112526.P8888023053289919800
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (∑ p ∈ Nat.primeFactors (f1 n), Nat.choose 3 (Nat.factorization (f1 n) p ^ 2))

end

end A112526.P8888023053289919800

namespace A112526

/-- `C(2, ∑{e}[n+1, C(3, #²)])` -/
def P8888023053289919800.Spec : Prop :=
  ∀ n, (P8888023053289919800.a n : ℤ) = A112526 (n + 1)

end A112526

/-! ## A112526.P17039638844415206395

`∏{p}[n+1, val(((n+1)/#)², n+1)]`
-/

namespace A112526.P17039638844415206395
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), SequenceMachineLib.valuation (SequenceMachineLib.roundAway (((n + 1 : ℚ) / (p : ℚ)) ^ 2)).toNat (n + 1)

end

end A112526.P17039638844415206395

namespace A112526

/-- `∏{p}[n+1, val(((n+1)/#)², n+1)]` -/
def P17039638844415206395.Spec : Prop :=
  ∀ n, (P17039638844415206395.a n : ℤ) = A112526 (n + 1)

end A112526

/-! ## A112526.P8239000915445555384

`abs(A307423(n+1))`
-/

namespace A112526.P8239000915445555384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A307423 (n + 1)|

end

end A112526.P8239000915445555384

namespace A112526

/-- `abs(A307423(n+1))` -/
def P8239000915445555384.Spec : Prop :=
  ∀ n, P8239000915445555384.a n = A112526 (n + 1)

end A112526

/-! ## A112526.P15371879694085328407

`abs(A355683(n+1))`
-/

namespace A112526.P15371879694085328407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A355683 (n + 1)|

end

end A112526.P15371879694085328407

namespace A112526

/-- `abs(A355683(n+1))` -/
def P15371879694085328407.Spec : Prop :=
  ∀ n, P15371879694085328407.a n = A112526 (n + 1)

end A112526

/-! ## A112526.P14817168615122091349

`abs(A355684(n+1))`
-/

namespace A112526.P14817168615122091349
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A355684 (n + 1)|

end

end A112526.P14817168615122091349

namespace A112526

/-- `abs(A355684(n+1))` -/
def P14817168615122091349.Spec : Prop :=
  ∀ n, P14817168615122091349.a n = A112526 (n + 1)

end A112526

/-! ## A112526.P6842798158523948325

`A056671(n+1)%2`
-/

namespace A112526.P6842798158523948325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A056671 (n + 1)) 2

end

end A112526.P6842798158523948325

namespace A112526

/-- `A056671(n+1)%2` -/
def P6842798158523948325.Spec : Prop :=
  ∀ n, P6842798158523948325.a n = A112526 (n + 1)

end A112526

/-!
# A112527: a(1)=2; a(n)=smallest prime not less than the sum of all previous terms.

The programs for A112527, there is no canonical definition to state claims against.
-/

/-! ## A112527.P6981370575632607146

`A064934(round(sqrt(n²+1)))`
-/

namespace A112527.P6981370575632607146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064934 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat

end

end A112527.P6981370575632607146

/-! ## A112527.P5042496216486318902

`A064934(n)+T(48, -29)` with `a(0)=2`
-/

namespace A112527.P5042496216486318902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A064934 n + SequenceMachineLib.triAt a 48 (-29)

end

end A112527.P5042496216486318902

/-! ## A112527.P13261221662512270056

`A064934(n)+A000007(n)`
-/

namespace A112527.P13261221662512270056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064934 n + A000007 n

end

end A112527.P13261221662512270056

/-! ## A112527.P7094784342129885435

`A054977(n)*A064934(n)`
-/

namespace A112527.P7094784342129885435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054977 n * A064934 n

end

end A112527.P7094784342129885435

/-! ## A112527.P6825203788434072809

`A000038(n)!*A064934(n)`
-/

namespace A112527.P6825203788434072809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (A000038 n).toNat : ℤ) * A064934 n

end

end A112527.P6825203788434072809

/-! ## A112527.P3339519113098807192

`A064934(n)*A141044(n+1)`
-/

namespace A112527.P3339519113098807192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064934 n * A141044 (n + 1)

end

end A112527.P3339519113098807192

/-! ## A112527.P12763079616235157343

`A064934(n)+C(2, A062545(n))`
-/

namespace A112527.P12763079616235157343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064934 n + (Nat.choose 2 (A062545 n).toNat : ℤ)

end

end A112527.P12763079616235157343

/-! ## A112527.P14359914827744699527

`A064934(n)+A028310(n)-n`
-/

namespace A112527.P14359914827744699527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064934 n + A028310 n - (n : ℤ)

end

end A112527.P14359914827744699527

/-! ## A112527.P12699918562321663205

`(A010051(2*(n+1))+1)*A064934(n)`
-/

namespace A112527.P12699918562321663205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A010051 (2 * (n + 1)) + 1) * A064934 n

end

end A112527.P12699918562321663205

/-! ## A112527.P12411706595743071752

`A000034(A001316(n))*A064934(n)`
-/

namespace A112527.P12411706595743071752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 (A001316 n).toNat * A064934 n

end

end A112527.P12411706595743071752

/-!
# A112528: Number of representations of n-th prime of the form p1*p2+p3, where p1, p2 and p3 are primes, not necessarily all distinct.

The programs for A112528, the canonical program `A112528.P17820364716898368127` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A112528 has offset 1).

The definition of A112528 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A112528.P17820364716898368127

`A100949(A000040(1+n))`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A112528

/-- `A100949(A000040(1+n))` -/
def P17820364716898368127.Spec : Prop :=
  ∀ n, P17820364716898368127.a n = A112528 (n + 1)

theorem P17820364716898368127.correct : P17820364716898368127.Spec := by
  intro n
  simp only [A112528, Nat.add_sub_cancel]

end A112528

/-! ## A112528.P15136511324348467805

`A100949(A073060(∑[n]))`
-/

namespace A112528.P15136511324348467805
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100949 (A073060 (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A112528.P15136511324348467805

namespace A112528

/-- `A100949(A073060(∑[n]))` -/
def P15136511324348467805.Spec : Prop :=
  ∀ n, P15136511324348467805.a n = A112528 (n + 1)

end A112528

/-! ## A112528.P400746346233792720

`A100950(A000040(n+1))`
-/

namespace A112528.P400746346233792720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100950 (A000040 (n + 1)).toNat

end

end A112528.P400746346233792720

namespace A112528

/-- `A100950(A000040(n+1))` -/
def P400746346233792720.Spec : Prop :=
  ∀ n, P400746346233792720.a n = A112528 (n + 1)

end A112528

/-!
# A112529: Numbers k such that prime(k) +- 2*k are both primes.

The programs for A112529, there is no canonical definition to state claims against.
-/

/-! ## A112529.P2833750323033637558

`A000720(A231332(1+n))`
-/

namespace A112529.P2833750323033637558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A231332 (1 + n)).toNat

end

end A112529.P2833750323033637558

/-! ## A112529.P7629156931882565574

`A377505(A231332(n+1))`
-/

namespace A112529.P7629156931882565574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377505 (A231332 (n + 1)).toNat

end

end A112529.P7629156931882565574

/-! ## A112529.P5399838645210553041

`A036234(A231332(1+n)-1)`
-/

namespace A112529.P5399838645210553041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036234 (A231332 (1 + n) - 1).toNat

end

end A112529.P5399838645210553041

/-! ## A112529.P10931578307645146648

`A061395(2*A231332(n+1))`
-/

namespace A112529.P10931578307645146648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (2 * A231332 (n + 1)).toNat

end

end A112529.P10931578307645146648

/-! ## A112529.P9680081277240472331

`A174189(n+2)`
-/

namespace A112529.P9680081277240472331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174189 (n + 2)

end

end A112529.P9680081277240472331

/-!
# A112531: Triangle read by rows which lists compositions having at least one part equal to 1.

The programs for A112531, the canonical program `A112531.P1162023673917804213` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A112531 has offset 1).

The definition of A112531 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4096 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A112531.P17291882135063371554

`A318762(A246029(2*n+1))`
-/

namespace A112531.P17291882135063371554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318762 (A246029 (2 * n + 1)).toNat

end

end A112531.P17291882135063371554

namespace A112531

/-- `A318762(A246029(2*n+1))` -/
def P17291882135063371554.Spec : Prop :=
  ∀ n, P17291882135063371554.a n = A112531 (n + 1)

end A112531

/-! ## A112531.P1162023673917804213

`A246660(A073138(2*n+1))/A246660(2*n+1)`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A112531

/-- `A246660(A073138(2*n+1))/A246660(2*n+1)` -/
def P1162023673917804213.Spec : Prop :=
  ∀ n, P1162023673917804213.a n = (A112531 (n + 1) : ℚ)

end A112531

/-! ## A112531.P7500524217613269710

`A008480(A278222(Δ[n²]))`
-/

namespace A112531.P7500524217613269710
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008480 (A278222 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat).toNat

end

end A112531.P7500524217613269710

namespace A112531

/-- `A008480(A278222(Δ[n²]))` -/
def P7500524217613269710.Spec : Prop :=
  ∀ n, P7500524217613269710.a n = A112531 (n + 1)

end A112531

/-! ## A112531.P6147655218300388501

`A335447(A005940(2*n+2))+1`
-/

namespace A112531.P6147655218300388501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335447 (A005940 (2 * n + 2)).toNat + 1

end

end A112531.P6147655218300388501

namespace A112531

/-- `A335447(A005940(2*n+2))+1` -/
def P6147655218300388501.Spec : Prop :=
  ∀ n, P6147655218300388501.a n = A112531 (n + 1)

end A112531

/-! ## A112531.P926868141488343926

`A008480(2*A332815(n))`
-/

namespace A112531.P926868141488343926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008480 (2 * A332815 n).toNat

end

end A112531.P926868141488343926

namespace A112531

/-- `A008480(2*A332815(n))` -/
def P926868141488343926.Spec : Prop :=
  ∀ n, P926868141488343926.a n = A112531 (n + 1)

end A112531

/-! ## A112531.P8913445509353980067

`A168324(2*A332815(n))`
-/

namespace A112531.P8913445509353980067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168324 (2 * A332815 n).toNat

end

end A112531.P8913445509353980067

namespace A112531

/-- `A168324(2*A332815(n))` -/
def P8913445509353980067.Spec : Prop :=
  ∀ n, P8913445509353980067.a n = A112531 (n + 1)

end A112531

/-! ## A112531.P2677430352606503596

`A008480(2*A253565(n))`
-/

namespace A112531.P2677430352606503596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008480 (2 * A253565 n).toNat

end

end A112531.P2677430352606503596

namespace A112531

/-- `A008480(2*A253565(n))` -/
def P2677430352606503596.Spec : Prop :=
  ∀ n, P2677430352606503596.a n = A112531 (n + 1)

end A112531

/-! ## A112531.P13983825579308579234

`A168324(2*A253565(n))`
-/

namespace A112531.P13983825579308579234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168324 (2 * A253565 n).toNat

end

end A112531.P13983825579308579234

namespace A112531

/-- `A168324(2*A253565(n))` -/
def P13983825579308579234.Spec : Prop :=
  ∀ n, P13983825579308579234.a n = A112531 (n + 1)

end A112531

/-!
# A112532: First differences of [0, A047970].

The programs for A112532, the canonical program `A112532.P13670146449746688200` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A112532 has offset 0).

The definition of A112532 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A112532.P13670146449746688200

`n+∑{#}[n, (n-#-1)²*(n-#)^#]`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A112532

/-- `n+∑{#}[n, (n-#-1)²*(n-#)^#]` -/
def P13670146449746688200.Spec : Prop :=
  ∀ n, P13670146449746688200.a n = A112532 n

theorem P13670146449746688200.correct : P13670146449746688200.Spec := by
  intro n
  simp only [A112532]

end A112532

/-! ## A112532.P2646257005055214298

`Δ[Δ[A103480(n)]]`
-/

namespace A112532.P2646257005055214298
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103480 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A112532.P2646257005055214298

namespace A112532

/-- `Δ[Δ[A103480(n)]]` -/
def P2646257005055214298.Spec : Prop :=
  ∀ n, P2646257005055214298.a n = A112532 n

end A112532

/-! ## A112532.P16871548650978391021

`Δ[Δ[A101494(∑[n])]]`
-/

namespace A112532.P16871548650978391021
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101494 (∑ j ∈ Finset.range (n + 1), f3 j)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A112532.P16871548650978391021

namespace A112532

/-- `Δ[Δ[A101494(∑[n])]]` -/
def P16871548650978391021.Spec : Prop :=
  ∀ n, P16871548650978391021.a n = A112532 n

end A112532

/-! ## A112532.P16539644271953018178

`abs(Δ[A047970(abs(1-n))])`
-/

namespace A112532.P16539644271953018178
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047970 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A112532.P16539644271953018178

namespace A112532

/-- `abs(Δ[A047970(abs(1-n))])` -/
def P16539644271953018178.Spec : Prop :=
  ∀ n, P16539644271953018178.a n = A112532 n

end A112532

/-! ## A112532.P5899434766001304349

`Δ[Δ[A003101(A004273(n)-n)]]`
-/

namespace A112532.P5899434766001304349
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003101 (A004273 n - (n : ℤ)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A112532.P5899434766001304349

namespace A112532

/-- `Δ[Δ[A003101(A004273(n)-n)]]` -/
def P5899434766001304349.Spec : Prop :=
  ∀ n, P5899434766001304349.a n = A112532 n

end A112532

/-! ## A112532.P8424259150076780046

`Δ[Δ[A026898(n-A057427(n))]]`
-/

namespace A112532.P8424259150076780046
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026898 ((n : ℤ) - A057427 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A112532.P8424259150076780046

namespace A112532

/-- `Δ[Δ[A026898(n-A057427(n))]]` -/
def P8424259150076780046.Spec : Prop :=
  ∀ n, P8424259150076780046.a n = A112532 n

end A112532

/-! ## A112532.P5119491583766242222

`Δ[Δ[A287216(A034856(n+1))]]`
-/

namespace A112532.P5119491583766242222
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287216 (A034856 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A112532.P5119491583766242222

namespace A112532

/-- `Δ[Δ[A287216(A034856(n+1))]]` -/
def P5119491583766242222.Spec : Prop :=
  ∀ n, P5119491583766242222.a n = A112532 n

end A112532

/-!
# A112533: Expansion of (4+49*x+108*x^2-432*x^3+54675*x^5)/((1-27*x^2)*(1-6*x+27*x^2)*(1+6*x+27*x^2)).

The programs for A112533, there is no canonical definition to state claims against.
-/

/-! ## A112533.P11262868899319028235

`A250200(∑[A001271(n)])²`
-/

namespace A112533.P11262868899319028235
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001271 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250200 (∑ j ∈ Finset.range (n + 1), f1 j).toNat ^ 2

end

end A112533.P11262868899319028235

/-!
# A112537: If b(n) is the smallest positive integer and c(n) is the largest positive integer such that n = b(n)^c(n), then a(n) = b(n)^c(n+1).

The programs for A112537, the canonical program `A112537.P5806524321860362590` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A112537 has offset 1).

The definition of A112537 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A052409, A052410, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A112537.P5806524321860362590

`A052410(n+1)^A052409(n+2)`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A112537

/-- `A052410(n+1)^A052409(n+2)` -/
def P5806524321860362590.Spec : Prop :=
  ∀ n, P5806524321860362590.a n = (A112537 (n + 1) : ℚ)

end A112537

/-! ## A112537.P16315021848895822234

`A052410(n+1)^A158378(n+2)`
-/

namespace A112537.P16315021848895822234
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A052410 (n + 1) : ℚ) ^ (A158378 (n + 2) : ℤ)

end

end A112537.P16315021848895822234

namespace A112537

/-- `A052410(n+1)^A158378(n+2)` -/
def P16315021848895822234.Spec : Prop :=
  ∀ n, P16315021848895822234.a n = (A112537 (n + 1) : ℚ)

end A112537

/-! ## A112537.P6099187420481805748

`(n+1)^ratio[A008458(A052409(n+1))]`
-/

namespace A112537.P6099187420481805748
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008458 (A052409 (n + 1)).toNat

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℝ) ^ ((f1 (n + 1) : ℚ) / (f1 n : ℚ) : ℝ)

end

end A112537.P6099187420481805748

namespace A112537

/-- `(n+1)^ratio[A008458(A052409(n+1))]` -/
def P6099187420481805748.Spec : Prop :=
  ∀ n, P6099187420481805748.a n = (A112537 (n + 1) : ℝ)

end A112537

/-! ## A112537.P10941527270221447244

`(n+1)^ratio[A253641(n+1)]`
-/

namespace A112537.P10941527270221447244
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253641 (n + 1)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℝ) ^ ((f1 (n + 1) : ℚ) / (f1 n : ℚ) : ℝ)

end

end A112537.P10941527270221447244

namespace A112537

/-- `(n+1)^ratio[A253641(n+1)]` -/
def P10941527270221447244.Spec : Prop :=
  ∀ n, P10941527270221447244.a n = (A112537 (n + 1) : ℝ)

end A112537

/-! ## A112537.P6840172017505603549

`A052410(n+1)^A253641(n+2)`
-/

namespace A112537.P6840172017505603549
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A052410 (n + 1) : ℚ) ^ (A253641 (n + 2) : ℤ)

end

end A112537.P6840172017505603549

namespace A112537

/-- `A052410(n+1)^A253641(n+2)` -/
def P6840172017505603549.Spec : Prop :=
  ∀ n, P6840172017505603549.a n = (A112537 (n + 1) : ℚ)

end A112537

/-! ## A112537.P3758751012522805716

`A329814(A080335(n))^A253641(n+2)`
-/

namespace A112537.P3758751012522805716
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A329814 (A080335 n).toNat : ℚ) ^ (A253641 (n + 2) : ℤ)

end

end A112537.P3758751012522805716

namespace A112537

/-- `A329814(A080335(n))^A253641(n+2)` -/
def P3758751012522805716.Spec : Prop :=
  ∀ n, P3758751012522805716.a n = (A112537 (n + 1) : ℚ)

end A112537

/-!
# A112538: If b(n) is the smallest positive integer and c(n) is the largest positive integer such that n = b(n)^c(n), then a(n) = c(n)^b(n).

The programs for A112538, the canonical program `A112538.P11631091965378758560` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A112538 has offset 2).

The definition of A112538 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A052409, A052410, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A112538.P11631091965378758560

`A052409(n+2)^A052410(n+2)`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A112538

/-- `A052409(n+2)^A052410(n+2)` -/
def P11631091965378758560.Spec : Prop :=
  ∀ n, P11631091965378758560.a n = (A112538 (n + 2) : ℚ)

end A112538

/-! ## A112538.P15119027988982398504

`A052409(n+2)^A007916(A289023(n+2))`
-/

namespace A112538.P15119027988982398504
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A052409 (n + 2) : ℚ) ^ (A007916 (A289023 (n + 2)).toNat : ℤ)

end

end A112538.P15119027988982398504

namespace A112538

/-- `A052409(n+2)^A007916(A289023(n+2))` -/
def P15119027988982398504.Spec : Prop :=
  ∀ n, P15119027988982398504.a n = (A112538 (n + 2) : ℚ)

end A112538

/-! ## A112538.P2125408285404979035

`A253641(n+2)^A052410(n+2)`
-/

namespace A112538.P2125408285404979035
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A253641 (n + 2) : ℚ) ^ (A052410 (n + 2) : ℤ)

end

end A112538.P2125408285404979035

namespace A112538

/-- `A253641(n+2)^A052410(n+2)` -/
def P2125408285404979035.Spec : Prop :=
  ∀ n, P2125408285404979035.a n = (A112538 (n + 2) : ℚ)

end A112538

/-! ## A112538.P6305973173159192706

`A253641(n+2)^A329814(n+2)`
-/

namespace A112538.P6305973173159192706
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A253641 (n + 2) : ℚ) ^ (A329814 (n + 2) : ℤ)

end

end A112538.P6305973173159192706

namespace A112538

/-- `A253641(n+2)^A329814(n+2)` -/
def P6305973173159192706.Spec : Prop :=
  ∀ n, P6305973173159192706.a n = (A112538 (n + 2) : ℚ)

end A112538

/-! ## A112538.P2316924567684157469

`A253641(n+2)^A025478(A069623(n+2))`
-/

namespace A112538.P2316924567684157469
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A253641 (n + 2) : ℚ) ^ (A025478 (A069623 (n + 2)).toNat : ℤ)

end

end A112538.P2316924567684157469

namespace A112538

/-- `A253641(n+2)^A025478(A069623(n+2))` -/
def P2316924567684157469.Spec : Prop :=
  ∀ n, P2316924567684157469.a n = (A112538 (n + 2) : ℚ)

end A112538

/-! ## A112538.P5487647419432483980

`A052409(n+2)^A025478(A076411(n+3))`
-/

namespace A112538.P5487647419432483980
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A052409 (n + 2) : ℚ) ^ (A025478 (A076411 (n + 3)).toNat : ℤ)

end

end A112538.P5487647419432483980

namespace A112538

/-- `A052409(n+2)^A025478(A076411(n+3))` -/
def P5487647419432483980.Spec : Prop :=
  ∀ n, P5487647419432483980.a n = (A112538 (n + 2) : ℚ)

end A112538

/-!
# A112539: Half-baked Thue-Morse: at successive steps the sequence or its bit-inverted form is appended to itself.

The programs for A112539, the canonical program `A112539.P5182746905196455764` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A112539 has offset 1).

The definition of A112539 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A112539.P3301361105028684644

`char[xor(2*n, floor(n/2))]`
-/

namespace A112539.P3301361105028684644
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (2 * n : ℤ) ⌊(n : ℚ) / 2⌋

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A112539.P3301361105028684644

namespace A112539

/-- `char[xor(2*n, floor(n/2))]` -/
def P3301361105028684644.Spec : Prop :=
  ∀ n, (P3301361105028684644.a n : ℤ) = A112539 (n + 1)

end A112539

/-! ## A112539.P5182746905196455764

`(a(floor(n/4))+n)%2` with `a(0)=1`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A112539

/-- `(a(floor(n/4))+n)%2` -/
def P5182746905196455764.Spec : Prop :=
  ∀ n, (P5182746905196455764.a n : ℤ) = A112539 (n + 1)

theorem P5182746905196455764.correct : P5182746905196455764.Spec := by
  intro n
  simp only [A112539, Nat.add_sub_cancel]

end A112539

/-! ## A112539.P1599123749426952604

`(n-a(floor(n/4)))%2` with `a(0)=1`
-/

namespace A112539.P1599123749426952604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.tmod ((n : ℤ) - a ⌊(n : ℚ) / 4⌋.toNat) 2

end

end A112539.P1599123749426952604

namespace A112539

/-- `(n-a(floor(n/4)))%2` -/
def P1599123749426952604.Spec : Prop :=
  ∀ n, P1599123749426952604.a n = A112539 (n + 1)

end A112539

/-! ## A112539.P7576859771949913732

`and(1, a(floor(n/4))+n)` with `a(0)=1`
-/

namespace A112539.P7576859771949913732
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.land 1 (a ⌊(n : ℚ) / 4⌋.toNat + n)

end

end A112539.P7576859771949913732

namespace A112539

/-- `and(1, a(floor(n/4))+n)` -/
def P7576859771949913732.Spec : Prop :=
  ∀ n, (P7576859771949913732.a n : ℤ) = A112539 (n + 1)

/-- Found by the tactic `unfold_simp`. -/
theorem P7576859771949913732.correct : P7576859771949913732.Spec := by
  intro n
  simp only [A112539, Nat.add_sub_cancel, A112539.P7576859771949913732.a, A112539.P5182746905196455764.a, SequenceMachineLib.memo_apply]
  try simp

end A112539

/-! ## A112539.P4857464556036552588

`and(1, n-a(floor(n/4)))` with `a(0)=1`
-/

namespace A112539.P4857464556036552588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.land 1 ((n : ℤ) - a ⌊(n : ℚ) / 4⌋.toNat)

end

end A112539.P4857464556036552588

namespace A112539

/-- `and(1, n-a(floor(n/4)))` -/
def P4857464556036552588.Spec : Prop :=
  ∀ n, P4857464556036552588.a n = A112539 (n + 1)

end A112539

/-! ## A112539.P12481187322820511373

`xor(n%2, a(floor(n/4)))` with `a(0)=1`
-/

namespace A112539.P12481187322820511373
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.xor (n % 2) (a ⌊(n : ℚ) / 4⌋.toNat)

end

end A112539.P12481187322820511373

namespace A112539

/-- `xor(n%2, a(floor(n/4)))` -/
def P12481187322820511373.Spec : Prop :=
  ∀ n, (P12481187322820511373.a n : ℤ) = A112539 (n + 1)

end A112539

/-! ## A112539.P2786832950123811384

`1-A341389(n)`
-/

namespace A112539.P2786832950123811384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A341389 n

end

end A112539.P2786832950123811384

namespace A112539

/-- `1-A341389(n)` -/
def P2786832950123811384.Spec : Prop :=
  ∀ n, P2786832950123811384.a n = A112539 (n + 1)

end A112539

/-! ## A112539.P507854294784790340

`A273149(n)%2`
-/

namespace A112539.P507854294784790340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A273149 n) 2

end

end A112539.P507854294784790340

namespace A112539

/-- `A273149(n)%2` -/
def P507854294784790340.Spec : Prop :=
  ∀ n, P507854294784790340.a n = A112539 (n + 1)

end A112539

/-! ## A112539.P893092459200838920

`A361020(n)%2`
-/

namespace A112539.P893092459200838920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A361020 n) 2

end

end A112539.P893092459200838920

namespace A112539

/-- `A361020(n)%2` -/
def P893092459200838920.Spec : Prop :=
  ∀ n, P893092459200838920.a n = A112539 (n + 1)

end A112539

/-! ## A112539.P4634334981317201941

`A341389(xor(1, n))`
-/

namespace A112539.P4634334981317201941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341389 (Nat.xor 1 n)

end

end A112539.P4634334981317201941

namespace A112539

/-- `A341389(xor(1, n))` -/
def P4634334981317201941.Spec : Prop :=
  ∀ n, P4634334981317201941.a n = A112539 (n + 1)

end A112539

/-! ## A112539.P16950411794046372383

`char[A158704(n+1)]`
-/

namespace A112539.P16950411794046372383
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158704 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A112539.P16950411794046372383

namespace A112539

/-- `char[A158704(n+1)]` -/
def P16950411794046372383.Spec : Prop :=
  ∀ n, (P16950411794046372383.a n : ℤ) = A112539 (n + 1)

end A112539

/-! ## A112539.P10658169319205445794

`(A112865(n)+1)/2`
-/

namespace A112539.P10658169319205445794
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A112865 n + 1 : ℚ) / 2

end

end A112539.P10658169319205445794

namespace A112539

/-- `(A112865(n)+1)/2` -/
def P10658169319205445794.Spec : Prop :=
  ∀ n, P10658169319205445794.a n = (A112539 (n + 1) : ℚ)

end A112539

/-! ## A112539.P7998613046314668087

`A020655(n+1)%2`
-/

namespace A112539.P7998613046314668087
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A020655 (n + 1)) 2

end

end A112539.P7998613046314668087

namespace A112539

/-- `A020655(n+1)%2` -/
def P7998613046314668087.Spec : Prop :=
  ∀ n, P7998613046314668087.a n = A112539 (n + 1)

end A112539

/-! ## A112539.P7753218371791723752

`A089215(n+1)%2`
-/

namespace A112539.P7753218371791723752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A089215 (n + 1)) 2

end

end A112539.P7753218371791723752

namespace A112539

/-- `A089215(n+1)%2` -/
def P7753218371791723752.Spec : Prop :=
  ∀ n, P7753218371791723752.a n = A112539 (n + 1)

end A112539

/-! ## A112539.P17256077415538984306

`A120518(n+1)%2`
-/

namespace A112539.P17256077415538984306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A120518 (n + 1)) 2

end

end A112539.P17256077415538984306

namespace A112539

/-- `A120518(n+1)%2` -/
def P17256077415538984306.Spec : Prop :=
  ∀ n, P17256077415538984306.a n = A112539 (n + 1)

end A112539

/-! ## A112539.P4630220345064750131

`A120520(n+1)%2`
-/

namespace A112539.P4630220345064750131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A120520 (n + 1)) 2

end

end A112539.P4630220345064750131

namespace A112539

/-- `A120520(n+1)%2` -/
def P4630220345064750131.Spec : Prop :=
  ∀ n, P4630220345064750131.a n = A112539 (n + 1)

end A112539

/-! ## A112539.P7317600164513188105

`A287552(n+1)%2`
-/

namespace A112539.P7317600164513188105
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A287552 (n + 1)) 2

end

end A112539.P7317600164513188105

namespace A112539

/-- `A287552(n+1)%2` -/
def P7317600164513188105.Spec : Prop :=
  ∀ n, P7317600164513188105.a n = A112539 (n + 1)

end A112539

/-! ## A112539.P5063489959016929925

`A287554(n+1)%2`
-/

namespace A112539.P5063489959016929925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A287554 (n + 1)) 2

end

end A112539.P5063489959016929925

namespace A112539

/-- `A287554(n+1)%2` -/
def P5063489959016929925.Spec : Prop :=
  ∀ n, P5063489959016929925.a n = A112539 (n + 1)

end A112539

/-! ## A112539.P8757163622958596574

`A287577(n+1)%2`
-/

namespace A112539.P8757163622958596574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A287577 (n + 1)) 2

end

end A112539.P8757163622958596574

namespace A112539

/-- `A287577(n+1)%2` -/
def P8757163622958596574.Spec : Prop :=
  ∀ n, P8757163622958596574.a n = A112539 (n + 1)

end A112539

/-!
# A112540: Numbers m such that (15m-4, 15m-2, 15m+2, 15m+4) is a prime quadruple.

The programs for A112540, there is no canonical definition to state claims against.
-/

/-! ## A112540.P10893974876841750309

`A178082(1+n)/3`
-/

namespace A112540.P10893974876841750309
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A178082 (1 + n) : ℚ) / 3

end

end A112540.P10893974876841750309

/-! ## A112540.P2706185152704399934

`A173037(n+2)/15`
-/

namespace A112540.P2706185152704399934
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A173037 (n + 2) : ℚ) / 15

end

end A112540.P2706185152704399934

/-! ## A112540.P14908795208314953640

`1+2*A014561(1+n)`
-/

namespace A112540.P14908795208314953640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + 2 * A014561 (1 + n)

end

end A112540.P14908795208314953640

/-! ## A112540.P5990163756634311555

`2*A061668(n+1)-1`
-/

namespace A112540.P5990163756634311555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A061668 (n + 1) - 1

end

end A112540.P5990163756634311555

/-! ## A112540.P15362638729592383282

`∑[2*A159910(n+1)]+1`
-/

namespace A112540.P15362638729592383282
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A159910 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A112540.P15362638729592383282

/-! ## A112540.P17108713070956772070

`(2*A007811(n+1)+1)/3`
-/

namespace A112540.P17108713070956772070
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * A007811 (n + 1) + 1 : ℚ) / 3

end

end A112540.P17108713070956772070

/-! ## A112540.P13918079875547094124

`A061668(n+1)+A014561(n+1)`
-/

namespace A112540.P13918079875547094124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061668 (n + 1) + A014561 (n + 1)

end

end A112540.P13918079875547094124

/-! ## A112540.P10547065171131790705

`A007811(n+1)-A014561(n+1)`
-/

namespace A112540.P10547065171131790705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007811 (n + 1) - A014561 (n + 1)

end

end A112540.P10547065171131790705

/-! ## A112540.P13697141053786064670

`A064975(n+1)-A061668(n+1)`
-/

namespace A112540.P13697141053786064670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064975 (n + 1) - A061668 (n + 1)

end

end A112540.P13697141053786064670

/-! ## A112540.P8250067654453358174

`A007811(n+1)-∑[A159910(n+1)]`
-/

namespace A112540.P8250067654453358174
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159910 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007811 (n + 1) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A112540.P8250067654453358174

/-! ## A112540.P3978437149916237237

`A014561(n+1)+∑[A159910(n+1)]+1`
-/

namespace A112540.P3978437149916237237
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159910 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014561 (n + 1) + (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A112540.P3978437149916237237

/-! ## A112540.P7969794547862091810

`A173092(n+2)/5`
-/

namespace A112540.P7969794547862091810
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A173092 (n + 2) : ℚ) / 5

end

end A112540.P7969794547862091810

/-! ## A112540.P6642576774414609532

`ceil(A007530(n+2)/15)`
-/

namespace A112540.P6642576774414609532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A007530 (n + 2) : ℚ) / 15⌉

end

end A112540.P6642576774414609532

/-! ## A112540.P3946144500323170391

`floor(A090258(n+2)/5)/3`
-/

namespace A112540.P3946144500323170391
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (⌊(A090258 (n + 2) : ℚ) / 5⌋ : ℚ) / 3

end

end A112540.P3946144500323170391

/-! ## A112540.P5126729618884084296

`A178082(n+1)+A178082(n+1)-A173092(n+2)`
-/

namespace A112540.P5126729618884084296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178082 (n + 1) + (A178082 (n + 1) - A173092 (n + 2))

end

end A112540.P5126729618884084296

/-!
# A112541: a(n) = Sum_{k=0..n} (n-k)! * n^k.

The programs for A112541, the canonical program `A112541.P12606240634080916642` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A112541 has offset 0).

The definition of A112541 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, (n-#)!*n^#]` (program `A112541.P12606240634080916642`, by `A112541.P12606240634080916642.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A112541.P12606240634080916642

`∑{#}[n, (n-#)!*n^#]`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A112541

/-- `∑{#}[n, (n-#)!*n^#]` -/
def P12606240634080916642.Spec : Prop :=
  ∀ n, (P12606240634080916642.a n : ℤ) = A112541 n

theorem P12606240634080916642.correct : P12606240634080916642.Spec := by
  intro n
  simp only [A112541]

end A112541

/-!
# A112543: Numerators of fractions n/k in array by antidiagonals.

The programs for A112543, the canonical program `A112543.P4967271047012263764` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A112543 has offset 1).

The definition of A112543 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A112543.P4967271047012263764

`(row(n)-col(n)+1)/gcd(col(n)+1, row(n)-col(n)+1)`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A112543

/-- `(row(n)-col(n)+1)/gcd(col(n)+1, row(n)-col(n)+1)` -/
def P4967271047012263764.Spec : Prop :=
  ∀ n, P4967271047012263764.a n = (A112543 (n + 1) : ℚ)

end A112543

/-! ## A112543.P9036889646785523425

`lcm(col(n)+1, row(n)-col(n)+1)/(col(n)+1)`
-/

namespace A112543.P9036889646785523425
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm (SequenceMachineLib.triCol n + 1 : ℤ) ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1) : ℚ) / (SequenceMachineLib.triCol n + 1 : ℚ)

end

end A112543.P9036889646785523425

namespace A112543

/-- `lcm(col(n)+1, row(n)-col(n)+1)/(col(n)+1)` -/
def P9036889646785523425.Spec : Prop :=
  ∀ n, P9036889646785523425.a n = (A112543 (n + 1) : ℚ)

end A112543

/-! ## A112543.P11162028696927529169

`A167192(comp[∑[n]])`
-/

namespace A112543.P11162028696927529169
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167192 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A112543.P11162028696927529169

namespace A112543

/-- `A167192(comp[∑[n]])` -/
def P11162028696927529169.Spec : Prop :=
  ∀ n, P11162028696927529169.a n = A112543 (n + 1)

end A112543

/-! ## A112543.P3401318335825393434

`A003990(n+1)/(col(n)+1)`
-/

namespace A112543.P3401318335825393434
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003990 (n + 1) : ℚ) / (SequenceMachineLib.triCol n + 1 : ℚ)

end

end A112543.P3401318335825393434

namespace A112543

/-- `A003990(n+1)/(col(n)+1)` -/
def P3401318335825393434.Spec : Prop :=
  ∀ n, P3401318335825393434.a n = (A112543 (n + 1) : ℚ)

end A112543

/-! ## A112543.P15779518840074973973

`(row(n)+1-col(n))/A003989(n+1)`
-/

namespace A112543.P15779518840074973973
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.triRow n + 1 : ℤ) - (SequenceMachineLib.triCol n : ℤ) : ℚ) / (A003989 (n + 1) : ℚ)

end

end A112543.P15779518840074973973

namespace A112543

/-- `(row(n)+1-col(n))/A003989(n+1)` -/
def P15779518840074973973.Spec : Prop :=
  ∀ n, P15779518840074973973.a n = (A112543 (n + 1) : ℚ)

end A112543

/-! ## A112543.P387276916987665110

`A004736(n+1)/gcd(col(n)+1, row(n)+2)`
-/

namespace A112543.P387276916987665110
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004736 (n + 1) : ℚ) / (Nat.gcd (SequenceMachineLib.triCol n + 1) (SequenceMachineLib.triRow n + 2) : ℚ)

end

end A112543.P387276916987665110

namespace A112543

/-- `A004736(n+1)/gcd(col(n)+1, row(n)+2)` -/
def P387276916987665110.Spec : Prop :=
  ∀ n, P387276916987665110.a n = (A112543 (n + 1) : ℚ)

end A112543

/-! ## A112543.P10583601237362787864

`A135278(n)/A050169(n+1)`
-/

namespace A112543.P10583601237362787864
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A135278 n : ℚ) / (A050169 (n + 1) : ℚ)

end

end A112543.P10583601237362787864

namespace A112543

/-- `A135278(n)/A050169(n+1)` -/
def P10583601237362787864.Spec : Prop :=
  ∀ n, P10583601237362787864.a n = (A112543 (n + 1) : ℚ)

end A112543

/-! ## A112543.P16212187388831109871

`A003990(n+1)/A002260(n+1)`
-/

namespace A112543.P16212187388831109871
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003990 (n + 1) : ℚ) / (A002260 (n + 1) : ℚ)

end

end A112543.P16212187388831109871

namespace A112543

/-- `A003990(n+1)/A002260(n+1)` -/
def P16212187388831109871.Spec : Prop :=
  ∀ n, P16212187388831109871.a n = (A112543 (n + 1) : ℚ)

end A112543

/-! ## A112543.P14041723000340102497

`A003990(n+1)/(A002262(n)+1)`
-/

namespace A112543.P14041723000340102497
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003990 (n + 1) : ℚ) / (A002262 n + 1 : ℚ)

end

end A112543.P14041723000340102497

namespace A112543

/-- `A003990(n+1)/(A002262(n)+1)` -/
def P14041723000340102497.Spec : Prop :=
  ∀ n, P14041723000340102497.a n = (A112543 (n + 1) : ℚ)

end A112543

/-! ## A112543.P12426220439338020238

`A004736(n+1)/A003989(n+1)`
-/

namespace A112543.P12426220439338020238
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004736 (n + 1) : ℚ) / (A003989 (n + 1) : ℚ)

end

end A112543.P12426220439338020238

namespace A112543

/-- `A004736(n+1)/A003989(n+1)` -/
def P12426220439338020238.Spec : Prop :=
  ∀ n, P12426220439338020238.a n = (A112543 (n + 1) : ℚ)

end A112543

/-! ## A112543.P17565417852655766024

`A074909(n+1)/A050169(n+1)`
-/

namespace A112543.P17565417852655766024
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A074909 (n + 1) : ℚ) / (A050169 (n + 1) : ℚ)

end

end A112543.P17565417852655766024

namespace A112543

/-- `A074909(n+1)/A050169(n+1)` -/
def P17565417852655766024.Spec : Prop :=
  ∀ n, P17565417852655766024.a n = (A112543 (n + 1) : ℚ)

end A112543

/-! ## A112543.P5518015383266875348

`A322550(n+1)/A089913(n+1)`
-/

namespace A112543.P5518015383266875348
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A322550 (n + 1) : ℚ) / (A089913 (n + 1) : ℚ)

end

end A112543.P5518015383266875348

namespace A112543

/-- `A322550(n+1)/A089913(n+1)` -/
def P5518015383266875348.Spec : Prop :=
  ∀ n, P5518015383266875348.a n = (A112543 (n + 1) : ℚ)

end A112543

/-! ## A112543.P7981831107325275905

`A004736(n+1)/A050873(comp[∑[n]])`
-/

namespace A112543.P7981831107325275905
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004736 (n + 1) : ℚ) / (A050873 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n) : ℚ)

end

end A112543.P7981831107325275905

namespace A112543

/-- `A004736(n+1)/A050873(comp[∑[n]])` -/
def P7981831107325275905.Spec : Prop :=
  ∀ n, P7981831107325275905.a n = (A112543 (n + 1) : ℚ)

end A112543

/-! ## A112543.P14673807280846665752

`A135278(n)/gcd(A074909(n), A135278(n))`
-/

namespace A112543.P14673807280846665752
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A135278 n : ℚ) / (Int.gcd (A074909 n) (A135278 n) : ℚ)

end

end A112543.P14673807280846665752

namespace A112543

/-- `A135278(n)/gcd(A074909(n), A135278(n))` -/
def P14673807280846665752.Spec : Prop :=
  ∀ n, P14673807280846665752.a n = (A112543 (n + 1) : ℚ)

end A112543

/-! ## A112543.P9713487430946798875

`(A002024(n+1)-A002262(n))/A003989(n+1)`
-/

namespace A112543.P9713487430946798875
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002024 (n + 1) - A002262 n : ℚ) / (A003989 (n + 1) : ℚ)

end

end A112543.P9713487430946798875

namespace A112543

/-- `(A002024(n+1)-A002262(n))/A003989(n+1)` -/
def P9713487430946798875.Spec : Prop :=
  ∀ n, P9713487430946798875.a n = (A112543 (n + 1) : ℚ)

end A112543

/-! ## A112543.P9777907916879974633

`A004736(n+1)/gcd(A004736(n+1), A049581(n))`
-/

namespace A112543.P9777907916879974633
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004736 (n + 1) : ℚ) / (Int.gcd (A004736 (n + 1)) (A049581 n) : ℚ)

end

end A112543.P9777907916879974633

namespace A112543

/-- `A004736(n+1)/gcd(A004736(n+1), A049581(n))` -/
def P9777907916879974633.Spec : Prop :=
  ∀ n, P9777907916879974633.a n = (A112543 (n + 1) : ℚ)

end A112543

/-! ## A112543.P15723811256592790293

`A003991(n+1)/(A002260(n+1)*A003989(n+1))`
-/

namespace A112543.P15723811256592790293
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003991 (n + 1) : ℚ) / (A002260 (n + 1) * A003989 (n + 1) : ℚ)

end

end A112543.P15723811256592790293

namespace A112543

/-- `A003991(n+1)/(A002260(n+1)*A003989(n+1))` -/
def P15723811256592790293.Spec : Prop :=
  ∀ n, P15723811256592790293.a n = (A112543 (n + 1) : ℚ)

end A112543

/-! ## A112543.P11168348979901375563

`A003990(n+1)/A003991(n+1)*A004736(n+1)`
-/

namespace A112543.P11168348979901375563
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003990 (n + 1) : ℚ) / (A003991 (n + 1) : ℚ) * (A004736 (n + 1) : ℚ)

end

end A112543.P11168348979901375563

namespace A112543

/-- `A003990(n+1)/A003991(n+1)*A004736(n+1)` -/
def P11168348979901375563.Spec : Prop :=
  ∀ n, P11168348979901375563.a n = (A112543 (n + 1) : ℚ)

end A112543

/-! ## A112543.P8625136559787725135

`A003989(n+1)/A002260(n+1)*A089913(n+1)`
-/

namespace A112543.P8625136559787725135
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003989 (n + 1) : ℚ) / (A002260 (n + 1) : ℚ) * (A089913 (n + 1) : ℚ)

end

end A112543.P8625136559787725135

namespace A112543

/-- `A003989(n+1)/A002260(n+1)*A089913(n+1)` -/
def P8625136559787725135.Spec : Prop :=
  ∀ n, P8625136559787725135.a n = (A112543 (n + 1) : ℚ)

end A112543

/-! ## A112543.P13864831634262862516

`lcm(A002260(n+1), A004736(n+1))/A002260(n+1)`
-/

namespace A112543.P13864831634262862516
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm (A002260 (n + 1)) (A004736 (n + 1)) : ℚ) / (A002260 (n + 1) : ℚ)

end

end A112543.P13864831634262862516

namespace A112543

/-- `lcm(A002260(n+1), A004736(n+1))/A002260(n+1)` -/
def P13864831634262862516.Spec : Prop :=
  ∀ n, P13864831634262862516.a n = (A112543 (n + 1) : ℚ)

end A112543

/-!
# A112544: Denominators of fractions n/k in array by antidiagonals.

The programs for A112544, the canonical program `A112544.P14382767898512702621` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A112544 has offset 1).

The definition of A112544 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1275 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A112544.P17002870945654135607

`(col(n)+1)/gcd(col(n)+1, row(n)-col(n)+1)`
-/

namespace A112544.P17002870945654135607
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triCol n + 1 : ℚ) / (Int.gcd (SequenceMachineLib.triCol n + 1 : ℤ) ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1) : ℚ)

end

end A112544.P17002870945654135607

namespace A112544

/-- `(col(n)+1)/gcd(col(n)+1, row(n)-col(n)+1)` -/
def P17002870945654135607.Spec : Prop :=
  ∀ n, P17002870945654135607.a n = (A112544 (n + 1) : ℚ)

end A112544

/-! ## A112544.P6568940084476152730

`lcm(row(n)-col(n)+1, col(n)+1)/(row(n)-col(n)+1)`
-/

namespace A112544.P6568940084476152730
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1) (SequenceMachineLib.triCol n + 1 : ℤ) : ℚ) / ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1 : ℚ)

end

end A112544.P6568940084476152730

namespace A112544

/-- `lcm(row(n)-col(n)+1, col(n)+1)/(row(n)-col(n)+1)` -/
def P6568940084476152730.Spec : Prop :=
  ∀ n, P6568940084476152730.a n = (A112544 (n + 1) : ℚ)

end A112544

/-! ## A112544.P9719045766967428837

`A164306(comp[∑[n]])`
-/

namespace A112544.P9719045766967428837
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164306 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A112544.P9719045766967428837

namespace A112544

/-- `A164306(comp[∑[n]])` -/
def P9719045766967428837.Spec : Prop :=
  ∀ n, P9719045766967428837.a n = A112544 (n + 1)

end A112544

/-! ## A112544.P15118175779920477518

`A112543(∑[char[∑[n]]]²-n)`
-/

namespace A112544.P15118175779920477518
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112543 ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 - n)

end

end A112544.P15118175779920477518

namespace A112544

/-- `A112543(∑[char[∑[n]]]²-n)` -/
def P15118175779920477518.Spec : Prop :=
  ∀ n, P15118175779920477518.a n = A112544 (n + 1)

end A112544

/-! ## A112544.P13662680310561940189

`(1+col(n))/A003989(n+1)`
-/

namespace A112544.P13662680310561940189
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 + SequenceMachineLib.triCol n : ℚ) / (A003989 (n + 1) : ℚ)

end

end A112544.P13662680310561940189

namespace A112544

/-- `(1+col(n))/A003989(n+1)` -/
def P13662680310561940189.Spec : Prop :=
  ∀ n, P13662680310561940189.a n = (A112544 (n + 1) : ℚ)

end A112544

/-! ## A112544.P8648359160789242913

`A003990(n+1)/(row(n)+1-col(n))`
-/

namespace A112544.P8648359160789242913
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003990 (n + 1) : ℚ) / ((SequenceMachineLib.triRow n + 1 : ℤ) - (SequenceMachineLib.triCol n : ℤ) : ℚ)

end

end A112544.P8648359160789242913

namespace A112544

/-- `A003990(n+1)/(row(n)+1-col(n))` -/
def P8648359160789242913.Spec : Prop :=
  ∀ n, P8648359160789242913.a n = (A112544 (n + 1) : ℚ)

end A112544

/-! ## A112544.P2359688418383332460

`A002260(n+1)/gcd(col(n)+1, row(n)+2)`
-/

namespace A112544.P2359688418383332460
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002260 (n + 1) : ℚ) / (Nat.gcd (SequenceMachineLib.triCol n + 1) (SequenceMachineLib.triRow n + 2) : ℚ)

end

end A112544.P2359688418383332460

namespace A112544

/-- `A002260(n+1)/gcd(col(n)+1, row(n)+2)` -/
def P2359688418383332460.Spec : Prop :=
  ∀ n, P2359688418383332460.a n = (A112544 (n + 1) : ℚ)

end A112544

/-! ## A112544.P13141297545536802942

`A074909(n)/A050169(n+1)`
-/

namespace A112544.P13141297545536802942
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A074909 n : ℚ) / (A050169 (n + 1) : ℚ)

end

end A112544.P13141297545536802942

namespace A112544

/-- `A074909(n)/A050169(n+1)` -/
def P13141297545536802942.Spec : Prop :=
  ∀ n, P13141297545536802942.a n = (A112544 (n + 1) : ℚ)

end A112544

/-! ## A112544.P8318863583678352913

`A106448(n+1)-A112543(n+1)`
-/

namespace A112544.P8318863583678352913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106448 (n + 1) - A112543 (n + 1)

end

end A112544.P8318863583678352913

namespace A112544

/-- `A106448(n+1)-A112543(n+1)` -/
def P8318863583678352913.Spec : Prop :=
  ∀ n, P8318863583678352913.a n = A112544 (n + 1)

end A112544

/-! ## A112544.P180911645298227041

`A002260(n+1)/A003989(n+1)`
-/

namespace A112544.P180911645298227041
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002260 (n + 1) : ℚ) / (A003989 (n + 1) : ℚ)

end

end A112544.P180911645298227041

namespace A112544

/-- `A002260(n+1)/A003989(n+1)` -/
def P180911645298227041.Spec : Prop :=
  ∀ n, P180911645298227041.a n = (A112544 (n + 1) : ℚ)

end A112544

/-! ## A112544.P14389453121865027483

`(A002262(n)+1)/A003989(n+1)`
-/

namespace A112544.P14389453121865027483
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002262 n + 1 : ℚ) / (A003989 (n + 1) : ℚ)

end

end A112544.P14389453121865027483

namespace A112544

/-- `(A002262(n)+1)/A003989(n+1)` -/
def P14389453121865027483.Spec : Prop :=
  ∀ n, P14389453121865027483.a n = (A112544 (n + 1) : ℚ)

end A112544

/-! ## A112544.P9210797736961510739

`A003990(n+1)/A004736(n+1)`
-/

namespace A112544.P9210797736961510739
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003990 (n + 1) : ℚ) / (A004736 (n + 1) : ℚ)

end

end A112544.P9210797736961510739

namespace A112544

/-- `A003990(n+1)/A004736(n+1)` -/
def P9210797736961510739.Spec : Prop :=
  ∀ n, P9210797736961510739.a n = (A112544 (n + 1) : ℚ)

end A112544

/-! ## A112544.P14382767898512702621

`A167192(2*A004736(n+1)+n)`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A112544

/-- `A167192(2*A004736(n+1)+n)` -/
def P14382767898512702621.Spec : Prop :=
  ∀ n, P14382767898512702621.a n = A112544 (n + 1)

theorem P14382767898512702621.correct : P14382767898512702621.Spec := by
  intro n
  simp only [A112544, Nat.add_sub_cancel]

end A112544

/-! ## A112544.P1829916387835438041

`A089913(n+1)/A112543(n+1)`
-/

namespace A112544.P1829916387835438041
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A089913 (n + 1) : ℚ) / (A112543 (n + 1) : ℚ)

end

end A112544.P1829916387835438041

namespace A112544

/-- `A089913(n+1)/A112543(n+1)` -/
def P1829916387835438041.Spec : Prop :=
  ∀ n, P1829916387835438041.a n = (A112544 (n + 1) : ℚ)

end A112544

/-! ## A112544.P14064902433198988855

`A089913(n+1)²/A322550(n+1)`
-/

namespace A112544.P14064902433198988855
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A089913 (n + 1) ^ 2 : ℚ) / (A322550 (n + 1) : ℚ)

end

end A112544.P14064902433198988855

namespace A112544

/-- `A089913(n+1)²/A322550(n+1)` -/
def P14064902433198988855.Spec : Prop :=
  ∀ n, P14064902433198988855.a n = (A112544 (n + 1) : ℚ)

end A112544

/-! ## A112544.P10721971919675609656

`A322550(n+1)/A112543(n+1)²`
-/

namespace A112544.P10721971919675609656
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A322550 (n + 1) : ℚ) / (A112543 (n + 1) ^ 2 : ℚ)

end

end A112544.P10721971919675609656

namespace A112544

/-- `A322550(n+1)/A112543(n+1)²` -/
def P10721971919675609656.Spec : Prop :=
  ∀ n, P10721971919675609656.a n = (A112544 (n + 1) : ℚ)

end A112544

/-! ## A112544.P10291363692941767837

`A057555(2*n+1)/A003989(n+1)`
-/

namespace A112544.P10291363692941767837
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A057555 (2 * n + 1) : ℚ) / (A003989 (n + 1) : ℚ)

end

end A112544.P10291363692941767837

namespace A112544

/-- `A057555(2*n+1)/A003989(n+1)` -/
def P10291363692941767837.Spec : Prop :=
  ∀ n, P10291363692941767837.a n = (A112544 (n + 1) : ℚ)

end A112544

/-! ## A112544.P8077200723145948050

`A051173(A080036(n))/(A080036(n)-n)`
-/

namespace A112544.P8077200723145948050
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A051173 (A080036 n).toNat : ℚ) / (A080036 n - (n : ℤ) : ℚ)

end

end A112544.P8077200723145948050

namespace A112544

/-- `A051173(A080036(n))/(A080036(n)-n)` -/
def P8077200723145948050.Spec : Prop :=
  ∀ n, P8077200723145948050.a n = (A112544 (n + 1) : ℚ)

end A112544

/-! ## A112544.P12428015904479608229

`A004736(A038722(n+1))/A003989(n+1)`
-/

namespace A112544.P12428015904479608229
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004736 (A038722 (n + 1)).toNat : ℚ) / (A003989 (n + 1) : ℚ)

end

end A112544.P12428015904479608229

namespace A112544

/-- `A004736(A038722(n+1))/A003989(n+1)` -/
def P12428015904479608229.Spec : Prop :=
  ∀ n, P12428015904479608229.a n = (A112544 (n + 1) : ℚ)

end A112544

/-! ## A112544.P9083062480226578251

`A002260(n+1)*A003990(n+1)/A003991(n+1)`
-/

namespace A112544.P9083062480226578251
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002260 (n + 1) * A003990 (n + 1) : ℚ) / (A003991 (n + 1) : ℚ)

end

end A112544.P9083062480226578251

namespace A112544

/-- `A002260(n+1)*A003990(n+1)/A003991(n+1)` -/
def P9083062480226578251.Spec : Prop :=
  ∀ n, P9083062480226578251.a n = (A112544 (n + 1) : ℚ)

end A112544

/-!
# A112546: Lengths of the loop of the sequences "Sum of last n digits" beginning with (n-1) zeros followed by digit 1.

The programs for A112546, there is no canonical definition to state claims against.
-/

/-! ## A112546.P688046063064976358

`A112583(A001096(n+1))`
-/

namespace A112546.P688046063064976358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112583 (A001096 (n + 1)).toNat

end

end A112546.P688046063064976358

/-!
# A112547: Lengths of the loop of the sequences "Sum of last n digits" beginning with (n-1) zeros followed by digit 2.

The programs for A112547, there is no canonical definition to state claims against.
-/

/-! ## A112547.P13313376746981055839

`A026504(A115761(n+1))+A000035(n)`
-/

namespace A112547.P13313376746981055839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026504 (A115761 (n + 1)).toNat + A000035 n

end

end A112547.P13313376746981055839

/-!
# A112548: Numbers k such that the numerator of Bernoulli(k)/k is (apart from sign) prime.

The programs for A112548, there is no canonical definition to state claims against.
-/

/-! ## A112548.P12660209609265024169

`A119766(A065475(n+1)+6)`
-/

namespace A112548.P12660209609265024169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119766 (A065475 (n + 1) + 6).toNat

end

end A112548.P12660209609265024169

/-! ## A112548.P14043517477531607786

`∩[2*n, A250220(n+1)]`
-/

namespace A112548.P14043517477531607786
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250220 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A112548.P14043517477531607786

/-! ## A112548.P4356192384009370369

`filter[A250220(n+1), A059841(#)]`
-/

namespace A112548.P4356192384009370369
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250220 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A059841 (f1 j).toNat = 1) n)

end

end A112548.P4356192384009370369

/-! ## A112548.P3852467838357028533

`filter[A250220(n+1), A135528(#)]`
-/

namespace A112548.P3852467838357028533
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250220 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A135528 (f1 j).toNat = 1) n)

end

end A112548.P3852467838357028533

/-! ## A112548.P2803913819714067059

`filter[A250220(n+1), A266591(#)]`
-/

namespace A112548.P2803913819714067059
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250220 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A266591 (f1 j).toNat = 1) n)

end

end A112548.P2803913819714067059

/-!
# A112549: Lengths of the loop of the sequences "Sum of last n digits" beginning with (n-1) zeros followed by digit 3.

The programs for A112549, there is no canonical definition to state claims against.
-/

/-! ## A112549.P11510570335306990082

`A112585(n+1)%A246149(A246119(n))`
-/

namespace A112549.P11510570335306990082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A112585 (n + 1)) (A246149 (A246119 n).toNat)

end

end A112549.P11510570335306990082

/-!
# A112552: A modified Chebyshev transform of the second kind.

The programs for A112552, the canonical program `A112552.P15352719092764077282` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A112552 has offset 0).

The definition of A112552 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A049310, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A112552.P15352719092764077282

`A049310(C(row(n)+2, 2)+col(n)+1)`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A112552

/-- `A049310(C(row(n)+2, 2)+col(n)+1)` -/
def P15352719092764077282.Spec : Prop :=
  ∀ n, P15352719092764077282.a n = A112552 n

theorem P15352719092764077282.correct : P15352719092764077282.Spec := by
  intro n
  simp only [A112552]

end A112552

/-! ## A112552.P1823481631575345107

`A117179(n)+T(n-2,k)` with `a(0)=1`
-/

namespace A112552.P1823481631575345107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A117179 n + SequenceMachineLib.triUp2 a n

end

end A112552.P1823481631575345107

namespace A112552

/-- `A117179(n)+T(n-2,k)` -/
def P1823481631575345107.Spec : Prop :=
  ∀ n, P1823481631575345107.a n = A112552 n

end A112552

/-! ## A112552.P4800797345820572485

`A049310(n)-T(n-2,k)` with `a(0)=1`
-/

namespace A112552.P4800797345820572485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A049310 n - SequenceMachineLib.triUp2 a n

end

end A112552.P4800797345820572485

namespace A112552

/-- `A049310(n)-T(n-2,k)` -/
def P4800797345820572485.Spec : Prop :=
  ∀ n, P4800797345820572485.a n = A112552 n

end A112552

/-! ## A112552.P47081054228314261

`A030111(n+1)*A369736(n)`
-/

namespace A112552.P47081054228314261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030111 (n + 1) * A369736 n

end

end A112552.P47081054228314261

namespace A112552

/-- `A030111(n+1)*A369736(n)` -/
def P47081054228314261.Spec : Prop :=
  ∀ n, P47081054228314261.a n = A112552 n

end A112552

/-! ## A112552.P5263715720077584040

`A030111(n+1)/A046854(n)*A049310(n)`
-/

namespace A112552.P5263715720077584040
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A030111 (n + 1) : ℚ) / (A046854 n : ℚ) * (A049310 n : ℚ)

end

end A112552.P5263715720077584040

namespace A112552

/-- `A030111(n+1)/A046854(n)*A049310(n)` -/
def P5263715720077584040.Spec : Prop :=
  ∀ n, P5263715720077584040.a n = (A112552 n : ℚ)

end A112552

/-! ## A112552.P1923538371604757459

`A053119(A061579(n))-T(n-2,k)` with `a(0)=1`
-/

namespace A112552.P1923538371604757459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A053119 (A061579 n).toNat - SequenceMachineLib.triUp2 a n

end

end A112552.P1923538371604757459

namespace A112552

/-- `A053119(A061579(n))-T(n-2,k)` -/
def P1923538371604757459.Spec : Prop :=
  ∀ n, P1923538371604757459.a n = A112552 n

end A112552

/-! ## A112552.P12340361199809135232

`A049310(comp[∑[n]])`
-/

namespace A112552.P12340361199809135232
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049310 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A112552.P12340361199809135232

namespace A112552

/-- `A049310(comp[∑[n]])` -/
def P12340361199809135232.Spec : Prop :=
  ∀ n, P12340361199809135232.a n = A112552 n

end A112552

/-! ## A112552.P4534578175108158083

`A049310(A014132(n+1)-A000007(n))+A000007(n)`
-/

namespace A112552.P4534578175108158083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049310 (A014132 (n + 1) - A000007 n).toNat + A000007 n

end

end A112552.P4534578175108158083

namespace A112552

/-- `A049310(A014132(n+1)-A000007(n))+A000007(n)` -/
def P4534578175108158083.Spec : Prop :=
  ∀ n, P4534578175108158083.a n = A112552 n

end A112552

/-! ## A112552.P4031184373480242987

`A053119(A099375(n)+n)`
-/

namespace A112552.P4031184373480242987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053119 (A099375 n + (n : ℤ)).toNat

end

end A112552.P4031184373480242987

namespace A112552

/-- `A053119(A099375(n)+n)` -/
def P4031184373480242987.Spec : Prop :=
  ∀ n, P4031184373480242987.a n = A112552 n

end A112552

/-! ## A112552.P11645172954587523021

`A294519(n)/A134199(n)`
-/

namespace A112552.P11645172954587523021
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A294519 n : ℚ) / (A134199 n : ℚ)

end

end A112552.P11645172954587523021

namespace A112552

/-- `A294519(n)/A134199(n)` -/
def P11645172954587523021.Spec : Prop :=
  ∀ n, P11645172954587523021.a n = (A112552 n : ℚ)

end A112552

/-!
# A112553: Expansion of 1/( (1+x^2)*(1-x+x^2) ).

The programs for A112553, the canonical program `A112553.P15855162265589362747` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A112553 has offset 0).

The definition of A112553 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-x+2x^2-x^3+x^4))` (program `A112553.P15855162265589362747`, by `A112553.P15855162265589362747.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A112553.P15855162265589362747

`ogf(1/(1-x+2x^2-x^3+x^4))`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A112553

/-- `ogf(1/(1-x+2x^2-x^3+x^4))` -/
def P15855162265589362747.Spec : Prop :=
  ∀ n, P15855162265589362747.a n = A112553 n

theorem P15855162265589362747.correct : P15855162265589362747.Spec := by
  intro n
  simp only [A112553]

end A112553

/-!
# A112554: Riordan array (c(x^2)^2, x*c(x^2)), c(x) the g.f. of A000108.

The programs for A112554, the canonical program `A112554.P4702498631040345091` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A112554 has offset 0).

The definition of A112554 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A112554.P4702498631040345091

`T(n-1,k-1)+T(n-1,k+1)+T(n-2,k)*a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A112554

/-- `T(n-1,k-1)+T(n-1,k+1)+T(n-2,k)*a(n-1)` -/
def P4702498631040345091.Spec : Prop :=
  ∀ n, (P4702498631040345091.a n : ℤ) = A112554 n

theorem P4702498631040345091.correct : P4702498631040345091.Spec := by
  intro n
  simp only [A112554]

end A112554

/-! ## A112554.P2988433637971747730

`T(row(n)-2, T(n-1,k-1)+col(n))+T(n-1,k-1)+T(n-1,k+1)` with `a(0)=1`
-/

namespace A112554.P2988433637971747730
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 2) (SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triCol n : ℤ) + SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUpRight a n

end

end A112554.P2988433637971747730

namespace A112554

/-- `T(row(n)-2, T(n-1,k-1)+col(n))+T(n-1,k-1)+T(n-1,k+1)` -/
def P2988433637971747730.Spec : Prop :=
  ∀ n, (P2988433637971747730.a n : ℤ) = A112554 n

end A112554

/-! ## A112554.P2835889531649606335

`A053121(comp[∑[n]])`
-/

namespace A112554.P2835889531649606335
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053121 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A112554.P2835889531649606335

namespace A112554

/-- `A053121(comp[∑[n]])` -/
def P2835889531649606335.Spec : Prop :=
  ∀ n, P2835889531649606335.a n = A112554 n

end A112554

/-! ## A112554.P16392312536809634503

`A053121(n)+T(n-1,k+1)` with `a(0)=1`
-/

namespace A112554.P16392312536809634503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A053121 n + SequenceMachineLib.triUpRight a n

end

end A112554.P16392312536809634503

namespace A112554

/-- `A053121(n)+T(n-1,k+1)` -/
def P16392312536809634503.Spec : Prop :=
  ∀ n, P16392312536809634503.a n = A112554 n

end A112554

/-! ## A112554.P6072652381832539386

`A053121(A014132(n+1)-A000007(n))+A000007(n)`
-/

namespace A112554.P6072652381832539386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053121 (A014132 (n + 1) - A000007 n).toNat + A000007 n

end

end A112554.P6072652381832539386

namespace A112554

/-- `A053121(A014132(n+1)-A000007(n))+A000007(n)` -/
def P6072652381832539386.Spec : Prop :=
  ∀ n, P6072652381832539386.a n = A112554 n

end A112554

/-! ## A112554.P5197980477793440026

`A052173(A380649(n+1))`
-/

namespace A112554.P5197980477793440026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052173 (A380649 (n + 1)).toNat

end

end A112554.P5197980477793440026

namespace A112554

/-- `A052173(A380649(n+1))` -/
def P5197980477793440026.Spec : Prop :=
  ∀ n, P5197980477793440026.a n = A112554 n

end A112554

/-!
# A112555: Triangle T, read by rows, such that the m-th matrix power satisfies T^m = I + m*(T - I) and consequently the matrix logarithm satisfies log(T) = T - I, where I is the identity matrix.

The programs for A112555, the canonical program `A112555.P4659281534243673223` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A112555 has offset 0).

The definition of A112555 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A112555.P7870865499748146190

`T(row(n)-2, col(n)-2)+T(n-2,k-1)-T(n-1,k)` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A112555.P7870865499748146190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 2) ((SequenceMachineLib.triCol n : ℤ) - 2) + SequenceMachineLib.triUp2Left a n - SequenceMachineLib.triUp a n

end

end A112555.P7870865499748146190

namespace A112555

/-- `T(row(n)-2, col(n)-2)+T(n-2,k-1)-T(n-1,k)` -/
def P7870865499748146190.Spec : Prop :=
  ∀ n, P7870865499748146190.a n = A112555 n

end A112555

/-! ## A112555.P9140191433958403392

`A108561(n)/(-1)^∑[char[∑[n+2]]]`
-/

namespace A112555.P9140191433958403392
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A108561 n : ℚ) / ((-1) ^ (∑ j ∈ Finset.range (n + 1), f1 j) : ℚ)

end

end A112555.P9140191433958403392

namespace A112555

/-- `A108561(n)/(-1)^∑[char[∑[n+2]]]` -/
def P9140191433958403392.Spec : Prop :=
  ∀ n, P9140191433958403392.a n = (A112555 n : ℚ)

end A112555

/-! ## A112555.P4659281534243673223

`A108561(n)*A108561(∑[A127648(n)]-1)`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A112555

/-- `A108561(n)*A108561(∑[A127648(n)]-1)` -/
def P4659281534243673223.Spec : Prop :=
  ∀ n, P4659281534243673223.a n = A112555 n

theorem P4659281534243673223.correct : P4659281534243673223.Spec := by
  intro n
  simp only [A112555]

end A112555

/-! ## A112555.P14207197639747575113

`A033999(A002024(n+2))*A108561(n)`
-/

namespace A112555.P14207197639747575113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 (A002024 (n + 2)).toNat * A108561 n

end

end A112555.P14207197639747575113

namespace A112555

/-- `A033999(A002024(n+2))*A108561(n)` -/
def P14207197639747575113.Spec : Prop :=
  ∀ n, P14207197639747575113.a n = A112555 n

end A112555

/-! ## A112555.P7030186251425127585

`Δ[-A010751(n+1)]*A108561(n)`
-/

namespace A112555.P7030186251425127585
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A010751 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A108561 n

end

end A112555.P7030186251425127585

namespace A112555

/-- `Δ[-A010751(n+1)]*A108561(n)` -/
def P7030186251425127585.Spec : Prop :=
  ∀ n, P7030186251425127585.a n = A112555 n

end A112555

/-! ## A112555.P15119417472734880363

`A108561(n)*A122188(n+1)`
-/

namespace A112555.P15119417472734880363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108561 n * A122188 (n + 1)

end

end A112555.P15119417472734880363

namespace A112555

/-- `A108561(n)*A122188(n+1)` -/
def P15119417472734880363.Spec : Prop :=
  ∀ n, P15119417472734880363.a n = A112555 n

end A112555

/-! ## A112555.P11429591406812939488

`A112465(A061579(n))*A122188(n+1)`
-/

namespace A112555.P11429591406812939488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112465 (A061579 n).toNat * A122188 (n + 1)

end

end A112555.P11429591406812939488

namespace A112555

/-- `A112465(A061579(n))*A122188(n+1)` -/
def P11429591406812939488.Spec : Prop :=
  ∀ n, P11429591406812939488.a n = A112555 n

end A112555

/-! ## A112555.P701844588635249728

`A112465(A114327(n)+n)*A122188(n+1)`
-/

namespace A112555.P701844588635249728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112465 (A114327 n + (n : ℤ)).toNat * A122188 (n + 1)

end

end A112555.P701844588635249728

namespace A112555

/-- `A112465(A114327(n)+n)*A122188(n+1)` -/
def P701844588635249728.Spec : Prop :=
  ∀ n, P701844588635249728.a n = A112555 n

end A112555

/-! ## A112555.P8148143527956454527

`(2*A059259(n)-A007318(n))*A122188(n+1)`
-/

namespace A112555.P8148143527956454527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * A059259 n - A007318 n) * A122188 (n + 1)

end

end A112555.P8148143527956454527

namespace A112555

/-- `(2*A059259(n)-A007318(n))*A122188(n+1)` -/
def P8148143527956454527.Spec : Prop :=
  ∀ n, P8148143527956454527.a n = A112555 n

end A112555

/-! ## A112555.P7379965613925969498

`A108561(n)%A014574(n+1)/A122188(n+1)`
-/

namespace A112555.P7379965613925969498
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.tmod (A108561 n) (A014574 (n + 1)) : ℚ) / (A122188 (n + 1) : ℚ)

end

end A112555.P7379965613925969498

namespace A112555

/-- `A108561(n)%A014574(n+1)/A122188(n+1)` -/
def P7379965613925969498.Spec : Prop :=
  ∀ n, P7379965613925969498.a n = (A112555 n : ℚ)

end A112555

/-!
# A112556: Sums of squared terms in rows of triangle A112555.

The programs for A112556, the canonical program `A112556.P12431749656610637596` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A112556 has offset 0).

The definition of A112556 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 170 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A112556.P17669899404319142127

`A116466(2*n)`
-/

namespace A112556.P17669899404319142127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116466 (2 * n)

end

end A112556.P17669899404319142127

namespace A112556

/-- `A116466(2*n)` -/
def P17669899404319142127.Spec : Prop :=
  ∀ n, P17669899404319142127.a n = A112556 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17669899404319142127.correct : P17669899404319142127.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A112556] [A112556.P17669899404319142127.a, A112556.P12431749656610637596.a] [A116466, A116466.P2154189998451542687.a, A120305, A120305.P7501613952261659235.a, A000034, A000034.P10773112074177680709.a, A004526, A004526.P10084182425416171735.a, A026638, A026638.P13184439560798616966.a]

end A112556

/-! ## A112556.P9520223965389800953

`A116466(Δ[n²])/2`
-/

namespace A112556.P9520223965389800953
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A116466 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat : ℚ) / 2

end

end A112556.P9520223965389800953

namespace A112556

/-- `A116466(Δ[n²])/2` -/
def P9520223965389800953.Spec : Prop :=
  ∀ n, P9520223965389800953.a n = (A112556 n : ℚ)

end A112556

/-! ## A112556.P11538388728529386759

`A072547(n)+a(n-1)` with `a(0)=1`
-/

namespace A112556.P11538388728529386759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A072547 n + a (n - 1)

end

end A112556.P11538388728529386759

namespace A112556

/-- `A072547(n)+a(n-1)` -/
def P11538388728529386759.Spec : Prop :=
  ∀ n, P11538388728529386759.a n = A112556 n

end A112556

/-! ## A112556.P17487395952521993977

`∑[A072547(round(sqrt(n²+1)))]`
-/

namespace A112556.P17487395952521993977
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072547 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A112556.P17487395952521993977

namespace A112556

/-- `∑[A072547(round(sqrt(n²+1)))]` -/
def P17487395952521993977.Spec : Prop :=
  ∀ n, P17487395952521993977.a n = A112556 n

end A112556

/-! ## A112556.P12431749656610637596

`A120305(n-1)-or(-1, a(n-1))` with `a(0)=1`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A112556

/-- `A120305(n-1)-or(-1, a(n-1))` -/
def P12431749656610637596.Spec : Prop :=
  ∀ n, P12431749656610637596.a n = A112556 n

theorem P12431749656610637596.correct : P12431749656610637596.Spec := by
  intro n
  simp only [A112556]

end A112556

/-! ## A112556.P140187436957725314

`∑[A072547(n+1)]+1-A072547(n+1)`
-/

namespace A112556.P140187436957725314
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072547 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (1 - A072547 (n + 1))

end

end A112556.P140187436957725314

namespace A112556

/-- `∑[A072547(n+1)]+1-A072547(n+1)` -/
def P140187436957725314.Spec : Prop :=
  ∀ n, P140187436957725314.a n = A112556 n

end A112556

/-! ## A112556.P17045575510886315755

`∑[A201635(A003600(n)-A000125(n))]`
-/

namespace A112556.P17045575510886315755
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201635 (A003600 n - A000125 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A112556.P17045575510886315755

namespace A112556

/-- `∑[A201635(A003600(n)-A000125(n))]` -/
def P17045575510886315755.Spec : Prop :=
  ∀ n, P17045575510886315755.a n = A112556 n

end A112556

/-! ## A112556.P1181136902923301544

`∑[A108561(2*(n²-n))]`
-/

namespace A112556.P1181136902923301544
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108561 (2 * ((n ^ 2 : ℤ) - (n : ℤ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A112556.P1181136902923301544

namespace A112556

/-- `∑[A108561(2*(n²-n))]` -/
def P1181136902923301544.Spec : Prop :=
  ∀ n, P1181136902923301544.a n = A112556 n

end A112556

/-!
# A112557: Smallest number of stones in Tchoukaillon (or Mancala, or Kalahari) solitaire which make use of (2*n-1)-th hole for n>=1; a bisection of A002491.

The programs for A112557, there is no canonical definition to state claims against.
-/

/-! ## A112557.P7858879613634447143

`A002491(2*n+1)`
-/

namespace A112557.P7858879613634447143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002491 (2 * n + 1)

end

end A112557.P7858879613634447143

/-! ## A112557.P2164989880803169151

`1+A007952(2*n)`
-/

namespace A112557.P2164989880803169151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A007952 (2 * n)

end

end A112557.P2164989880803169151

/-! ## A112557.P2432827561005009731

`A108696(2*(1+n))-1`
-/

namespace A112557.P2432827561005009731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108696 (2 * (1 + n)) - 1

end

end A112557.P2432827561005009731

/-! ## A112557.P9029133769713134074

`record[A002491(n+2)^(n%2)]`
-/

namespace A112557.P9029133769713134074
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002491 (n + 2) ^ (n % 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A112557.P9029133769713134074

/-! ## A112557.P15090805150369324341

`record[gcd(and(1, n), A002491(n+1))]`
-/

namespace A112557.P15090805150369324341
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (Nat.land 1 n : ℤ) (A002491 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A112557.P15090805150369324341

/-! ## A112557.P10455373693669836068

`record[(and(1, n)+1)*A104738(n+1)]`
-/

namespace A112557.P10455373693669836068
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.land 1 n + 1 : ℤ) * A104738 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A112557.P10455373693669836068

/-! ## A112557.P14486499881808540600

`2*A104738(2*n+1)-A028913(2*n)`
-/

namespace A112557.P14486499881808540600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A104738 (2 * n + 1) - A028913 (2 * n)

end

end A112557.P14486499881808540600

/-! ## A112557.P12669421453995084280

`A113749(A055998(n+2))`
-/

namespace A112557.P12669421453995084280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113749 (A055998 (n + 2)).toNat

end

end A112557.P12669421453995084280

/-! ## A112557.P10234569911611576038

`A113749((n+2)*(2*n+1))`
-/

namespace A112557.P10234569911611576038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113749 ((n + 2) * (2 * n + 1))

end

end A112557.P10234569911611576038

/-! ## A112557.P2011207722154562772

`A399877(A099061(n))`
-/

namespace A112557.P2011207722154562772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399877 (A099061 n).toNat

end

end A112557.P2011207722154562772

/-!
# A112558: Generalized Mancala solitaire (A002491); to get n-th term, start with n and successively round up to next 4 multiples of n-1, n-2, ..., 1, for n>=1.

The programs for A112558, there is no canonical definition to state claims against.
-/

/-! ## A112558.P8344475880150246692

`A113749(A046691(3+n))`
-/

namespace A112558.P8344475880150246692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113749 (A046691 (3 + n)).toNat

end

end A112558.P8344475880150246692

/-! ## A112558.P13699381972764894855

`A278492(A062725(n))`
-/

namespace A112558.P13699381972764894855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278492 (A062725 n).toNat

end

end A112558.P13699381972764894855

/-! ## A112558.P15863931465986925809

`A278493(A062728(n))`
-/

namespace A112558.P15863931465986925809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278493 (A062728 n).toNat

end

end A112558.P15863931465986925809

/-! ## A112558.P88032973276257472

`A325366(A389316(n+1))`
-/

namespace A112558.P88032973276257472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325366 (A389316 (n + 1)).toNat

end

end A112558.P88032973276257472

/-!
# A112559: Numbers k such that both k and 4k + 1 are in A005098.

The programs for A112559, the canonical program `A112559.P6599729816699024788` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A112559 has offset 1).

The definition of A112559 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1738 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A112559.P13101339306642522586

`3*A179652(n+1)`
-/

namespace A112559.P13101339306642522586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A179652 (n + 1)

end

end A112559.P13101339306642522586

namespace A112559

/-- `3*A179652(n+1)` -/
def P13101339306642522586.Spec : Prop :=
  ∀ n, P13101339306642522586.a n = A112559 (n + 1)

end A112559

/-! ## A112559.P6599729816699024788

`floor(A113601(1+n)/4)`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A112559

/-- `floor(A113601(1+n)/4)` -/
def P6599729816699024788.Spec : Prop :=
  ∀ n, P6599729816699024788.a n = A112559 (n + 1)

theorem P6599729816699024788.correct : P6599729816699024788.Spec := by
  intro n
  simp only [A112559, Nat.add_sub_cancel]

end A112559

/-! ## A112559.P13251287230728908001

`(A113601(n+1)-1)/4`
-/

namespace A112559.P13251287230728908001
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A113601 (n + 1) - 1 : ℚ) / 4

end

end A112559.P13251287230728908001

namespace A112559

/-- `(A113601(n+1)-1)/4` -/
def P13251287230728908001.Spec : Prop :=
  ∀ n, P13251287230728908001.a n = (A112559 (n + 1) : ℚ)

end A112559

/-! ## A112559.P10309179441571495079

`floor(p?[4*A002144(n+1)+1]/16)`
-/

namespace A112559.P10309179441571495079
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A002144 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) : ℚ) / 16⌋

end

end A112559.P10309179441571495079

namespace A112559

/-- `floor(p?[4*A002144(n+1)+1]/16)` -/
def P10309179441571495079.Spec : Prop :=
  ∀ n, P10309179441571495079.a n = A112559 (n + 1)

end A112559

/-! ## A112559.P8259114164826809962

`∩[A005098(n+1), A127590(n+1)]`
-/

namespace A112559.P8259114164826809962
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005098 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127590 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A112559.P8259114164826809962

namespace A112559

/-- `∩[A005098(n+1), A127590(n+1)]` -/
def P8259114164826809962.Spec : Prop :=
  ∀ n, (P8259114164826809962.a n : ℤ) = A112559 (n + 1)

end A112559

/-! ## A112559.P8339544802427055938

`floor(p?[2*A294091(n+1)-1]/16)`
-/

namespace A112559.P8339544802427055938
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A294091 (n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) : ℚ) / 16⌋

end

end A112559.P8339544802427055938

namespace A112559

/-- `floor(p?[2*A294091(n+1)-1]/16)` -/
def P8339544802427055938.Spec : Prop :=
  ∀ n, P8339544802427055938.a n = A112559 (n + 1)

end A112559

/-! ## A112559.P642979444143361486

`A110963(A113601(n+1)-4)`
-/

namespace A112559.P642979444143361486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110963 (A113601 (n + 1) - 4).toNat

end

end A112559.P642979444143361486

namespace A112559

/-- `A110963(A113601(n+1)-4)` -/
def P642979444143361486.Spec : Prop :=
  ∀ n, P642979444143361486.a n = A112559 (n + 1)

end A112559

/-! ## A112559.P4289532943251597353

`A103391(A113601(n+1)-6)`
-/

namespace A112559.P4289532943251597353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103391 (A113601 (n + 1) - 6).toNat

end

end A112559.P4289532943251597353

namespace A112559

/-- `A103391(A113601(n+1)-6)` -/
def P4289532943251597353.Spec : Prop :=
  ∀ n, P4289532943251597353.a n = A112559 (n + 1)

end A112559

/-! ## A112559.P3078280260778123386

`floor(p?[A000203(A055131(n))-3]/16)`
-/

namespace A112559.P3078280260778123386
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A055131 n).toNat - 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) : ℚ) / 16⌋

end

end A112559.P3078280260778123386

namespace A112559

/-- `floor(p?[A000203(A055131(n))-3]/16)` -/
def P3078280260778123386.Spec : Prop :=
  ∀ n, P3078280260778123386.a n = A112559 (n + 1)

end A112559

/-! ## A112559.P3203153429191233235

`A002265(A113601(n+1))`
-/

namespace A112559.P3203153429191233235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 (A113601 (n + 1)).toNat

end

end A112559.P3203153429191233235

namespace A112559

/-- `A002265(A113601(n+1))` -/
def P3203153429191233235.Spec : Prop :=
  ∀ n, P3203153429191233235.a n = A112559 (n + 1)

end A112559

/-!
# A112560: Sieve performed by successive iterations of steps where step m is: keep m terms, remove the next 2 and repeat; as m = 1,2,3,.. the remaining terms form this sequence.

The programs for A112560, there is no canonical definition to state claims against.
-/

/-! ## A112560.P8172037510481681675

`A112564(∑[n+4]+2)`
-/

namespace A112560.P8172037510481681675
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112564 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A112560.P8172037510481681675

/-! ## A112560.P3769189048429946529

`record[A112564(n)-A280480(n+4)]`
-/

namespace A112560.P3769189048429946529
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112564 n - A280480 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A112560.P3769189048429946529

/-!
# A112561: Sieve performed by successive iterations of steps where step m is: keep m terms, remove the next 3 and repeat; as m = 1,2,3,.. the remaining terms form this sequence.

The programs for A112561, there is no canonical definition to state claims against.
-/

/-! ## A112561.P10978183758220706675

`A112564(∑[n+5]+5)`
-/

namespace A112561.P10978183758220706675
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112564 (∑ j ∈ Finset.range (n + 1), f1 j + 5)

end

end A112561.P10978183758220706675

/-! ## A112561.P398865113598058321

`A242118(A305105(n))+1`
-/

namespace A112561.P398865113598058321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242118 (A305105 n).toNat + 1

end

end A112561.P398865113598058321

/-!
# A112562: Sieve performed by successive iterations of steps where step m is: keep m terms, remove the next 4 and repeat; as m = 1,2,3,.. the remaining terms form this sequence.

The programs for A112562, there is no canonical definition to state claims against.
-/

/-! ## A112562.P15603149631977361304

`A112564(A055999(n+3))`
-/

namespace A112562.P15603149631977361304
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112564 (A055999 (n + 3)).toNat

end

end A112562.P15603149631977361304

/-!
# A112563: Sieve performed by successive iterations of steps where step m is: keep m terms, remove the next 5 and repeat; as m = 1,2,3,.. the remaining terms form this sequence.

The programs for A112563, there is no canonical definition to state claims against.
-/

/-! ## A112563.P5206063781678403557

`A112564(∑[n+7]+14)`
-/

namespace A112563.P5206063781678403557
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 7

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112564 (∑ j ∈ Finset.range (n + 1), f1 j + 14)

end

end A112563.P5206063781678403557

/-!
# A112564: Square array, read by ascending antidiagonals, where each row is a generalized Flavius Josephus sieve (A000960).

The programs for A112564, there is no canonical definition to state claims against.
-/

/-! ## A112564.P12988812928253286973

`A221167(A091234(n+1))+A113749(n+1)`
-/

namespace A112564.P12988812928253286973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221167 (A091234 (n + 1)).toNat + A113749 (n + 1)

end

end A112564.P12988812928253286973

/-! ## A112564.P14469862478269296665

`or(A040051(26*(n+1)²-1), A109225(n+1))`
-/

namespace A112564.P14469862478269296665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A040051 (26 * (n + 1) ^ 2 - 1)) (A109225 (n + 1))

end

end A112564.P14469862478269296665

/-! ## A112564.P9506624844666237494

`A111890(2*A047969(n))`
-/

namespace A112564.P9506624844666237494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111890 (2 * A047969 n).toNat

end

end A112564.P9506624844666237494

/-! ## A112564.P11133187261773962521

`A163352(A140995(n)+A133713(n+2))`
-/

namespace A112564.P11133187261773962521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163352 (A140995 n + A133713 (n + 2)).toNat

end

end A112564.P11133187261773962521

/-!
# A112565: Main diagonal of square table A112564 of generalized Flavius Josephus sieves.

The programs for A112565, there is no canonical definition to state claims against.
-/

/-! ## A112565.P15743328643022465284

`∑{#}[n, A112567(#)*A112567(n-#)]`
-/

namespace A112565.P15743328643022465284
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A112567 k * A112567 (n - k)

end

end A112565.P15743328643022465284

/-! ## A112565.P12236287766212887003

`A112564(∑[4*n])`
-/

namespace A112565.P12236287766212887003
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112564 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A112565.P12236287766212887003

/-!
# A112566: a(n) = (A112565(n) - 1)/n for n>=1.

The programs for A112566, there is no canonical definition to state claims against.
-/

/-! ## A112566.P5975357060136658798

`(A112565(n+1)-1)/(n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A112566.P5975357060136658798
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A112565 (n + 1) - 1 : ℚ) / (n + 1 : ℚ)

end

end A112566.P5975357060136658798

/-! ## A112566.P7541926383274370102

`A015112(n)+A004526(A128650(n+2))`
-/

namespace A112566.P7541926383274370102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015112 n + A004526 (A128650 (n + 2)).toNat

end

end A112566.P7541926383274370102

/-!
# A112567: Self-convolution equals A112565.

The programs for A112567, there is no canonical definition to state claims against.
-/

/-! ## A112567.P5489797202453999215

`A307824(ceil(exp(n-1)))`
-/

namespace A112567.P5489797202453999215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307824 ⌈Real.exp ((n : ℤ) - 1 : ℝ)⌉.toNat

end

end A112567.P5489797202453999215

/-! ## A112567.P1662798990622264974

`A324338(n!/2^-n-n)`
-/

namespace A112567.P1662798990622264974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324338 (SequenceMachineLib.roundAway ((Nat.factorial n : ℚ) / (2 : ℚ) ^ (-(n : ℤ) : ℤ) - (n : ℚ))).toNat

end

end A112567.P1662798990622264974

/-!
# A112568: Secondary diagonal of square table A112564 of generalized Flavius Josephus sieves.

The programs for A112568, there is no canonical definition to state claims against.
-/

/-! ## A112568.P3973043715581589970

`A112564(2*(n+1)²-1)`
-/

namespace A112568.P3973043715581589970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112564 (2 * (n + 1) ^ 2 - 1)

end

end A112568.P3973043715581589970

/-! ## A112568.P8676424578959372614

`record[A112564(lt[A114104(n+1), 2])]`
-/

namespace A112568.P8676424578959372614
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114104 (n + 1)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112564 (SequenceMachineLib.nth (fun j => f2 j < (f3 j : ℤ)) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A112568.P8676424578959372614

/-!
# A112575: Chebyshev transform of the second kind of the Pell numbers.

The programs for A112575, the canonical program `A112575.P15248625132262373415` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A112575 has offset 0).

The definition of A112575 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A112575.P15248625132262373415

`ogf(x/(1-2x+x^2-2x^3+x^4))`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A112575

/-- `ogf(x/(1-2x+x^2-2x^3+x^4))` -/
def P15248625132262373415.Spec : Prop :=
  ∀ n, P15248625132262373415.a n = A112575 n

theorem P15248625132262373415.correct : P15248625132262373415.Spec := by
  intro n
  simp only [A112575]

end A112575

/-! ## A112575.P12568196279514189982

`A100048(n)+a(n-2)` with `a(0)=0, a(1)=1`
-/

namespace A112575.P12568196279514189982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  A100048 n + a (n - 2)

end

end A112575.P12568196279514189982

namespace A112575

/-- `A100048(n)+a(n-2)` -/
def P12568196279514189982.Spec : Prop :=
  ∀ n, P12568196279514189982.a n = A112575 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12568196279514189982.correct : P12568196279514189982.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A112575] [A112575.P12568196279514189982.a, A112575.P15248625132262373415.a] [A100048, A100048.P13956110710116001576.a]

end A112575

/-! ## A112575.P5740499954684759289

`∑[(A027674(n+1)+A027674(n))/2]`
-/

namespace A112575.P5740499954684759289
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A027674 (n + 1) + A027674 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A112575.P5740499954684759289

namespace A112575

/-- `∑[(A027674(n+1)+A027674(n))/2]` -/
def P5740499954684759289.Spec : Prop :=
  ∀ n, P5740499954684759289.a n = (A112575 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P5740499954684759289.correct : P5740499954684759289.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A112575, Nat.add_sub_cancel, A112575.P5740499954684759289.f1, A112575.P5740499954684759289.a, A112575.P15248625132262373415.a, A027674, A027674.P14607552039919879899.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 10 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 10) [0, 1] [1, -2, 1, -2, 1] [1, -2, 0, 0, 0, 2, -1] [1, -4, 5, -4, 5, 0, -5, 4, -5, 4, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 8 - 5 = m + 3 by omega, show m + 3 < m + 8 by omega, show m + 9 - 1 = m + 8 by omega, show m + 8 < m + 9 by omega, show m + 9 - 2 = m + 7 by omega, show m + 7 < m + 9 by omega, show m + 9 - 3 = m + 6 by omega, show m + 6 < m + 9 by omega, show m + 9 - 4 = m + 5 by omega, show m + 5 < m + 9 by omega, show m + 9 - 5 = m + 4 by omega, show m + 4 < m + 9 by omega, show m + 10 - 1 = m + 9 by omega, show m + 9 < m + 10 by omega, show m + 10 - 2 = m + 8 by omega, show m + 8 < m + 10 by omega, show m + 10 - 3 = m + 7 by omega, show m + 7 < m + 10 by omega, show m + 10 - 4 = m + 6 by omega, show m + 6 < m + 10 by omega, show m + 10 - 5 = m + 5 by omega, show m + 5 < m + 10 by omega, show m + 11 - 1 = m + 10 by omega, show m + 10 < m + 11 by omega, show m + 11 - 2 = m + 9 by omega, show m + 9 < m + 11 by omega, show m + 11 - 3 = m + 8 by omega, show m + 8 < m + 11 by omega, show m + 11 - 4 = m + 7 by omega, show m + 7 < m + 11 by omega, show m + 11 - 5 = m + 6 by omega, show m + 6 < m + 11 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A112575

/-! ## A112575.P10936545293987378189

`A183324(n+1)-A367400(n)`
-/

namespace A112575.P10936545293987378189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183324 (n + 1) - A367400 n

end

end A112575.P10936545293987378189

namespace A112575

/-- `A183324(n+1)-A367400(n)` -/
def P10936545293987378189.Spec : Prop :=
  ∀ n, P10936545293987378189.a n = A112575 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10936545293987378189.correct : P10936545293987378189.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A112575] [A112575.P10936545293987378189.a, A112575.P15248625132262373415.a] [A183324, A183324.P6500009440408032523.a, A367400, A367400.P12110256212531602540.a, A288380, A288380.P11868395335621616048.a]

end A112575

/-! ## A112575.P6453634592878306532

`A183324(n+1)-Δ[A118870(n)]`
-/

namespace A112575.P6453634592878306532
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118870 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183324 (n + 1) - (f1 (n + 1) - f1 n)

end

end A112575.P6453634592878306532

namespace A112575

/-- `A183324(n+1)-Δ[A118870(n)]` -/
def P6453634592878306532.Spec : Prop :=
  ∀ n, P6453634592878306532.a n = A112575 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P6453634592878306532.correct : P6453634592878306532.Spec := by
  sequence_tactic Tactics.window7_closers_references [A112575] [A112575.P6453634592878306532.f1, A112575.P6453634592878306532.a, A112575.P15248625132262373415.a] [A118870, A118870.P5488737142856365502.a, A183324, A183324.P6500009440408032523.a, A288380, A288380.P11868395335621616048.a]

end A112575

/-! ## A112575.P3287686698705476204

`A288380(n)-(Δ[A118870(n)]+1)`
-/

namespace A112575.P3287686698705476204
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118870 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288380 n - (f1 (n + 1) - f1 n + 1)

end

end A112575.P3287686698705476204

namespace A112575

/-- `A288380(n)-(Δ[A118870(n)]+1)` -/
def P3287686698705476204.Spec : Prop :=
  ∀ n, P3287686698705476204.a n = A112575 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3287686698705476204.correct : P3287686698705476204.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A112575, Nat.add_sub_cancel, A112575.P3287686698705476204.f1, A112575.P3287686698705476204.a, A112575.P15248625132262373415.a, A118870, A118870.P5488737142856365502.a, A288380, A288380.P11868395335621616048.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 9 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [0, 1] [1, -2, 1, -2, 1] [1, -3, 3, -3, 3, -1] [1, -5, 10, -14, 19, -19, 14, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 9 - 1 = m + 8 by omega, show m + 8 < m + 9 by omega, show m + 9 - 2 = m + 7 by omega, show m + 7 < m + 9 by omega, show m + 9 - 3 = m + 6 by omega, show m + 6 < m + 9 by omega, show m + 9 - 4 = m + 5 by omega, show m + 5 < m + 9 by omega, show m + 10 - 1 = m + 9 by omega, show m + 9 < m + 10 by omega, show m + 10 - 2 = m + 8 by omega, show m + 8 < m + 10 by omega, show m + 10 - 3 = m + 7 by omega, show m + 7 < m + 10 by omega, show m + 10 - 4 = m + 6 by omega, show m + 6 < m + 10 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, show m + 8 - 5 = m + 3 by omega, show m + 3 < m + 8 by omega, show m + 9 - 5 = m + 4 by omega, show m + 4 < m + 9 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A112575

/-! ## A112575.P16185438608092774685

`A183324(A000027(n+1))%Δ[A118870(n)]`
-/

namespace A112575.P16185438608092774685
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118870 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A183324 (A000027 (n + 1)).toNat) (f1 (n + 1) - f1 n)

end

end A112575.P16185438608092774685

namespace A112575

/-- `A183324(A000027(n+1))%Δ[A118870(n)]` -/
def P16185438608092774685.Spec : Prop :=
  ∀ n, P16185438608092774685.a n = A112575 n

end A112575

/-! ## A112575.P15847983178099846303

`A100048(n)+A118870(n)-Δ[A118870(n)]`
-/

namespace A112575.P15847983178099846303
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118870 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100048 n + (A118870 n - (f1 (n + 1) - f1 n))

end

end A112575.P15847983178099846303

namespace A112575

/-- `A100048(n)+A118870(n)-Δ[A118870(n)]` -/
def P15847983178099846303.Spec : Prop :=
  ∀ n, P15847983178099846303.a n = A112575 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15847983178099846303.correct : P15847983178099846303.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A112575, Nat.add_sub_cancel, A112575.P15847983178099846303.f1, A112575.P15847983178099846303.a, A112575.P15248625132262373415.a, A100048, A100048.P13956110710116001576.a, A118870, A118870.P5488737142856365502.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 1] [1, -2, 1, -2, 1] [1] [1, -2, 1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A112575

/-! ## A112575.P16405986256696316866

`A183324(n+1)+A118870(n)-A118870(n+1)`
-/

namespace A112575.P16405986256696316866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183324 (n + 1) + (A118870 n - A118870 (n + 1))

end

end A112575.P16405986256696316866

namespace A112575

/-- `A183324(n+1)+A118870(n)-A118870(n+1)` -/
def P16405986256696316866.Spec : Prop :=
  ∀ n, P16405986256696316866.a n = A112575 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P16405986256696316866.correct : P16405986256696316866.Spec := by
  sequence_tactic Tactics.window7_closers_references [A112575] [A112575.P16405986256696316866.a, A112575.P15248625132262373415.a] [A118870, A118870.P5488737142856365502.a, A183324, A183324.P6500009440408032523.a, A288380, A288380.P11868395335621616048.a]

end A112575

/-! ## A112575.P9989702907918606127

`A033305(n+1)+A033305(n+2)-Δ[A118870(n)]`
-/

namespace A112575.P9989702907918606127
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118870 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033305 (n + 1) + A033305 (n + 2) - (f1 (n + 1) - f1 n)

end

end A112575.P9989702907918606127

namespace A112575

/-- `A033305(n+1)+A033305(n+2)-Δ[A118870(n)]` -/
def P9989702907918606127.Spec : Prop :=
  ∀ n, P9989702907918606127.a n = A112575 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9989702907918606127.correct : P9989702907918606127.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A112575, Nat.add_sub_cancel, A112575.P9989702907918606127.f1, A112575.P9989702907918606127.a, A112575.P15248625132262373415.a, A033305, A033305.P874355326494320662.a, A118870, A118870.P5488737142856365502.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 9 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [0, 1] [1, -2, 1, -2, 1] [1, -1, -1, -1, -1, 1] [1, -3, 2, -2, 3, 3, -2, 2, -3, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 8 - 5 = m + 3 by omega, show m + 3 < m + 8 by omega, show m + 9 - 1 = m + 8 by omega, show m + 8 < m + 9 by omega, show m + 9 - 2 = m + 7 by omega, show m + 7 < m + 9 by omega, show m + 9 - 3 = m + 6 by omega, show m + 6 < m + 9 by omega, show m + 9 - 4 = m + 5 by omega, show m + 5 < m + 9 by omega, show m + 9 - 5 = m + 4 by omega, show m + 4 < m + 9 by omega, show m + 10 - 1 = m + 9 by omega, show m + 9 < m + 10 by omega, show m + 10 - 2 = m + 8 by omega, show m + 8 < m + 10 by omega, show m + 10 - 3 = m + 7 by omega, show m + 7 < m + 10 by omega, show m + 10 - 4 = m + 6 by omega, show m + 6 < m + 10 by omega, show m + 10 - 5 = m + 5 by omega, show m + 5 < m + 10 by omega, show m + 11 - 1 = m + 10 by omega, show m + 10 < m + 11 by omega, show m + 11 - 2 = m + 9 by omega, show m + 9 < m + 11 by omega, show m + 11 - 3 = m + 8 by omega, show m + 8 < m + 11 by omega, show m + 11 - 4 = m + 7 by omega, show m + 7 < m + 11 by omega, show m + 11 - 5 = m + 6 by omega, show m + 6 < m + 11 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A112575

/-! ## A112575.P7972206728617182253

`A118870(n+2)-A367400(n+2)`
-/

namespace A112575.P7972206728617182253
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118870 (n + 2) - A367400 (n + 2)

end

end A112575.P7972206728617182253

namespace A112575

/-- `A118870(n+2)-A367400(n+2)` -/
def P7972206728617182253.Spec : Prop :=
  ∀ n, P7972206728617182253.a n = A112575 n

end A112575

/-! ## A112575.P3435265667298759431

`Δ[Δ[A099854(n)]-A099846(n)]`
-/

namespace A112575.P3435265667298759431
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099854 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n - A099846 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A112575.P3435265667298759431

namespace A112575

/-- `Δ[Δ[A099854(n)]-A099846(n)]` -/
def P3435265667298759431.Spec : Prop :=
  ∀ n, P3435265667298759431.a n = A112575 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3435265667298759431.correct : P3435265667298759431.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A112575, Nat.add_sub_cancel, A112575.P3435265667298759431.f2, A112575.P3435265667298759431.f1, A112575.P3435265667298759431.a, A112575.P15248625132262373415.a, A099846, A099846.P16977688345580162388.a, A099854, A099854.P6310608107350242394.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 10 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 10) [0, 1] [1, -2, 1, -2, 1] [1, -3, 4, -5, 4, -3, 1] [1, -5, 11, -18, 25, -27, 25, -18, 11, -5, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [1, 0, 2, 0, 1] [1, -3, 4, -5, 4, -3, 1] [1, -2, 1, -2, 1] [1, -5, 11, -18, 25, -27, 25, -18, 11, -5, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 9 = m + 3 by omega, show m + 12 - 10 = m + 2 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 11) [1, 0, 2, 0, 1] [1, -3, 4, -5, 4, -3, 1] [1, -2, 1, -2, 1] [1, -5, 11, -18, 25, -27, 25, -18, 11, -5, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 11 - 1 = m + 10 by omega, show m + 11 - 2 = m + 9 by omega, show m + 11 - 3 = m + 8 by omega, show m + 11 - 4 = m + 7 by omega, show m + 11 - 5 = m + 6 by omega, show m + 11 - 6 = m + 5 by omega, show m + 11 - 7 = m + 4 by omega, show m + 11 - 8 = m + 3 by omega, show m + 11 - 9 = m + 2 by omega, show m + 11 - 10 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 11) [1] [1, -3, 4, -5, 4, -3, 1] [1, -2, 1, -2, 1] [1, -5, 11, -18, 25, -27, 25, -18, 11, -5, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 11 - 1 = m + 10 by omega, show m + 11 - 2 = m + 9 by omega, show m + 11 - 3 = m + 8 by omega, show m + 11 - 4 = m + 7 by omega, show m + 11 - 5 = m + 6 by omega, show m + 11 - 6 = m + 5 by omega, show m + 11 - 7 = m + 4 by omega, show m + 11 - 8 = m + 3 by omega, show m + 11 - 9 = m + 2 by omega, show m + 11 - 10 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 10) [1, 0, 2, 0, 1] [1, -3, 4, -5, 4, -3, 1] [1, -2, 1, -2, 1] [1, -5, 11, -18, 25, -27, 25, -18, 11, -5, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 10) [1] [1, -3, 4, -5, 4, -3, 1] [1, -2, 1, -2, 1] [1, -5, 11, -18, 25, -27, 25, -18, 11, -5, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A112575

/-! ## A112575.P5299962765604531508

`A118870(n+1)-Δ[Δ[A118870(n+1)]]`
-/

namespace A112575.P5299962765604531508
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118870 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118870 (n + 1) - (f1 (n + 1) - f1 n)

end

end A112575.P5299962765604531508

namespace A112575

/-- `A118870(n+1)-Δ[Δ[A118870(n+1)]]` -/
def P5299962765604531508.Spec : Prop :=
  ∀ n, P5299962765604531508.a n = A112575 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5299962765604531508.correct : P5299962765604531508.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A112575, Nat.add_sub_cancel, A112575.P5299962765604531508.f2, A112575.P5299962765604531508.f1, A112575.P5299962765604531508.a, A112575.P15248625132262373415.a, A118870, A118870.P5488737142856365502.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 1] [1, -2, 1, -2, 1] [1] [1, -2, 1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A112575

/-! ## A112575.P1270549219066746623

`∑{#}[floor(n/2), (-1)^#*C(n-#, #)*A000129(n-2*#)]`
-/

namespace A112575.P1270549219066746623
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (-1) ^ k * (Nat.choose ((n : ℤ) - (k : ℤ)).toNat k : ℤ) * A000129 (n - 2 * k)

end

end A112575.P1270549219066746623

namespace A112575

/-- `∑{#}[floor(n/2), (-1)^#*C(n-#, #)*A000129(n-2*#)]` -/
def P1270549219066746623.Spec : Prop :=
  ∀ n, P1270549219066746623.a n = A112575 n

end A112575

/-!
# A112576: A Chebyshev-related transform of the Fibonacci numbers.

The programs for A112576, the canonical program `A112576.P9656253935790537593` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A112576 has offset 0).

The definition of A112576 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A112576.P16621940047379124134

`ogf(x/(1-x-3x^2+x^3+x^4))`
-/

namespace A112576.P16621940047379124134
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1] [1, -1, -3, 1, 1] n

end

end A112576.P16621940047379124134

namespace A112576

/-- `ogf(x/(1-x-3x^2+x^3+x^4))` -/
def P16621940047379124134.Spec : Prop :=
  ∀ n, P16621940047379124134.a n = A112576 n

/-- Found by the tactic `generating_function`. -/
theorem P16621940047379124134.correct : P16621940047379124134.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A112576, Nat.add_sub_cancel, A112576.P16621940047379124134.a, A112576.P9656253935790537593.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A112576

/-! ## A112576.P9656253935790537593

`a(n-1)+3*a(n-2)-a(n-3)-a(n-4)` with `a(0)=0, a(1)=1, a(2)=1, a(3)=4`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A112576

/-- `a(n-1)+3*a(n-2)-a(n-3)-a(n-4)` -/
def P9656253935790537593.Spec : Prop :=
  ∀ n, P9656253935790537593.a n = A112576 n

theorem P9656253935790537593.correct : P9656253935790537593.Spec := by
  intro n
  simp only [A112576]

end A112576

/-! ## A112576.P11509030811473152270

`∑{#}[floor(n/2), C(n-#, #)*A000045(n-2*#)]`
-/

namespace A112576.P11509030811473152270
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (Nat.choose ((n : ℤ) - (k : ℤ)).toNat k : ℤ) * A000045 (n - 2 * k)

end

end A112576.P11509030811473152270

namespace A112576

/-- `∑{#}[floor(n/2), C(n-#, #)*A000045(n-2*#)]` -/
def P11509030811473152270.Spec : Prop :=
  ∀ n, P11509030811473152270.a n = A112576 n

end A112576

/-! ## A112576.P3757192129675356308

`A131322(n)-A192232(n+1)`
-/

namespace A112576.P3757192129675356308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131322 n - A192232 (n + 1)

end

end A112576.P3757192129675356308

namespace A112576

/-- `A131322(n)-A192232(n+1)` -/
def P3757192129675356308.Spec : Prop :=
  ∀ n, P3757192129675356308.a n = A112576 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P3757192129675356308.correct : P3757192129675356308.Spec := by
  sequence_tactic Tactics.window7_closers_references [A112576] [A112576.P3757192129675356308.a, A112576.P9656253935790537593.a] [A131322, A131322.P6891094143285642336.a, A192232, A192232.P9148846508517543057.f1, A192232.P9148846508517543057.a]

end A112576

/-! ## A112576.P9103918088637198364

`A192232(n+2)+A192232(n+2)-A192421(n+1)`
-/

namespace A112576.P9103918088637198364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192232 (n + 2) + (A192232 (n + 2) - A192421 (n + 1))

end

end A112576.P9103918088637198364

namespace A112576

/-- `A192232(n+2)+A192232(n+2)-A192421(n+1)` -/
def P9103918088637198364.Spec : Prop :=
  ∀ n, P9103918088637198364.a n = A112576 n

end A112576

/-! ## A112576.P7628450839894808056

`A192232(A065475(n+1))-A192232(A028310(n))`
-/

namespace A112576.P7628450839894808056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192232 (A065475 (n + 1)).toNat - A192232 (A028310 n).toNat

end

end A112576.P7628450839894808056

namespace A112576

/-- `A192232(A065475(n+1))-A192232(A028310(n))` -/
def P7628450839894808056.Spec : Prop :=
  ∀ n, P7628450839894808056.a n = A112576 n

end A112576

/-! ## A112576.P17168592803097159708

`A289846(n)-A131322(n)`
-/

namespace A112576.P17168592803097159708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289846 n - A131322 n

end

end A112576.P17168592803097159708

namespace A112576

/-- `A289846(n)-A131322(n)` -/
def P17168592803097159708.Spec : Prop :=
  ∀ n, P17168592803097159708.a n = A112576 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17168592803097159708.correct : P17168592803097159708.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A112576] [A112576.P17168592803097159708.a, A112576.P9656253935790537593.a] [A131322, A131322.P6891094143285642336.a, A289846, A289846.P12676357367352506034.a]

end A112576

/-! ## A112576.P6737884412948605883

`(A289846(n)-A192232(n+1))/2`
-/

namespace A112576.P6737884412948605883
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A289846 n - A192232 (n + 1) : ℚ) / 2

end

end A112576.P6737884412948605883

namespace A112576

/-- `(A289846(n)-A192232(n+1))/2` -/
def P6737884412948605883.Spec : Prop :=
  ∀ n, P6737884412948605883.a n = (A112576 n : ℚ)

end A112576

/-! ## A112576.P4340761690194626076

`A183314(n+1)-A131322(n+2)`
-/

namespace A112576.P4340761690194626076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183314 (n + 1) - A131322 (n + 2)

end

end A112576.P4340761690194626076

namespace A112576

/-- `A183314(n+1)-A131322(n+2)` -/
def P4340761690194626076.Spec : Prop :=
  ∀ n, P4340761690194626076.a n = A112576 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4340761690194626076.correct : P4340761690194626076.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A112576] [A112576.P4340761690194626076.a, A112576.P9656253935790537593.a] [A131322, A131322.P6891094143285642336.a, A183314, A183314.P12405961073867495211.a]

end A112576

/-! ## A112576.P12724224973769022651

`∑[A289846(n+2)%A289846(n+1)]`
-/

namespace A112576.P12724224973769022651
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A289846 (n + 2)) (A289846 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A112576.P12724224973769022651

namespace A112576

/-- `∑[A289846(n+2)%A289846(n+1)]` -/
def P12724224973769022651.Spec : Prop :=
  ∀ n, P12724224973769022651.a n = A112576 n

end A112576

/-! ## A112576.P1808114642517626872

`A183314(n+1)%(A183314(n+5)%A183314(n+4))`
-/

namespace A112576.P1808114642517626872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A183314 (n + 1)) (Int.tmod (A183314 (n + 5)) (A183314 (n + 4)))

end

end A112576.P1808114642517626872

namespace A112576

/-- `A183314(n+1)%(A183314(n+5)%A183314(n+4))` -/
def P1808114642517626872.Spec : Prop :=
  ∀ n, P1808114642517626872.a n = A112576 n

end A112576

/-! ## A112576.P10082422543093092253

`A192387(n+1)/2^n`
-/

namespace A112576.P10082422543093092253
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A192387 (n + 1) : ℚ) / (2 ^ n : ℚ)

end

end A112576.P10082422543093092253

namespace A112576

/-- `A192387(n+1)/2^n` -/
def P10082422543093092253.Spec : Prop :=
  ∀ n, P10082422543093092253.a n = (A112576 n : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P10082422543093092253.correct : P10082422543093092253.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A112576] [A112576.P10082422543093092253.a, A112576.P9656253935790537593.a] [A192387, A192387.P1350063408986691135.a]

end A112576

/-! ## A112576.P10624650739906268243

`A192388(n+1)/2^(n-1)`
-/

namespace A112576.P10624650739906268243
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A192388 (n + 1) : ℚ) / (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)

end

end A112576.P10624650739906268243

namespace A112576

/-- `A192388(n+1)/2^(n-1)` -/
def P10624650739906268243.Spec : Prop :=
  ∀ n, P10624650739906268243.a n = (A112576 n : ℚ)

end A112576

/-! ## A112576.P14281913581948807670

`1/A011782(n)*A192388(n+1)`
-/

namespace A112576.P14281913581948807670
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 / (A011782 n : ℚ) * (A192388 (n + 1) : ℚ)

end

end A112576.P14281913581948807670

namespace A112576

/-- `1/A011782(n)*A192388(n+1)` -/
def P14281913581948807670.Spec : Prop :=
  ∀ n, P14281913581948807670.a n = (A112576 n : ℚ)

end A112576

/-!
# A112577: A Chebyshev-related transform of the Jacobsthal numbers.

The programs for A112577, the canonical program `A112577.P14835204195780161916` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A112577 has offset 0).

The definition of A112577 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A112577.P14835204195780161916

`ogf(x/(1-x-4x^2+x^3+x^4))`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A112577

/-- `ogf(x/(1-x-4x^2+x^3+x^4))` -/
def P14835204195780161916.Spec : Prop :=
  ∀ n, P14835204195780161916.a n = A112577 n

theorem P14835204195780161916.correct : P14835204195780161916.Spec := by
  intro n
  simp only [A112577]

end A112577

/-! ## A112577.P1182183399739092621

`∑{#}[floor(n/2), C(n-#, #)*A001045(n-2*#)]`
-/

namespace A112577.P1182183399739092621
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (Nat.choose ((n : ℤ) - (k : ℤ)).toNat k : ℤ) * A001045 (n - 2 * k)

end

end A112577.P1182183399739092621

namespace A112577

/-- `∑{#}[floor(n/2), C(n-#, #)*A001045(n-2*#)]` -/
def P1182183399739092621.Spec : Prop :=
  ∀ n, P1182183399739092621.a n = A112577 n

end A112577

/-! ## A112577.P15915341668447700302

`∑{#}[n, (-1)^#*A000045(#+1)*A000129(n-#)]`
-/

namespace A112577.P15915341668447700302
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1) ^ k * A000045 (k + 1) * A000129 (n - k)

end

end A112577.P15915341668447700302

namespace A112577

/-- `∑{#}[n, (-1)^#*A000045(#+1)*A000129(n-#)]` -/
def P15915341668447700302.Spec : Prop :=
  ∀ n, P15915341668447700302.a n = A112577 n

end A112577

/-! ## A112577.P7750849492392297229

`A334396(n+2)/2`
-/

namespace A112577.P7750849492392297229
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A334396 (n + 2) : ℚ) / 2

end

end A112577.P7750849492392297229

namespace A112577

/-- `A334396(n+2)/2` -/
def P7750849492392297229.Spec : Prop :=
  ∀ n, P7750849492392297229.a n = (A112577 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P7750849492392297229.correct : P7750849492392297229.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A112577, Nat.add_sub_cancel, A112577.P7750849492392297229.a, A112577.P14835204195780161916.a, A334396, A334396.P1216478242613319315.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 1] [1, -1, -4, 1, 1] [1] [1, -1, -4, 1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A112577

/-! ## A112577.P5405651547640153875

`A291227(n)%A077985(n)`
-/

namespace A112577.P5405651547640153875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A291227 n) (A077985 n)

end

end A112577.P5405651547640153875

namespace A112577

/-- `A291227(n)%A077985(n)` -/
def P5405651547640153875.Spec : Prop :=
  ∀ n, P5405651547640153875.a n = A112577 n

end A112577

/-! ## A112577.P4515456711791526601

`A291227(n)-∑[A001333(n)]`
-/

namespace A112577.P4515456711791526601
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001333 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291227 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A112577.P4515456711791526601

namespace A112577

/-- `A291227(n)-∑[A001333(n)]` -/
def P4515456711791526601.Spec : Prop :=
  ∀ n, P4515456711791526601.a n = A112577 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P4515456711791526601.correct : P4515456711791526601.Spec := by
  sequence_tactic Tactics.window7_closers_references [A112577] [A112577.P4515456711791526601.f1, A112577.P4515456711791526601.a, A112577.P14835204195780161916.a] [A001333, A001333.P7655660048620087713.a, A291227, A291227.P11407074202955815623.a]

end A112577

/-! ## A112577.P13765441676839031775

`A291227(n)-A000129(n+1)`
-/

namespace A112577.P13765441676839031775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291227 n - A000129 (n + 1)

end

end A112577.P13765441676839031775

namespace A112577

/-- `A291227(n)-A000129(n+1)` -/
def P13765441676839031775.Spec : Prop :=
  ∀ n, P13765441676839031775.a n = A112577 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13765441676839031775.correct : P13765441676839031775.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A112577] [A112577.P13765441676839031775.a, A112577.P14835204195780161916.a] [A000129, A000129.P3563729298025900801.a, A291227, A291227.P11407074202955815623.a]

end A112577

/-! ## A112577.P17950670269392096519

`A291227(n)-Δ[A024537(n)]`
-/

namespace A112577.P17950670269392096519
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024537 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291227 n - (f1 (n + 1) - f1 n)

end

end A112577.P17950670269392096519

namespace A112577

/-- `A291227(n)-Δ[A024537(n)]` -/
def P17950670269392096519.Spec : Prop :=
  ∀ n, P17950670269392096519.a n = A112577 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17950670269392096519.correct : P17950670269392096519.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A112577] [A112577.P17950670269392096519.f1, A112577.P17950670269392096519.a, A112577.P14835204195780161916.a] [A024537, A024537.P13996438915032775300.a, A291227, A291227.P11407074202955815623.a]

end A112577

/-!
# A112582: Number of partitions of n into distinct 5-smooth parts.

The programs for A112582, there is no canonical definition to state claims against.
-/

/-! ## A112582.P17021621605557745549

`A184956(A319055(n+3)+A082325(n))`
-/

namespace A112582.P17021621605557745549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184956 (A319055 (n + 3) + A082325 n).toNat

end

end A112582.P17021621605557745549

/-! ## A112582.P4339015346379204513

`A048766(∑[A059268(n)]*A288254(n+8))`
-/

namespace A112582.P4339015346379204513
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059268 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048766 ((∑ j ∈ Finset.range (n + 1), f1 j) * A288254 (n + 8)).toNat

end

end A112582.P4339015346379204513

/-! ## A112582.P5809161688777182616

`A060584(A175676(n+1))+A048766(A209816(n+1))`
-/

namespace A112582.P5809161688777182616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060584 (A175676 (n + 1)).toNat + A048766 (A209816 (n + 1)).toNat

end

end A112582.P5809161688777182616

/-! ## A112582.P5643835115930451166

`A029041(A077168(n))`
-/

namespace A112582.P5643835115930451166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029041 (A077168 n).toNat

end

end A112582.P5643835115930451166

/-! ## A112582.P6497603910525658714

`A179390(A027338(n))`
-/

namespace A112582.P6497603910525658714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179390 (A027338 n).toNat

end

end A112582.P6497603910525658714

/-!
# A112583: Lengths of the loop of the sequences "Sum of last n digits" beginning with (n-1) zeros followed by digit 4.

The programs for A112583, there is no canonical definition to state claims against.
-/

/-! ## A112583.P15341717876568151942

`A112589(A043320(n+1))`
-/

namespace A112583.P15341717876568151942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112589 (A043320 (n + 1)).toNat

end

end A112583.P15341717876568151942

/-! ## A112583.P5674774463773617393

`A112589(A077168(n))`
-/

namespace A112583.P5674774463773617393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112589 (A077168 n).toNat

end

end A112583.P5674774463773617393

/-!
# A112586: Lengths of the loop of the sequences "Sum of last n digits" beginning with (n-1) zeros followed by digit 7.

The programs for A112586, there is no canonical definition to state claims against.
-/

/-! ## A112586.P13552196722312312015

`∑[A399998(A155643(n))]`
-/

namespace A112586.P13552196722312312015
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399998 (A155643 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A112586.P13552196722312312015

/-!
# A112587: Numbers m such that phi(m) <= 2*tau(m), where phi=A000010 and tau=A000005.

The programs for A112587, there is no canonical definition to state claims against.
-/

/-! ## A112587.P18061655754620210576

`lt[ϕ, ∏{d}[n², (n+1)/#]]`
-/

namespace A112587.P18061655754620210576
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.goldenRatio

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f3 n), (n + 1 : ℚ) / (d : ℚ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℝ)) n

end

end A112587.P18061655754620210576

/-! ## A112587.P6702271753892225471

`lt[ceil(xor(1, n)/2), ∏{e}[n, 3*#]]`
-/

namespace A112587.P6702271753892225471
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Nat.xor 1 n : ℚ) / 2⌉

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f3 n), 3 * Nat.factorization (f3 n) p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A112587.P6702271753892225471

/-! ## A112587.P5523880804838292345

`lt[round(xor(1, n)/2), ∏{e}[n, 3*#]]`
-/

namespace A112587.P5523880804838292345
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Nat.xor 1 n : ℚ) / 2)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f3 n), 3 * Nat.factorization (f3 n) p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A112587.P5523880804838292345

/-! ## A112587.P6158059339524722922

`lt[ceil(xor(1, n)/2), A226602(n)]`
-/

namespace A112587.P6158059339524722922
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Nat.xor 1 n : ℚ) / 2⌉

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226602 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A112587.P6158059339524722922

/-! ## A112587.P2053250035713578133

`lt[row(n), A334954(1+n)]+1`
-/

namespace A112587.P2053250035713578133
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334954 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A112587.P2053250035713578133

/-!
# A112588: Numbers m such that phi(m) > 2*tau(m), where phi = A000010 and tau = A000005.

The programs for A112588, the canonical program `A112588.P10447318389527751841` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A112588 has offset 1).

The definition of A112588 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 289 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A112588.P10447318389527751841

`lt[A000005(A253909(n)), A254528(n)]`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A112588

/-- `lt[A000005(A253909(n)), A254528(n)]` -/
def P10447318389527751841.Spec : Prop :=
  ∀ n, (P10447318389527751841.a n : ℤ) = A112588 (n + 1)

theorem P10447318389527751841.correct : P10447318389527751841.Spec := by
  intro n
  simp only [A112588, Nat.add_sub_cancel]

end A112588

/-!
# A112590: Lengths of the loop of the sequences "Sum of last n digits" beginning with (n-1) zeros followed by digit 9.

The programs for A112590, there is no canonical definition to state claims against.
-/

/-! ## A112590.P1070888361011114076

`gcd(A112436(A322103(3*(n+1))), A112549(n+1))`
-/

namespace A112590.P1070888361011114076
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A112436 (A322103 (3 * (n + 1))).toNat) (A112549 (n + 1))

end

end A112590.P1070888361011114076

/-! ## A112590.P3553312174729484648

`gcd(A112438(A322103(3*(n+1))), A112585(n+1))`
-/

namespace A112590.P3553312174729484648
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A112438 (A322103 (3 * (n + 1))).toNat) (A112585 (n + 1))

end

end A112590.P3553312174729484648

/-!
# A112591: a(n) = prime(n) XOR prime(n + 1).

The programs for A112591, the canonical program `A112591.P1393088329850539157` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A112591 has offset 1).

The definition of A112591 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A112591.P1393088329850539157

`xor(A000040(n+1), A000040(n+2))`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A112591

/-- `xor(A000040(n+1), A000040(n+2))` -/
def P1393088329850539157.Spec : Prop :=
  ∀ n, P1393088329850539157.a n = A112591 (n + 1)

theorem P1393088329850539157.correct : P1393088329850539157.Spec := by
  intro n
  simp only [A112591, Nat.add_sub_cancel]

end A112591

/-! ## A112591.P12933596515801332030

`xor(record[A093074(n+1)], p?[2*n+1])`
-/

namespace A112591.P12933596515801332030
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093074 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) (f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n) : ℤ)

end

end A112591.P12933596515801332030

namespace A112591

/-- `xor(record[A093074(n+1)], p?[2*n+1])` -/
def P12933596515801332030.Spec : Prop :=
  ∀ n, P12933596515801332030.a n = A112591 (n + 1)

end A112591

/-! ## A112591.P4649704426524400140

`xor(record[A006530(n+2)], p?[2*n+1])`
-/

namespace A112591.P4649704426524400140
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) (f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n) : ℤ)

end

end A112591.P4649704426524400140

namespace A112591

/-- `xor(record[A006530(n+2)], p?[2*n+1])` -/
def P4649704426524400140.Spec : Prop :=
  ∀ n, P4649704426524400140.a n = A112591 (n + 1)

end A112591

/-! ## A112591.P10342924302755829652

`xor(record[A014963(n+2)], p?[2*n+1])`
-/

namespace A112591.P10342924302755829652
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (n + 2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) (f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n) : ℤ)

end

end A112591.P10342924302755829652

namespace A112591

/-- `xor(record[A014963(n+2)], p?[2*n+1])` -/
def P10342924302755829652.Spec : Prop :=
  ∀ n, P10342924302755829652.a n = A112591 (n + 1)

end A112591

/-! ## A112591.P13546265429165755170

`xor(record[A020639(n+2)], p?[2*n+1])`
-/

namespace A112591.P13546265429165755170
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) (f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n) : ℤ)

end

end A112591.P13546265429165755170

namespace A112591

/-- `xor(record[A020639(n+2)], p?[2*n+1])` -/
def P13546265429165755170.Spec : Prop :=
  ∀ n, P13546265429165755170.a n = A112591 (n + 1)

end A112591

/-! ## A112591.P8358651638919282386

`xor(Δ[A007504(n)], A065091(n+1))`
-/

namespace A112591.P8358651638919282386
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (f1 (n + 1) - f1 n) (A065091 (n + 1))

end

end A112591.P8358651638919282386

namespace A112591

/-- `xor(Δ[A007504(n)], A065091(n+1))` -/
def P8358651638919282386.Spec : Prop :=
  ∀ n, P8358651638919282386.a n = A112591 (n + 1)

end A112591

/-! ## A112591.P14749248016681433010

`xor(Δ[A007504(n)], A000040(n+2))`
-/

namespace A112591.P14749248016681433010
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (f1 (n + 1) - f1 n) (A000040 (n + 2))

end

end A112591.P14749248016681433010

namespace A112591

/-- `xor(Δ[A007504(n)], A000040(n+2))` -/
def P14749248016681433010.Spec : Prop :=
  ∀ n, P14749248016681433010.a n = A112591 (n + 1)

end A112591

/-! ## A112591.P8922091845898514007

`A175329(n+1)-A175330(n+1)`
-/

namespace A112591.P8922091845898514007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175329 (n + 1) - A175330 (n + 1)

end

end A112591.P8922091845898514007

namespace A112591

/-- `A175329(n+1)-A175330(n+1)` -/
def P8922091845898514007.Spec : Prop :=
  ∀ n, P8922091845898514007.a n = A112591 (n + 1)

end A112591

/-! ## A112591.P881006363963480545

`xor(A000040(n+1), A065091(n+1))`
-/

namespace A112591.P881006363963480545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A000040 (n + 1)) (A065091 (n + 1))

end

end A112591.P881006363963480545

namespace A112591

/-- `xor(A000040(n+1), A065091(n+1))` -/
def P881006363963480545.Spec : Prop :=
  ∀ n, P881006363963480545.a n = A112591 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P881006363963480545.correct : P881006363963480545.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A112591] [A112591.P881006363963480545.a, A112591.P1393088329850539157.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A065091, A065091.P6971844946592549357.a]

end A112591

/-! ## A112591.P2823923623858388256

`xor(A006093(n+2), A039915(n+1))`
-/

namespace A112591.P2823923623858388256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A006093 (n + 2)) (A039915 (n + 1))

end

end A112591.P2823923623858388256

namespace A112591

/-- `xor(A006093(n+2), A039915(n+1))` -/
def P2823923623858388256.Spec : Prop :=
  ∀ n, P2823923623858388256.a n = A112591 (n + 1)

end A112591

/-! ## A112591.P12365400264633425658

`xor(A008578(n+2), A065091(n+1))`
-/

namespace A112591.P12365400264633425658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A008578 (n + 2)) (A065091 (n + 1))

end

end A112591.P12365400264633425658

namespace A112591

/-- `xor(A008578(n+2), A065091(n+1))` -/
def P12365400264633425658.Spec : Prop :=
  ∀ n, P12365400264633425658.a n = A112591 (n + 1)

end A112591

/-! ## A112591.P1610767177835291397

`xor(A039915(n+1), A039915(n+2))`
-/

namespace A112591.P1610767177835291397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A039915 (n + 1)) (A039915 (n + 2))

end

end A112591.P1610767177835291397

namespace A112591

/-- `xor(A039915(n+1), A039915(n+2))` -/
def P1610767177835291397.Spec : Prop :=
  ∀ n, P1610767177835291397.a n = A112591 (n + 1)

end A112591

/-! ## A112591.P16386810188271473617

`xor(A065091(n+1), A134735(Δ[n²]))`
-/

namespace A112591.P16386810188271473617
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A065091 (n + 1)) (A134735 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat)

end

end A112591.P16386810188271473617

namespace A112591

/-- `xor(A065091(n+1), A134735(Δ[n²]))` -/
def P16386810188271473617.Spec : Prop :=
  ∀ n, P16386810188271473617.a n = A112591 (n + 1)

end A112591

/-! ## A112591.P3643070296216528887

`2*A175329(n+1)-A001043(n+1)`
-/

namespace A112591.P3643070296216528887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A175329 (n + 1) - A001043 (n + 1)

end

end A112591.P3643070296216528887

namespace A112591

/-- `2*A175329(n+1)-A001043(n+1)` -/
def P3643070296216528887.Spec : Prop :=
  ∀ n, P3643070296216528887.a n = A112591 (n + 1)

end A112591

/-! ## A112591.P18438096054741030384

`A001043(n+1)-2*A175330(n+1)`
-/

namespace A112591.P18438096054741030384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001043 (n + 1) - 2 * A175330 (n + 1)

end

end A112591.P18438096054741030384

namespace A112591

/-- `A001043(n+1)-2*A175330(n+1)` -/
def P18438096054741030384.Spec : Prop :=
  ∀ n, P18438096054741030384.a n = A112591 (n + 1)

end A112591

/-! ## A112591.P11201391014818720587

`xor(A006093(n+1)+1, A065091(n+1))`
-/

namespace A112591.P11201391014818720587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A006093 (n + 1) + 1) (A065091 (n + 1))

end

end A112591.P11201391014818720587

namespace A112591

/-- `xor(A006093(n+1)+1, A065091(n+1))` -/
def P11201391014818720587.Spec : Prop :=
  ∀ n, P11201391014818720587.a n = A112591 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11201391014818720587.correct : P11201391014818720587.Spec := by
  intro n
  simp only [A112591, Nat.add_sub_cancel, A112591.P11201391014818720587.a, A112591.P1393088329850539157.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006093, A006093.P2906174024863549003.a, A065091, A065091.P6971844946592549357.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A112591

/-! ## A112591.P7247064494387811147

`xor(A008864(n+1)-1, A065091(n+1))`
-/

namespace A112591.P7247064494387811147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A008864 (n + 1) - 1) (A065091 (n + 1))

end

end A112591.P7247064494387811147

namespace A112591

/-- `xor(A008864(n+1)-1, A065091(n+1))` -/
def P7247064494387811147.Spec : Prop :=
  ∀ n, P7247064494387811147.a n = A112591 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7247064494387811147.correct : P7247064494387811147.Spec := by
  intro n
  simp only [A112591, Nat.add_sub_cancel, A112591.P7247064494387811147.a, A112591.P1393088329850539157.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A008864, A008864.P9177617808325052279.a, A065091, A065091.P6971844946592549357.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A112591

/-! ## A112591.P8562923531084226537

`xor(A065091(n+1), A067747(2*n+1))`
-/

namespace A112591.P8562923531084226537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A065091 (n + 1)) (A067747 (2 * n + 1))

end

end A112591.P8562923531084226537

namespace A112591

/-- `xor(A065091(n+1), A067747(2*n+1))` -/
def P8562923531084226537.Spec : Prop :=
  ∀ n, P8562923531084226537.a n = A112591 (n + 1)

end A112591

/-! ## A112591.P7035077424478307568

`xor(eq[n+2, A000203(n+1)]+1, A207790(2*(n+2)))`
-/

namespace A112591.P7035077424478307568
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1 : ℤ) (A207790 (2 * (n + 2)))

end

end A112591.P7035077424478307568

namespace A112591

/-- `xor(eq[n+2, A000203(n+1)]+1, A207790(2*(n+2)))` -/
def P7035077424478307568.Spec : Prop :=
  ∀ n, P7035077424478307568.a n = A112591 (n + 1)

end A112591

/-! ## A112591.P615655746592966077

`xor(A067747(2*n+1), A073920(A067747(2*(n+1))))`
-/

namespace A112591.P615655746592966077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A067747 (2 * n + 1)) (A073920 (A067747 (2 * (n + 1))).toNat)

end

end A112591.P615655746592966077

namespace A112591

/-- `xor(A067747(2*n+1), A073920(A067747(2*(n+1))))` -/
def P615655746592966077.Spec : Prop :=
  ∀ n, P615655746592966077.a n = A112591 (n + 1)

end A112591

/-!
# A112592: Triangle where a(1,1) = 0, a(n,m) = number of terms of row (n-1) which are coprime to m.

The programs for A112592, there is no canonical definition to state claims against.
-/

/-! ## A112592.P3428296788568261262

`A343044(n)-A020987(A283350(n))`
-/

namespace A112592.P3428296788568261262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343044 n - A020987 (A283350 n).toNat

end

end A112592.P3428296788568261262

/-! ## A112592.P12800416309420006800

`A160093(A001970(n+1))-A204459(n)`
-/

namespace A112592.P12800416309420006800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160093 (A001970 (n + 1)).toNat - A204459 n

end

end A112592.P12800416309420006800

/-! ## A112592.P11537536361756324936

`A001222(or(A128042(n+3), A292216(n)))`
-/

namespace A112592.P11537536361756324936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (Int.lor (A128042 (n + 3)) (A292216 n)).toNat

end

end A112592.P11537536361756324936

/-! ## A112592.P4035525582415227343

`A196564(A002417(n+1)-A260003(n+1))`
-/

namespace A112592.P4035525582415227343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196564 (A002417 (n + 1) - A260003 (n + 1)).toNat

end

end A112592.P4035525582415227343

/-! ## A112592.P11684920170890696487

`A037888(A127002(n+1)+A090698(n+1))`
-/

namespace A112592.P11684920170890696487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037888 (A127002 (n + 1) + A090698 (n + 1)).toNat

end

end A112592.P11684920170890696487

/-!
# A112594: Natural function used for generating x^2 and sqrt(x) only using iteration and Q(x) (the characteristic function of sqrt).

The programs for A112594, the canonical program `A112594.P8927385987181911973` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A112594 has offset 0).

The definition of A112594 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A112594.P8927385987181911973

`n+2*floor(sqrt(n))`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A112594

/-- `n+2*floor(sqrt(n))` -/
def P8927385987181911973.Spec : Prop :=
  ∀ n, (P8927385987181911973.a n : ℤ) = A112594 n

theorem P8927385987181911973.correct : P8927385987181911973.Spec := by
  intro n
  simp only [A112594]

end A112594

/-! ## A112594.P9495027032102257060

`comp[∑[gcd(n, n%2)]-2]`
-/

namespace A112594.P9495027032102257060
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd n (n % 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A112594.P9495027032102257060

namespace A112594

/-- `comp[∑[gcd(n, n%2)]-2]` -/
def P9495027032102257060.Spec : Prop :=
  ∀ n, (P9495027032102257060.a n : ℤ) = A112594 n

end A112594

/-! ## A112594.P5168731727605945714

`comp[∑[C(xor(1, n), n)]+n]`
-/

namespace A112594.P5168731727605945714
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Nat.xor 1 n) n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A112594.P5168731727605945714

namespace A112594

/-- `comp[∑[C(xor(1, n), n)]+n]` -/
def P5168731727605945714.Spec : Prop :=
  ∀ n, (P5168731727605945714.a n : ℤ) = A112594 n

end A112594

/-! ## A112594.P16941407069166831119

`comp[∑[char[lcm(2, n)]]²+n]`
-/

namespace A112594.P16941407069166831119
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 n

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = n then 1 else 0

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) ^ 2 + n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A112594.P16941407069166831119

namespace A112594

/-- `comp[∑[char[lcm(2, n)]]²+n]` -/
def P16941407069166831119.Spec : Prop :=
  ∀ n, (P16941407069166831119.a n : ℤ) = A112594 n

end A112594

/-! ## A112594.P9693312827892635609

`lt[floor(sqrt(n+3))²-n, 2]`
-/

namespace A112594.P9693312827892635609
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.sqrt (n + 3) ^ 2 : ℤ) - (n : ℤ)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A112594.P9693312827892635609

namespace A112594

/-- `lt[floor(sqrt(n+3))²-n, 2]` -/
def P9693312827892635609.Spec : Prop :=
  ∀ n, (P9693312827892635609.a n : ℤ) = A112594 n

end A112594

/-! ## A112594.P2990540240730534714

`comp[∑[(n+1)%2]²+n]`
-/

namespace A112594.P2990540240730534714
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) % 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) ^ 2 + n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A112594.P2990540240730534714

namespace A112594

/-- `comp[∑[(n+1)%2]²+n]` -/
def P2990540240730534714.Spec : Prop :=
  ∀ n, (P2990540240730534714.a n : ℤ) = A112594 n

end A112594

/-! ## A112594.P4048250608176091607

`comp[∑[and(1, n+1)]²+n]`
-/

namespace A112594.P4048250608176091607
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) ^ 2 + n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A112594.P4048250608176091607

namespace A112594

/-- `comp[∑[and(1, n+1)]²+n]` -/
def P4048250608176091607.Spec : Prop :=
  ∀ n, (P4048250608176091607.a n : ℤ) = A112594 n

end A112594

/-! ## A112594.P15816124329461503363

`∑[xor(1, A000122(n))]`
-/

namespace A112594.P15816124329461503363
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A000122 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A112594.P15816124329461503363

namespace A112594

/-- `∑[xor(1, A000122(n))]` -/
def P15816124329461503363.Spec : Prop :=
  ∀ n, P15816124329461503363.a n = A112594 n

end A112594

/-! ## A112594.P16023539240587017777

`comp[∑[A134082(n)]-2]`
-/

namespace A112594.P16023539240587017777
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134082 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A112594.P16023539240587017777

namespace A112594

/-- `comp[∑[A134082(n)]-2]` -/
def P16023539240587017777.Spec : Prop :=
  ∀ n, (P16023539240587017777.a n : ℤ) = A112594 n

end A112594

/-! ## A112594.P12397295633216088319

`comp[A008619(n)²+n]`
-/

namespace A112594.P12397295633216088319
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 n ^ 2 + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A112594.P12397295633216088319

namespace A112594

/-- `comp[A008619(n)²+n]` -/
def P12397295633216088319.Spec : Prop :=
  ∀ n, (P12397295633216088319.a n : ℤ) = A112594 n

end A112594

/-! ## A112594.P1118998290327208625

`eq[1, A267776(n)]`
-/

namespace A112594.P1118998290327208625
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267776 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A112594.P1118998290327208625

namespace A112594

/-- `eq[1, A267776(n)]` -/
def P1118998290327208625.Spec : Prop :=
  ∀ n, (P1118998290327208625.a n : ℤ) = A112594 n

end A112594

/-! ## A112594.P12301257418995524805

`eq[A267919(n), A267922(n)]`
-/

namespace A112594.P12301257418995524805
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267919 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267922 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A112594.P12301257418995524805

namespace A112594

/-- `eq[A267919(n), A267922(n)]` -/
def P12301257418995524805.Spec : Prop :=
  ∀ n, (P12301257418995524805.a n : ℤ) = A112594 n

end A112594

/-! ## A112594.P4329948135240762932

`eq[0, A267006(n+1)]`
-/

namespace A112594.P4329948135240762932
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267006 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A112594.P4329948135240762932

namespace A112594

/-- `eq[0, A267006(n+1)]` -/
def P4329948135240762932.Spec : Prop :=
  ∀ n, (P4329948135240762932.a n : ℤ) = A112594 n

end A112594

/-! ## A112594.P4544917970242000139

`fp[∑[A158387(n+3)]]`
-/

namespace A112594.P4544917970242000139
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158387 (n + 3)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A112594.P4544917970242000139

namespace A112594

/-- `fp[∑[A158387(n+3)]]` -/
def P4544917970242000139.Spec : Prop :=
  ∀ n, (P4544917970242000139.a n : ℤ) = A112594 n

end A112594

/-! ## A112594.P3690940168427264186

`eq[A267922(n), A352080(n+2)]`
-/

namespace A112594.P3690940168427264186
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267922 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352080 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A112594.P3690940168427264186

namespace A112594

/-- `eq[A267922(n), A352080(n+2)]` -/
def P3690940168427264186.Spec : Prop :=
  ∀ n, (P3690940168427264186.a n : ℤ) = A112594 n

end A112594

/-! ## A112594.P12236120443435012280

`fp[A065651(n+3)]`
-/

namespace A112594.P12236120443435012280
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065651 (n + 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A112594.P12236120443435012280

namespace A112594

/-- `fp[A065651(n+3)]` -/
def P12236120443435012280.Spec : Prop :=
  ∀ n, (P12236120443435012280.a n : ℤ) = A112594 n

end A112594

/-! ## A112594.P9970387417109130943

`eq[0, A266298(n+3)]`
-/

namespace A112594.P9970387417109130943
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266298 (n + 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A112594.P9970387417109130943

namespace A112594

/-- `eq[0, A266298(n+3)]` -/
def P9970387417109130943.Spec : Prop :=
  ∀ n, (P9970387417109130943.a n : ℤ) = A112594 n

end A112594

/-! ## A112594.P8352841089949716807

`filter[A092942(n), A267776(#)]`
-/

namespace A112594.P8352841089949716807
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092942 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267776 (f1 j).toNat = 1) n)

end

end A112594.P8352841089949716807

namespace A112594

/-- `filter[A092942(n), A267776(#)]` -/
def P8352841089949716807.Spec : Prop :=
  ∀ n, P8352841089949716807.a n = A112594 n

end A112594

/-! ## A112594.P18084958702963265676

`comp[n-A297191(n+1)]`
-/

namespace A112594.P18084958702963265676
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A297191 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A112594.P18084958702963265676

namespace A112594

/-- `comp[n-A297191(n+1)]` -/
def P18084958702963265676.Spec : Prop :=
  ∀ n, (P18084958702963265676.a n : ℤ) = A112594 n

end A112594

/-! ## A112594.P14290070538377851031

`filter[A179820(n), A267776(#)]`
-/

namespace A112594.P14290070538377851031
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179820 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267776 (f1 j).toNat = 1) n)

end

end A112594.P14290070538377851031

namespace A112594

/-- `filter[A179820(n), A267776(#)]` -/
def P14290070538377851031.Spec : Prop :=
  ∀ n, P14290070538377851031.a n = A112594 n

end A112594

/-!
# A112595: Sequence of numerators of the continued fraction derived from the sequence of the number of distinct factors of a number (A001221, also called omega(n)).

The programs for A112595, there is no canonical definition to state claims against.
-/

/-! ## A112595.P4278554931917378050

`a(n-2)+A001221(n+1)*a(n-1)` with `a(0)=0, a(1)=1`
-/

namespace A112595.P4278554931917378050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  a (n - 2) + A001221 (n + 1) * a (n - 1)

end

end A112595.P4278554931917378050

/-! ## A112595.P12333612870473555938

`a(n-2)+a(n-1)*A318369(n+1)` with `a(0)=0, a(1)=1`
-/

namespace A112595.P12333612870473555938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  a (n - 2) + a (n - 1) * A318369 (n + 1)

end

end A112595.P12333612870473555938

/-! ## A112595.P6715432943816773429

`a(n-2)+a(n-1)*A345926(n+1)` with `a(0)=0, a(1)=1`
-/

namespace A112595.P6715432943816773429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  a (n - 2) + a (n - 1) * A345926 (n + 1)

end

end A112595.P6715432943816773429

/-!
# A112596: Sequence of denominators of the continued fraction derived from the sequence of the numbers of distinct factors of a number (A001221, also called omega(n)).

The programs for A112596, there is no canonical definition to state claims against.
-/

/-! ## A112596.P3305985580817821032

`A001221(n+1)*a(n-1)+a(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A112596.P3305985580817821032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A001221 (n + 1) * a (n - 1) + a (n - 2)

end

end A112596.P3305985580817821032

/-! ## A112596.P17357940342268877870

`a(n-2)+a(n-1)*A318369(n+1)` with `a(0)=1, a(1)=1`
-/

namespace A112596.P17357940342268877870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (n - 2) + a (n - 1) * A318369 (n + 1)

end

end A112596.P17357940342268877870

/-! ## A112596.P4387374757835641491

`a(n-2)+a(n-1)*A345926(n+1)` with `a(0)=1, a(1)=1`
-/

namespace A112596.P4387374757835641491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (n - 2) + a (n - 1) * A345926 (n + 1)

end

end A112596.P4387374757835641491

/-! ## A112596.P16155479699009407496

`A093873(∑[∏[A034444(n+1)]])`
-/

namespace A112596.P16155479699009407496
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034444 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093873 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A112596.P16155479699009407496

