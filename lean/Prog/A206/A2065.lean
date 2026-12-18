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
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C021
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
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C044
import Seq.B000.C047
import Seq.B000.C048
import Seq.B000.C050
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C011
import Seq.B001.C013
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C005
import Seq.B002.C006
import Seq.B002.C007
import Seq.B002.C008
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B005.C003
import Seq.B006.C000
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
import Seq.Opaque.C009
import Seq.Opaque.C010
import Seq.Opaque.C011
import Seq.Opaque.C012
import Seq.Opaque.C013
import Seq.Opaque.C014
import Seq.Opaque.C016
import Seq.Opaque.C017
import Seq.Opaque.C018
import Seq.Opaque.C019
import Seq.Opaque.C020
import Seq.Opaque.C021
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A206500: Number of nX3 0..7 arrays with no element equal to another within a city block distance of two, and new values 0..7 introduced in row major order.

The programs for A206500, there is no canonical definition to state claims against.
-/

/-! ## A206500.P14011302454117778798

`A206503(∑[n+2]+4)`
-/

namespace A206500.P14011302454117778798
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206503 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A206500.P14011302454117778798

/-! ## A206500.P15975598732831791732

`record[A010054(n)*A206503(n+3)]`
-/

namespace A206500.P15975598732831791732
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A206503 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A206500.P15975598732831791732

/-! ## A206500.P16078211053656679703

`record[A023531(n)*A206503(n+4)]`
-/

namespace A206500.P16078211053656679703
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023531 n * A206503 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A206500.P16078211053656679703

/-! ## A206500.P9007328151460645271

`record[gcd(A206503(n+3), A351641(n))]`
-/

namespace A206500.P9007328151460645271
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A206503 (n + 3)) (A351641 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A206500.P9007328151460645271

/-!
# A206501: Number of nX4 0..7 arrays with no element equal to another within a city block distance of two, and new values 0..7 introduced in row major order.

The programs for A206501, there is no canonical definition to state claims against.
-/

/-! ## A206501.P11810391053610532887

`A206503(∑[n+3]+7)`
-/

namespace A206501.P11810391053610532887
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206503 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A206501.P11810391053610532887

/-!
# A206502: Number of nX5 0..7 arrays with no element equal to another within a city block distance of two, and new values 0..7 introduced in row major order.

The programs for A206502, there is no canonical definition to state claims against.
-/

/-! ## A206502.P12102803854710134944

`A206503(Δ[A264443(n)])`
-/

namespace A206502.P12102803854710134944
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206503 (f1 (n + 1) - f1 n).toNat

end

end A206502.P12102803854710134944

/-!
# A206503: T(n,k)=Number of nXk 0..7 arrays with no element equal to another within a city block distance of two, and new values 0..7 introduced in row major order.

The programs for A206503, there is no canonical definition to state claims against.
-/

/-! ## A206503.P5472525757897448960

`A125157(A206389(n+1))`
-/

namespace A206503.P5472525757897448960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125157 (A206389 (n + 1)).toNat

end

end A206503.P5472525757897448960

/-! ## A206503.P3801213904086515110

`A206389(n+1)+A025469(n²²)`
-/

namespace A206503.P3801213904086515110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206389 (n + 1) + A025469 ((n ^ 2) ^ 2)

end

end A206503.P3801213904086515110

/-! ## A206503.P18371226401848900839

`A206389(n+1)+A011746(A022179(n))`
-/

namespace A206503.P18371226401848900839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206389 (n + 1) + A011746 (A022179 n).toNat

end

end A206503.P18371226401848900839

/-! ## A206503.P7122394976180862470

`A084904(n)+A069554(A206389(n+1))`
-/

namespace A206503.P7122394976180862470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084904 n + A069554 (A206389 (n + 1)).toNat

end

end A206503.P7122394976180862470

/-! ## A206503.P9746517069039498301

`A295659(A214166(n+1))+A206389(n+1)`
-/

namespace A206503.P9746517069039498301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295659 (A214166 (n + 1)).toNat + A206389 (n + 1)

end

end A206503.P9746517069039498301

/-!
# A206504: Number of (n+1)X(n+1) 0..2 arrays with the number of clockwise edge increases in 2X2 subblocks nondecreasing rightwards and downwards.

The programs for A206504, there is no canonical definition to state claims against.
-/

/-! ## A206504.P1069201146946366377

`A206512((n+1)²+n²)`
-/

namespace A206504.P1069201146946366377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206512 ((n + 1) ^ 2 + n ^ 2)

end

end A206504.P1069201146946366377

/-!
# A206505: Number of (n+1) X 2 0..2 arrays with the number of clockwise edge increases in 2 X 2 subblocks nondecreasing rightwards and downwards.

The programs for A206505, the canonical program `A206505.P356579745375548285` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A206505 has offset 1).

The definition of A206505 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 136 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A206505.P356579745375548285

`ogf((81-180x-84x^2+303x^3-177x^4+99x^5-18x^6)/(1-9x+18x^2+15x^3-36x^4+20x^5-11x^6+2x^7))`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A206505

/-- `ogf((81-180x-84x^2+303x^3-177x^4+99x^5-18x^6)/(1-9x+18x^2+15x^3-36x^4+20x^5-11x^6+2x^7))` -/
def P356579745375548285.Spec : Prop :=
  ∀ n, P356579745375548285.a n = A206505 (n + 1)

theorem P356579745375548285.correct : P356579745375548285.Spec := by
  intro n
  simp only [A206505, Nat.add_sub_cancel]

end A206505

/-! ## A206505.P17584703968952356098

`A206512(∑[n]+1)`
-/

namespace A206505.P17584703968952356098
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206512 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A206505.P17584703968952356098

namespace A206505

/-- `A206512(∑[n]+1)` -/
def P17584703968952356098.Spec : Prop :=
  ∀ n, P17584703968952356098.a n = A206505 (n + 1)

end A206505

/-! ## A206505.P17899754102113275091

`record[A206512(A276944(n+1))]`
-/

namespace A206505.P17899754102113275091
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206512 (A276944 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A206505.P17899754102113275091

namespace A206505

/-- `record[A206512(A276944(n+1))]` -/
def P17899754102113275091.Spec : Prop :=
  ∀ n, P17899754102113275091.a n = A206505 (n + 1)

end A206505

/-! ## A206505.P13422931356869408928

`record[A010054(n)*A206512(n+1)]`
-/

namespace A206505.P13422931356869408928
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A206512 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A206505.P13422931356869408928

namespace A206505

/-- `record[A010054(n)*A206512(n+1)]` -/
def P13422931356869408928.Spec : Prop :=
  ∀ n, P13422931356869408928.a n = A206505 (n + 1)

end A206505

/-! ## A206505.P2037415241737252064

`record[gcd(A002262(n), A206512(n+1))]`
-/

namespace A206505.P2037415241737252064
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002262 n) (A206512 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A206505.P2037415241737252064

namespace A206505

/-- `record[gcd(A002262(n), A206512(n+1))]` -/
def P2037415241737252064.Spec : Prop :=
  ∀ n, (P2037415241737252064.a n : ℤ) = A206505 (n + 1)

end A206505

/-!
# A206506: Number of (n+1)X3 0..2 arrays with the number of clockwise edge increases in 2X2 subblocks nondecreasing rightwards and downwards.

The programs for A206506, there is no canonical definition to state claims against.
-/

/-! ## A206506.P3596004628351001190

`A206512(∑[n+1]+2)`
-/

namespace A206506.P3596004628351001190
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206512 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A206506.P3596004628351001190

/-! ## A206506.P12636211215304081212

`record[A010054(n)*A206512(n+2)]`
-/

namespace A206506.P12636211215304081212
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A206512 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A206506.P12636211215304081212

/-! ## A206506.P16600962548991152719

`record[gcd(A002262(n), A206512(n+2))]`
-/

namespace A206506.P16600962548991152719
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002262 n) (A206512 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A206506.P16600962548991152719

/-! ## A206506.P10063277564675788524

`record[A206512(Δ[A003453(n+5)])]`
-/

namespace A206506.P10063277564675788524
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003453 (n + 5)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206512 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A206506.P10063277564675788524

/-! ## A206506.P9743660172967308401

`record[A206512(n+2)/A221499(n+3)]`
-/

namespace A206506.P9743660172967308401
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A206512 (n + 2) : ℚ) / (A221499 (n + 3) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A206506.P9743660172967308401

/-!
# A206507: Number of (n+1) X 4 0..2 arrays with the number of clockwise edge increases in 2 X 2 subblocks nondecreasing rightwards and downwards.

The programs for A206507, there is no canonical definition to state claims against.
-/

/-! ## A206507.P6747718932156073533

`A206512(∑[n+2]+4)`
-/

namespace A206507.P6747718932156073533
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206512 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A206507.P6747718932156073533

/-! ## A206507.P16439437071425163315

`record[A206512(A198464(n+1))]`
-/

namespace A206507.P16439437071425163315
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206512 (A198464 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A206507.P16439437071425163315

/-!
# A206508: Number of (n+1)X5 0..2 arrays with the number of clockwise edge increases in 2X2 subblocks nondecreasing rightwards and downwards.

The programs for A206508, there is no canonical definition to state claims against.
-/

/-! ## A206508.P11875840985170534036

`A206512(A374004(n+1))`
-/

namespace A206508.P11875840985170534036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206512 (A374004 (n + 1)).toNat

end

end A206508.P11875840985170534036

/-! ## A206508.P11833622733493744760

`A206512(A141214(n+1))`
-/

namespace A206508.P11833622733493744760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206512 (A141214 (n + 1)).toNat

end

end A206508.P11833622733493744760

/-!
# A206509: Number of (n+1)X6 0..2 arrays with the number of clockwise edge increases in 2X2 subblocks nondecreasing rightwards and downwards.

The programs for A206509, there is no canonical definition to state claims against.
-/

/-! ## A206509.P12058301791383817549

`A206512(A374005(n+1))`
-/

namespace A206509.P12058301791383817549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206512 (A374005 (n + 1)).toNat

end

end A206509.P12058301791383817549

/-!
# A206510: Number of (n+1)X7 0..2 arrays with the number of clockwise edge increases in 2X2 subblocks nondecreasing rightwards and downwards.

The programs for A206510, there is no canonical definition to state claims against.
-/

/-! ## A206510.P1141153300039882407

`A206512(A374007(n+1))`
-/

namespace A206510.P1141153300039882407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206512 (A374007 (n + 1)).toNat

end

end A206510.P1141153300039882407

/-!
# A206511: Number of (n+1)X8 0..2 arrays with the number of clockwise edge increases in 2X2 subblocks nondecreasing rightwards and downwards.

The programs for A206511, there is no canonical definition to state claims against.
-/

/-! ## A206511.P15099604951620066278

`A206512(A055999(n+4))`
-/

namespace A206511.P15099604951620066278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206512 (A055999 (n + 4)).toNat

end

end A206511.P15099604951620066278

/-!
# A206513: Number of (n+1)X(n+1) 0..3 arrays with every 2X3 or 3X2 subblock having no more than four equal edges, and new values 0..3 introduced in row major order.

The programs for A206513, there is no canonical definition to state claims against.
-/

/-! ## A206513.P12255529992542368124

`A206521((n+1)²+n²)`
-/

namespace A206513.P12255529992542368124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206521 ((n + 1) ^ 2 + n ^ 2)

end

end A206513.P12255529992542368124

/-!
# A206514: Number of (n+1) X 2 0..3 arrays with every 2 X 3 or 3 X 2 subblock having no more than four equal edges, and new values 0..3 introduced in row major order.

The programs for A206514, there is no canonical definition to state claims against.
-/

/-! ## A206514.P7235380518897813343

`ogf((15-84x-157x^2-182x^3-80x^4-18x^5+8x^6)/(1-18x+27x^2+76x^3+111x^4+66x^5+24x^6))`
-/

namespace A206514.P7235380518897813343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [15, -84, -157, -182, -80, -18, 8] [1, -18, 27, 76, 111, 66, 24] n

end

end A206514.P7235380518897813343

/-! ## A206514.P6675393027875314655

`A206521(∑[n]+1)`
-/

namespace A206514.P6675393027875314655
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206521 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A206514.P6675393027875314655

/-! ## A206514.P4385498545555382368

`record[gcd(A053616(n), A206521(n+1))]`
-/

namespace A206514.P4385498545555382368
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A053616 n) (A206521 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A206514.P4385498545555382368

/-!
# A206515: Number of (n+1) X 3 0..3 arrays with every 2 X 3 or 3 X 2 subblock having no more than four equal edges, and new values 0..3 introduced in row major order.

The programs for A206515, there is no canonical definition to state claims against.
-/

/-! ## A206515.P9517330355336238833

`A206521(∑[n+1]+2)`
-/

namespace A206515.P9517330355336238833
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206521 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A206515.P9517330355336238833

/-! ## A206515.P13093333410894151047

`record[gcd(A053616(n), A206521(n+2))]`
-/

namespace A206515.P13093333410894151047
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A053616 n) (A206521 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A206515.P13093333410894151047

/-! ## A206515.P9495822457254820703

`record[A206521((A338042(n+1)+2)/2)]`
-/

namespace A206515.P9495822457254820703
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206521 (SequenceMachineLib.roundAway ((A338042 (n + 1) + 2 : ℚ) / 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A206515.P9495822457254820703

/-! ## A206515.P5919839858388447420

`record[A206521(Δ[A003453(n+5)])]`
-/

namespace A206515.P5919839858388447420
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003453 (n + 5)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206521 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A206515.P5919839858388447420

/-! ## A206515.P15879320689487302795

`record[A206521(A130297(n+1)+1)]`
-/

namespace A206515.P15879320689487302795
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206521 (A130297 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A206515.P15879320689487302795

/-!
# A206516: Number of (n+1)X4 0..3 arrays with every 2X3 or 3X2 subblock having no more than four equal edges, and new values 0..3 introduced in row major order.

The programs for A206516, there is no canonical definition to state claims against.
-/

/-! ## A206516.P3315430590449704826

`A206521(∑[n+2]+4)`
-/

namespace A206516.P3315430590449704826
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206521 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A206516.P3315430590449704826

/-!
# A206522: The pairwise differences of the terms of A004210.

The programs for A206522, there is no canonical definition to state claims against.
-/

/-! ## A206522.P6341398751493274284

`∑[A086161(A128592(2*(n+1)))%3]+n+1`
-/

namespace A206522.P6341398751493274284
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A086161 (A128592 (2 * (n + 1))).toNat) 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ) + 1

end

end A206522.P6341398751493274284

/-! ## A206522.P18006470463008171900

`A101885(n+1)-A010054(A000975(n))`
-/

namespace A206522.P18006470463008171900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101885 (n + 1) - A010054 (A000975 n).toNat

end

end A206522.P18006470463008171900

/-! ## A206522.P2430893980164510821

`A324705(n+1)+A093921(A133370(n+1))`
-/

namespace A206522.P2430893980164510821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324705 (n + 1) + A093921 (A133370 (n + 1)).toNat

end

end A206522.P2430893980164510821

/-!
# A206525: a(n) = 113*(n-1) - a(n-1) with n>1, a(1)=51.

The programs for A206525, the canonical program `A206525.P9352038083482242273` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A206525 has offset 1).

The definition of A206525 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `113*n-a(n-1)` (program `A206525.P9352038083482242273`, by `A206525.P9352038083482242273.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A206525.P18408575607385186796

`a(n-2)+113` with `a(0)=51, a(1)=62`
-/

namespace A206525.P18408575607385186796
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [51, 62] fun n a =>
  a (n - 2) + 113

end

end A206525.P18408575607385186796

namespace A206525

/-- `a(n-2)+113` -/
def P18408575607385186796.Spec : Prop :=
  ∀ n, (P18408575607385186796.a n : ℤ) = A206525 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P18408575607385186796.correct : P18408575607385186796.Spec := by
  sequence_tactic Tactics.keepers_merged [A206525] [A206525.P18408575607385186796.a, A206525.P9352038083482242273.a] []

end A206525

/-! ## A206525.P9352038083482242273

`113*n-a(n-1)` with `a(0)=51`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A206525

/-- `113*n-a(n-1)` -/
def P9352038083482242273.Spec : Prop :=
  ∀ n, P9352038083482242273.a n = A206525 (n + 1)

theorem P9352038083482242273.correct : P9352038083482242273.Spec := by
  intro n
  simp only [A206525, Nat.add_sub_cancel]

end A206525

/-! ## A206525.P14561201777339313470

`ogf((51+11x+51x^2)/(1-x-x^2+x^3))`
-/

namespace A206525.P14561201777339313470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [51, 11, 51] [1, -1, -1, 1] n

end

end A206525.P14561201777339313470

namespace A206525

/-- `ogf((51+11x+51x^2)/(1-x-x^2+x^3))` -/
def P14561201777339313470.Spec : Prop :=
  ∀ n, P14561201777339313470.a n = A206525 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P14561201777339313470.correct : P14561201777339313470.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A206525, Nat.add_sub_cancel, A206525.P14561201777339313470.a, A206525.P9352038083482242273.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A206525

/-!
# A206526: a(n) = 137*(n-1) - a(n-1) with n>1, a(1)=31.

The programs for A206526, the canonical program `A206526.P16620275285836275588` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A206526 has offset 1).

The definition of A206526 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `137*n-a(n-1)` (program `A206526.P16620275285836275588`, by `A206526.P16620275285836275588.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A206526.P8537151212418741911

`a(n-2)+137` with `a(0)=31, a(1)=106`
-/

namespace A206526.P8537151212418741911
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [31, 106] fun n a =>
  a (n - 2) + 137

end

end A206526.P8537151212418741911

namespace A206526

/-- `a(n-2)+137` -/
def P8537151212418741911.Spec : Prop :=
  ∀ n, (P8537151212418741911.a n : ℤ) = A206526 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P8537151212418741911.correct : P8537151212418741911.Spec := by
  sequence_tactic Tactics.keepers_merged [A206526] [A206526.P8537151212418741911.a, A206526.P16620275285836275588.a] []

end A206526

/-! ## A206526.P16620275285836275588

`137*n-a(n-1)` with `a(0)=31`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A206526

/-- `137*n-a(n-1)` -/
def P16620275285836275588.Spec : Prop :=
  ∀ n, P16620275285836275588.a n = A206526 (n + 1)

theorem P16620275285836275588.correct : P16620275285836275588.Spec := by
  intro n
  simp only [A206526, Nat.add_sub_cancel]

end A206526

/-! ## A206526.P5277265945993607434

`ogf((31+75x+31x^2)/(1-x-x^2+x^3))`
-/

namespace A206526.P5277265945993607434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [31, 75, 31] [1, -1, -1, 1] n

end

end A206526.P5277265945993607434

namespace A206526

/-- `ogf((31+75x+31x^2)/(1-x-x^2+x^3))` -/
def P5277265945993607434.Spec : Prop :=
  ∀ n, P5277265945993607434.a n = A206526 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P5277265945993607434.correct : P5277265945993607434.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A206526, Nat.add_sub_cancel, A206526.P5277265945993607434.a, A206526.P16620275285836275588.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A206526

/-! ## A206526.P17649741485087742132

`A155097(n+1)+A053742(n)`
-/

namespace A206526.P17649741485087742132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155097 (n + 1) + A053742 n

end

end A206526.P17649741485087742132

namespace A206526

/-- `A155097(n+1)+A053742(n)` -/
def P17649741485087742132.Spec : Prop :=
  ∀ n, P17649741485087742132.a n = A206526 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17649741485087742132.correct : P17649741485087742132.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206526] [A206526.P17649741485087742132.a, A206526.P16620275285836275588.a] [A053742, A053742.P14573697314274550349.a, A155097, A155097.P12460899812211951792.a]

end A206526

/-! ## A206526.P13144860781654152743

`Δ[A195047(n)+A158558(n)]`
-/

namespace A206526.P13144860781654152743
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195047 n + A158558 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A206526.P13144860781654152743

namespace A206526

/-- `Δ[A195047(n)+A158558(n)]` -/
def P13144860781654152743.Spec : Prop :=
  ∀ n, P13144860781654152743.a n = A206526 (n + 1)

end A206526

/-! ## A206526.P3414599909451863183

`Δ[A195047(3*n)-(2*n)²]`
-/

namespace A206526.P3414599909451863183
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195047 (3 * n) - ((2 * n) ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A206526.P3414599909451863183

namespace A206526

/-- `Δ[A195047(3*n)-(2*n)²]` -/
def P3414599909451863183.Spec : Prop :=
  ∀ n, P3414599909451863183.a n = A206526 (n + 1)

end A206526

/-! ## A206526.P1637793727848404240

`A270296(n+1)+A008593(A047336(n+1))`
-/

namespace A206526.P1637793727848404240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270296 (n + 1) + A008593 (A047336 (n + 1)).toNat

end

end A206526.P1637793727848404240

namespace A206526

/-- `A270296(n+1)+A008593(A047336(n+1))` -/
def P1637793727848404240.Spec : Prop :=
  ∀ n, P1637793727848404240.a n = A206526 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1637793727848404240.correct : P1637793727848404240.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206526] [A206526.P1637793727848404240.a, A206526.P16620275285836275588.a] [A008593, A008593.P2680892499938115192.a, A047336, A047336.P15188184093084542706.a, A270296, A270296.P17548243857982245723.a, A001651, A001651.P13723075172717705446.a]

end A206526

/-! ## A206526.P16755550336645193917

`A169610(n+1)+A017341(A016873(n))`
-/

namespace A206526.P16755550336645193917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169610 (n + 1) + A017341 (A016873 n).toNat

end

end A206526.P16755550336645193917

namespace A206526

/-- `A169610(n+1)+A017341(A016873(n))` -/
def P16755550336645193917.Spec : Prop :=
  ∀ n, P16755550336645193917.a n = A206526 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16755550336645193917.correct : P16755550336645193917.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206526] [A206526.P16755550336645193917.a, A206526.P16620275285836275588.a] [A016873, A016873.P366335242068170250.a, A017341, A017341.P14977180853961305525.a, A169610, A169610.P8290148996841071506.a]

end A206526

/-!
# A206527: 3^n concatenated with itself.

The programs for A206527, the canonical program `A206527.P17662321040219862947` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A206527 has offset 0).

The definition of A206527 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A206527.P17662321040219862947

`A020338(3^n)`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A206527

/-- `A020338(3^n)` -/
def P17662321040219862947.Spec : Prop :=
  ∀ n, P17662321040219862947.a n = A206527 n

theorem P17662321040219862947.correct : P17662321040219862947.Spec := by
  intro n
  simp only [A206527]

end A206527

/-! ## A206527.P11575937631806247985

`A000244(n)*A000533(A034888(n))`
-/

namespace A206527.P11575937631806247985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000244 n * A000533 (A034888 n).toNat

end

end A206527.P11575937631806247985

namespace A206527

/-- `A000244(n)*A000533(A034888(n))` -/
def P11575937631806247985.Spec : Prop :=
  ∀ n, P11575937631806247985.a n = A206527 n

end A206527

/-! ## A206527.P16716473359118720466

`∑[A025192(n)]*A000533(A034888(n))`
-/

namespace A206527.P16716473359118720466
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025192 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A000533 (A034888 n).toNat

end

end A206527.P16716473359118720466

namespace A206527

/-- `∑[A025192(n)]*A000533(A034888(n))` -/
def P16716473359118720466.Spec : Prop :=
  ∀ n, P16716473359118720466.a n = A206527 n

end A206527

/-! ## A206527.P1662493352589476462

`Δ[A115098(n)]*A000533(A034888(n))`
-/

namespace A206527.P1662493352589476462
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115098 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A000533 (A034888 n).toNat

end

end A206527.P1662493352589476462

namespace A206527

/-- `Δ[A115098(n)]*A000533(A034888(n))` -/
def P1662493352589476462.Spec : Prop :=
  ∀ n, P1662493352589476462.a n = A206527 n

end A206527

/-! ## A206527.P2448747008687493287

`A000533(A034888(n))*A038754(2*n)`
-/

namespace A206527.P2448747008687493287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000533 (A034888 n).toNat * A038754 (2 * n)

end

end A206527.P2448747008687493287

namespace A206527

/-- `A000533(A034888(n))*A038754(2*n)` -/
def P2448747008687493287.Spec : Prop :=
  ∀ n, P2448747008687493287.a n = A206527 n

end A206527

/-!
# A206528: 5^n concatenated with itself.

The programs for A206528, the canonical program `A206528.P3167642556267065851` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A206528 has offset 0).

The definition of A206528 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A206528.P3167642556267065851

`A020338(5^n)`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A206528

/-- `A020338(5^n)` -/
def P3167642556267065851.Spec : Prop :=
  ∀ n, P3167642556267065851.a n = A206528 n

theorem P3167642556267065851.correct : P3167642556267065851.Spec := by
  intro n
  simp only [A206528]

end A206528

/-! ## A206528.P14997902044056672973

`A000351(n)*A000533(A210435(n))`
-/

namespace A206528.P14997902044056672973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000351 n * A000533 (A210435 n).toNat

end

end A206528.P14997902044056672973

namespace A206528

/-- `A000351(n)*A000533(A210435(n))` -/
def P14997902044056672973.Spec : Prop :=
  ∀ n, P14997902044056672973.a n = A206528 n

end A206528

/-! ## A206528.P2587308089097414768

`A001704(5^n)-1`
-/

namespace A206528.P2587308089097414768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001704 (5 ^ n) - 1

end

end A206528.P2587308089097414768

namespace A206528

/-- `A001704(5^n)-1` -/
def P2587308089097414768.Spec : Prop :=
  ∀ n, P2587308089097414768.a n = A206528 n

end A206528

/-!
# A206529: 7^n concatenated with itself.

The programs for A206529, the canonical program `A206529.P17804462601865261922` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A206529 has offset 0).

The definition of A206529 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A206529.P17804462601865261922

`A020338(7^n)`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A206529

/-- `A020338(7^n)` -/
def P17804462601865261922.Spec : Prop :=
  ∀ n, P17804462601865261922.a n = A206529 n

theorem P17804462601865261922.correct : P17804462601865261922.Spec := by
  intro n
  simp only [A206529]

end A206529

/-! ## A206529.P13475071199496912524

`A001704(7^n)-1`
-/

namespace A206529.P13475071199496912524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001704 (7 ^ n) - 1

end

end A206529.P13475071199496912524

namespace A206529

/-- `A001704(7^n)-1` -/
def P13475071199496912524.Spec : Prop :=
  ∀ n, P13475071199496912524.a n = A206529 n

end A206529

/-!
# A206531: a(n) = (2*(n+1)*(2*n+1)-1)*a(n-1) + 2*n*(2*n-1)*a(n-2), a(0)=0, a(1)=2.

The programs for A206531, the canonical program `A206531.P889589132863356781` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A206531 has offset 0).

The definition of A206531 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A206531.P889589132863356781

`A082108(n)*a(n-1)+A002939(n)*a(n-2)` with `a(0)=0, a(1)=2`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A206531

/-- `A082108(n)*a(n-1)+A002939(n)*a(n-2)` -/
def P889589132863356781.Spec : Prop :=
  ∀ n, P889589132863356781.a n = A206531 n

theorem P889589132863356781.correct : P889589132863356781.Spec := by
  intro n
  simp only [A206531]

end A206531

/-! ## A206531.P2858631498353762080

`or(4, a(n-1)*∑[8*n+2])-2` with `a(0)=0`
-/

namespace A206531.P2858631498353762080
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8 * n + 2

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  Int.lor 4 (a (n - 1) * ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)) - 2

end

end A206531.P2858631498353762080

namespace A206531

/-- `or(4, a(n-1)*∑[8*n+2])-2` -/
def P2858631498353762080.Spec : Prop :=
  ∀ n, P2858631498353762080.a n = A206531 n

end A206531

/-! ## A206531.P12033677676024235283

`A103517(n)!%A206532(n)`
-/

namespace A206531.P12033677676024235283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Nat.factorial (A103517 n).toNat : ℤ) (A206532 n)

end

end A206531.P12033677676024235283

namespace A206531

/-- `A103517(n)!%A206532(n)` -/
def P12033677676024235283.Spec : Prop :=
  ∀ n, P12033677676024235283.a n = A206531 n

end A206531

/-! ## A206531.P14341303775128145360

`A317108(n+1)!%A206532(n)`
-/

namespace A206531.P14341303775128145360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Nat.factorial (A317108 (n + 1)).toNat : ℤ) (A206532 n)

end

end A206531.P14341303775128145360

namespace A206531

/-- `A317108(n+1)!%A206532(n)` -/
def P14341303775128145360.Spec : Prop :=
  ∀ n, P14341303775128145360.a n = A206531 n

end A206531

/-! ## A206531.P1291079396508898143

`A000142(2*(n+1))%A206532(n)`
-/

namespace A206531.P1291079396508898143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000142 (2 * (n + 1))) (A206532 n)

end

end A206531.P1291079396508898143

namespace A206531

/-- `A000142(2*(n+1))%A206532(n)` -/
def P1291079396508898143.Spec : Prop :=
  ∀ n, P1291079396508898143.a n = A206531 n

end A206531

/-!
# A206532: a(n) = (2(n+1)(2n+1)-1) * a(n-1) + 2n(2n-1) * a(n-2), a(0) = 1, a(1) = 11.

The programs for A206532, there is no canonical definition to state claims against.
-/

/-! ## A206532.P18385438263505591812

`A145063(2*n+3)+(4*n+2)*(n+1)*a(n-1)` with `a(0)=1`
-/

namespace A206532.P18385438263505591812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A145063 (2 * n + 3) + ((4 * n + 2) * (n + 1) : ℤ) * a (n - 1)

end

end A206532.P18385438263505591812

/-! ## A206532.P10092420900611239214

`a(n-1)*A002939(n+1)-A062157(n)` with `a(0)=1`
-/

namespace A206532.P10092420900611239214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) * A002939 (n + 1) - A062157 n

end

end A206532.P10092420900611239214

/-! ## A206532.P186086620223977914

`(2*(n+1))!-A275651(n+1)`
-/

namespace A206532.P186086620223977914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (2 * (n + 1)) : ℤ) - A275651 (n + 1)

end

end A206532.P186086620223977914

/-! ## A206532.P5052028773295921515

`A010050(n+1)-A275651(n+1)`
-/

namespace A206532.P5052028773295921515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010050 (n + 1) - A275651 (n + 1)

end

end A206532.P5052028773295921515

/-! ## A206532.P9675655392399584554

`A000142(2*(n+1))-abs(A337749(2*(n+1)))`
-/

namespace A206532.P9675655392399584554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 (2 * (n + 1)) - |A337749 (2 * (n + 1))|

end

end A206532.P9675655392399584554

/-!
# A206534: Number of (n+1) X (n+1) 0..2 arrays with the number of clockwise edge increases in 2 X 2 subblocks nondecreasing, and counterclockwise edge increases nonincreasing, rightwards and downwards.

The programs for A206534, there is no canonical definition to state claims against.
-/

/-! ## A206534.P1491250766839255880

`A206542((n+1)²+n²)`
-/

namespace A206534.P1491250766839255880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206542 ((n + 1) ^ 2 + n ^ 2)

end

end A206534.P1491250766839255880

/-!
# A206535: Number of (n+1) X 2 0..2 arrays with the number of clockwise edge increases in 2 X 2 subblocks nondecreasing, and counterclockwise edge increases nonincreasing, rightwards and downwards.

The programs for A206535, the canonical program `A206535.P15973844598957514360` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A206535 has offset 1).

The definition of A206535 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 154 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A206535.P15973844598957514360

`ogf((81-168x-444x^2-72x^3+354x^4+678x^5+333x^6+54x^7)/(1-7x+9x^2+15x^3-18x^4))`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A206535

/-- `ogf((81-168x-444x^2-72x^3+354x^4+678x^5+333x^6+54x^7)/(1-7x+9x^2+15x^3-18x^4))` -/
def P15973844598957514360.Spec : Prop :=
  ∀ n, P15973844598957514360.a n = A206535 (n + 1)

theorem P15973844598957514360.correct : P15973844598957514360.Spec := by
  intro n
  simp only [A206535, Nat.add_sub_cancel]

end A206535

/-! ## A206535.P6577020056654203238

`A206542(∑[n]+1)`
-/

namespace A206535.P6577020056654203238
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206542 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A206535.P6577020056654203238

namespace A206535

/-- `A206542(∑[n]+1)` -/
def P6577020056654203238.Spec : Prop :=
  ∀ n, P6577020056654203238.a n = A206535 (n + 1)

end A206535

/-! ## A206535.P16386502344105032848

`record[root(A206542(n+1), A109128(n))]`
-/

namespace A206535.P16386502344105032848
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A206542 (n + 1) : ℝ) ^ (1 / (A109128 n : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A206535.P16386502344105032848

namespace A206535

/-- `record[root(A206542(n+1), A109128(n))]` -/
def P16386502344105032848.Spec : Prop :=
  ∀ n, P16386502344105032848.a n = (A206535 (n + 1) : ℝ)

end A206535

/-! ## A206535.P1299014102298746621

`record[root(A206542(n+1), A160449(n))]`
-/

namespace A206535.P1299014102298746621
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A206542 (n + 1) : ℝ) ^ (1 / (A160449 n : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A206535.P1299014102298746621

namespace A206535

/-- `record[root(A206542(n+1), A160449(n))]` -/
def P1299014102298746621.Spec : Prop :=
  ∀ n, P1299014102298746621.a n = (A206535 (n + 1) : ℝ)

end A206535

/-! ## A206535.P8891912117323551467

`record[gcd(A002262(n), A206542(n+1))]`
-/

namespace A206535.P8891912117323551467
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002262 n) (A206542 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A206535.P8891912117323551467

namespace A206535

/-- `record[gcd(A002262(n), A206542(n+1))]` -/
def P8891912117323551467.Spec : Prop :=
  ∀ n, (P8891912117323551467.a n : ℤ) = A206535 (n + 1)

end A206535

/-!
# A206536: Number of (n+1) X 3 0..2 arrays with the number of clockwise edge increases in 2 X 2 subblocks nondecreasing, and counterclockwise edge increases nonincreasing, rightwards and downwards.

The programs for A206536, there is no canonical definition to state claims against.
-/

/-! ## A206536.P16504754095850583975

`A206542(∑[n+1]+2)`
-/

namespace A206536.P16504754095850583975
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206542 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A206536.P16504754095850583975

/-! ## A206536.P16043997670575975703

`record[gcd(A002262(n), A206542(n+2))]`
-/

namespace A206536.P16043997670575975703
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002262 n) (A206542 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A206536.P16043997670575975703

/-! ## A206536.P15421976511732395820

`record[root(A206542(n+2), A200370(n+1))]`
-/

namespace A206536.P15421976511732395820
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A206542 (n + 2) : ℝ) ^ (1 / (A200370 (n + 1) : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A206536.P15421976511732395820

/-! ## A206536.P7800038538668981122

`record[A206542(abs(A201163(n)))]`
-/

namespace A206536.P7800038538668981122
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206542 |A201163 n|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A206536.P7800038538668981122

/-! ## A206536.P8931739955466168047

`record[A206542(Δ[A003453(n+5)])]`
-/

namespace A206536.P8931739955466168047
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003453 (n + 5)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206542 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A206536.P8931739955466168047

/-!
# A206537: Number of (n+1) X 4 0..2 arrays with the number of clockwise edge increases in 2 X 2 subblocks nondecreasing, and counterclockwise edge increases nonincreasing, rightwards and downwards.

The programs for A206537, there is no canonical definition to state claims against.
-/

/-! ## A206537.P11746854347415672779

`A206542(∑[n+2]+4)`
-/

namespace A206537.P11746854347415672779
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206542 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A206537.P11746854347415672779

/-! ## A206537.P45469555661440544

`record[A206542(A198464(n+1))]`
-/

namespace A206537.P45469555661440544
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206542 (A198464 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A206537.P45469555661440544

/-!
# A206538: Number of (n+1) X 5 0..2 arrays with the number of clockwise edge increases in 2 X 2 subblocks nondecreasing, and counterclockwise edge increases nonincreasing, rightwards and downwards.

The programs for A206538, there is no canonical definition to state claims against.
-/

/-! ## A206538.P12117818219690310363

`A206542(A374004(n+1))`
-/

namespace A206538.P12117818219690310363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206542 (A374004 (n + 1)).toNat

end

end A206538.P12117818219690310363

/-! ## A206538.P17208973247828840853

`A206542(A141214(n+1))`
-/

namespace A206538.P17208973247828840853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206542 (A141214 (n + 1)).toNat

end

end A206538.P17208973247828840853

/-!
# A206539: Number of (n+1) X 6 0..2 arrays with the number of clockwise edge increases in 2 X 2 subblocks nondecreasing, and counterclockwise edge increases nonincreasing, rightwards and downwards.

The programs for A206539, there is no canonical definition to state claims against.
-/

/-! ## A206539.P12719973874784877376

`A206542(A374005(n+1))`
-/

namespace A206539.P12719973874784877376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206542 (A374005 (n + 1)).toNat

end

end A206539.P12719973874784877376

/-! ## A206539.P12946488308755673307

`record[A206542(A198464(n+1)+7)]`
-/

namespace A206539.P12946488308755673307
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206542 (A198464 (n + 1) + 7).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A206539.P12946488308755673307

/-!
# A206540: Number of (n+1) X 7 0..2 arrays with the number of clockwise edge increases in 2 X 2 subblocks nondecreasing, and counterclockwise edge increases nonincreasing, rightwards and downwards.

The programs for A206540, there is no canonical definition to state claims against.
-/

/-! ## A206540.P11679657072106646215

`A206542(A374007(n+1))`
-/

namespace A206540.P11679657072106646215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206542 (A374007 (n + 1)).toNat

end

end A206540.P11679657072106646215

/-!
# A206541: Number of (n+1) X 8 0..2 arrays with the number of clockwise edge increases in 2 X 2 subblocks nondecreasing, and counterclockwise edge increases nonincreasing, rightwards and downwards.

The programs for A206541, there is no canonical definition to state claims against.
-/

/-! ## A206541.P17189106511082631688

`A206542(A374008(n+1))`
-/

namespace A206541.P17189106511082631688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206542 (A374008 (n + 1)).toNat

end

end A206541.P17189106511082631688

/-!
# A206543: Period 10: repeat 1, 3, 5, 7, 9, 9, 7, 5, 3, 1.

The programs for A206543, the canonical program `A206543.P14866210944393496989` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A206543 has offset 1).

The definition of A206543 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A206543.anchor (n : ℕ) (hn : 1 ≤ n) : A206543 n = [1, 3, 5, 7, 9, 9, 7, 5, 3, 1].getD ((n - 1) % 10) 0` in `Proof.A206.A206543`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A206543.P14961198606631776664

`ogf((1+3x+5x^2+7x^3+9x^4+9x^5+7x^6+5x^7+3x^8+x^9)/(1-x^10))`
-/

namespace A206543.P14961198606631776664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3, 5, 7, 9, 9, 7, 5, 3, 1] [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1] n

end

end A206543.P14961198606631776664

namespace A206543

/-- `ogf((1+3x+5x^2+7x^3+9x^4+9x^5+7x^6+5x^7+3x^8+x^9)/(1-x^10))` -/
def P14961198606631776664.Spec : Prop :=
  ∀ n, P14961198606631776664.a n = A206543 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P14961198606631776664.correct : P14961198606631776664.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A206543, Nat.add_sub_cancel, A206543.P14961198606631776664.a, A206543.P14866210944393496989.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 5 = m by omega, show m < m + 5 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, show m + 8 - 5 = m + 3 by omega, show m + 3 < m + 8 by omega, show m + 9 - 5 = m + 4 by omega, show m + 4 < m + 9 by omega, show m + 10 - 5 = m + 5 by omega, show m + 5 < m + 10 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 10) _ _ (by simp)]
        simp only [show m + 10 - 5 = m + 5 by omega, show m + 5 < m + 10 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A206543

/-! ## A206543.P14866210944393496989

`10-a(n-5)` with `a(0)=1, a(1)=3, a(2)=5, a(3)=7, a(4)=9`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A206543

/-- `10-a(n-5)` -/
def P14866210944393496989.Spec : Prop :=
  ∀ n, P14866210944393496989.a n = A206543 (n + 1)

theorem P14866210944393496989.correct : P14866210944393496989.Spec := by
  intro n
  simp only [A206543, Nat.add_sub_cancel]

end A206543

/-!
# A206544: Period 12: repeat 1, 3, 5, 7, 9, 11, 11, 9, 7, 5, 3, 1.

The programs for A206544, the canonical program `A206544.P9368968590274784501` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A206544 has offset 1).

The definition of A206544 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A206544.anchor (n : ℕ) (hn : 1 ≤ n) : A206544 n = [1, 3, 5, 7, 9, 11, 11, 9, 7, 5, 3, 1].getD ((n - 1) % 12) 0` in `Proof.A206.A206544`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A206544.P9368968590274784501

`ogf((1+3x+5x^2+7x^3+9x^4+11x^5+11x^6+9x^7+7x^8+5x^9+3x^10+x^11)/(1-x^12))`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A206544

/-- `ogf((1+3x+5x^2+7x^3+9x^4+11x^5+11x^6+9x^7+7x^8+5x^9+3x^10+x^11)/(1-x^12))` -/
def P9368968590274784501.Spec : Prop :=
  ∀ n, P9368968590274784501.a n = A206544 (n + 1)

theorem P9368968590274784501.correct : P9368968590274784501.Spec := by
  intro n
  simp only [A206544, Nat.add_sub_cancel]

end A206544

/-!
# A206545: Period length 16: repeat 1, 3, 5, 7, 9, 11, 13, 15, 15, 13, 11, 9, 7, 5, 3, 1.

The programs for A206545, the canonical program `A206545.P16085938123302613848` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A206545 has offset 1).

The definition of A206545 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A206545.P16085938123302613848

`abs(xor(7, n)-xor(8, n))`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A206545

/-- `abs(xor(7, n)-xor(8, n))` -/
def P16085938123302613848.Spec : Prop :=
  ∀ n, P16085938123302613848.a n = A206545 (n + 1)

theorem P16085938123302613848.correct : P16085938123302613848.Spec := by
  intro n
  simp only [A206545, Nat.add_sub_cancel]

end A206545

/-!
# A206546: Period 8: repeat [1, 7, 11, 13, 13, 11, 7, 1].

The programs for A206546, the canonical program `A206546.P14900810413440377820` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A206546 has offset 1).

The definition of A206546 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A206546.anchor (n : ℕ) (hn : 1 ≤ n) : A206546 n = [1, 7, 11, 13, 13, 11, 7, 1].getD ((n - 1) % 8) 0` in `Proof.A206.A206546`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A206546.P14900810413440377820

`ogf((1+7x+11x^2+13x^3+13x^4+11x^5+7x^6+x^7)/(1-x^8))`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A206546

/-- `ogf((1+7x+11x^2+13x^3+13x^4+11x^5+7x^6+x^7)/(1-x^8))` -/
def P14900810413440377820.Spec : Prop :=
  ∀ n, P14900810413440377820.a n = A206546 (n + 1)

theorem P14900810413440377820.correct : P14900810413440377820.Spec := by
  intro n
  simp only [A206546, Nat.add_sub_cancel]

end A206546

/-!
# A206547: Positive odd numbers relatively prime to 21.

The programs for A206547, the canonical program `A206547.P14338122709529428214` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A206547 has offset 1).

The definition of A206547 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A206547.P14338122709529428214

`ogf((1+4x+6x^2+2x^3+4x^4+2x^5+4x^6+2x^7+4x^8+2x^9+6x^10+4x^11+x^12)/(1-x-x^12+x^13))`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A206547

/-- `ogf((1+4x+6x^2+2x^3+4x^4+2x^5+4x^6+2x^7+4x^8+2x^9+6x^10+4x^11+x^12)/(1-x-x^12+x^13))` -/
def P14338122709529428214.Spec : Prop :=
  ∀ n, P14338122709529428214.a n = A206547 (n + 1)

theorem P14338122709529428214.correct : P14338122709529428214.Spec := by
  intro n
  simp only [A206547, Nat.add_sub_cancel]

end A206547

/-! ## A206547.P17832080758226816557

`record[lcm(42, 7-n)/42]`
-/

namespace A206547.P17832080758226816557
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm 42 (7 - (n : ℤ)) : ℚ) / 42

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A206547.P17832080758226816557

namespace A206547

/-- `record[lcm(42, 7-n)/42]` -/
def P17832080758226816557.Spec : Prop :=
  ∀ n, P17832080758226816557.a n = (A206547 (n + 1) : ℚ)

end A206547

/-! ## A206547.P10858324038006416411

`filter[1+n*2, gcd(21, #)]`
-/

namespace A206547.P10858324038006416411
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n * 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => Nat.gcd 21 (f1 j) = 1) n)

end

end A206547.P10858324038006416411

namespace A206547

/-- `filter[1+n*2, gcd(21, #)]` -/
def P10858324038006416411.Spec : Prop :=
  ∀ n, (P10858324038006416411.a n : ℤ) = A206547 (n + 1)

end A206547

/-! ## A206547.P853000144665941961

`eq[1, gcd(n, 7-gcd(7, n))]`
-/

namespace A206547.P853000144665941961
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n : ℤ) (7 - (Nat.gcd 7 n : ℤ))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A206547.P853000144665941961

namespace A206547

/-- `eq[1, gcd(n, 7-gcd(7, n))]` -/
def P853000144665941961.Spec : Prop :=
  ∀ n, (P853000144665941961.a n : ℤ) = A206547 (n + 1)

end A206547

/-! ## A206547.P13633639755104177493

`record[n+1-(n^6)%42]`
-/

namespace A206547.P13633639755104177493
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - ((n ^ 6 % 42 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A206547.P13633639755104177493

namespace A206547

/-- `record[n+1-(n^6)%42]` -/
def P13633639755104177493.Spec : Prop :=
  ∀ n, P13633639755104177493.a n = A206547 (n + 1)

end A206547

/-! ## A206547.P14386363960958669300

`record[(2*n+1)/gcd(2*n+1, 3*(n-3))]`
-/

namespace A206547.P14386363960958669300
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * n + 1 : ℚ) / (Int.gcd (2 * n + 1 : ℤ) (3 * ((n : ℤ) - 3)) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A206547.P14386363960958669300

namespace A206547

/-- `record[(2*n+1)/gcd(2*n+1, 3*(n-3))]` -/
def P14386363960958669300.Spec : Prop :=
  ∀ n, P14386363960958669300.a n = (A206547 (n + 1) : ℚ)

end A206547

/-! ## A206547.P5059484356243100393

`filter[A162699(n+1), A187074(#)]`
-/

namespace A206547.P5059484356243100393
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162699 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A187074 (f1 j).toNat = 1) n)

end

end A206547.P5059484356243100393

namespace A206547

/-- `filter[A162699(n+1), A187074(#)]` -/
def P5059484356243100393.Spec : Prop :=
  ∀ n, P5059484356243100393.a n = A206547 (n + 1)

end A206547

/-! ## A206547.P11695289293522535501

`filter[A162699(n+1), A320106(#)]`
-/

namespace A206547.P11695289293522535501
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162699 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A320106 (f1 j).toNat = 1) n)

end

end A206547.P11695289293522535501

namespace A206547

/-- `filter[A162699(n+1), A320106(#)]` -/
def P11695289293522535501.Spec : Prop :=
  ∀ n, P11695289293522535501.a n = A206547 (n + 1)

end A206547

/-! ## A206547.P15072336304346554343

`filter[A162699(n+1), A354354(#)]`
-/

namespace A206547.P15072336304346554343
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162699 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354354 (f1 j).toNat = 1) n)

end

end A206547.P15072336304346554343

namespace A206547

/-- `filter[A162699(n+1), A354354(#)]` -/
def P15072336304346554343.Spec : Prop :=
  ∀ n, P15072336304346554343.a n = A206547 (n + 1)

end A206547

/-! ## A206547.P75636760780528707

`filter[A162699(n+1), A359374(#)]`
-/

namespace A206547.P75636760780528707
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162699 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359374 (f1 j).toNat = 1) n)

end

end A206547.P75636760780528707

namespace A206547

/-- `filter[A162699(n+1), A359374(#)]` -/
def P75636760780528707.Spec : Prop :=
  ∀ n, P75636760780528707.a n = A206547 (n + 1)

end A206547

/-! ## A206547.P10222329616436077314

`filter[A162699(n+1), A373155(#)]`
-/

namespace A206547.P10222329616436077314
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162699 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373155 (f1 j).toNat = 1) n)

end

end A206547.P10222329616436077314

namespace A206547

/-- `filter[A162699(n+1), A373155(#)]` -/
def P10222329616436077314.Spec : Prop :=
  ∀ n, P10222329616436077314.a n = A206547 (n + 1)

end A206547

/-! ## A206547.P13054744660678819854

`filter[A162699(n+1), A373156(#)]`
-/

namespace A206547.P13054744660678819854
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162699 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373156 (f1 j).toNat = 1) n)

end

end A206547.P13054744660678819854

namespace A206547

/-- `filter[A162699(n+1), A373156(#)]` -/
def P13054744660678819854.Spec : Prop :=
  ∀ n, P13054744660678819854.a n = A206547 (n + 1)

end A206547

/-! ## A206547.P3642526594309417421

`filter[A162699(n+1), A374043(#)]`
-/

namespace A206547.P3642526594309417421
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162699 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374043 (f1 j).toNat = 1) n)

end

end A206547.P3642526594309417421

namespace A206547

/-- `filter[A162699(n+1), A374043(#)]` -/
def P3642526594309417421.Spec : Prop :=
  ∀ n, P3642526594309417421.a n = A206547 (n + 1)

end A206547

/-! ## A206547.P3758397490521703627

`∩[A007310(n+1), A162699(n+1)]`
-/

namespace A206547.P3758397490521703627
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007310 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162699 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A206547.P3758397490521703627

namespace A206547

/-- `∩[A007310(n+1), A162699(n+1)]` -/
def P3758397490521703627.Spec : Prop :=
  ∀ n, (P3758397490521703627.a n : ℤ) = A206547 (n + 1)

end A206547

/-! ## A206547.P16640163906424713665

`∩[A064615(n+1), A162699(n+1)]`
-/

namespace A206547.P16640163906424713665
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064615 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162699 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A206547.P16640163906424713665

namespace A206547

/-- `∩[A064615(n+1), A162699(n+1)]` -/
def P16640163906424713665.Spec : Prop :=
  ∀ n, (P16640163906424713665.a n : ℤ) = A206547 (n + 1)

end A206547

/-! ## A206547.P15260861186964540598

`∩[A162699(n+1), A259749(n+1)]`
-/

namespace A206547.P15260861186964540598
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162699 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259749 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A206547.P15260861186964540598

namespace A206547

/-- `∩[A162699(n+1), A259749(n+1)]` -/
def P15260861186964540598.Spec : Prop :=
  ∀ n, (P15260861186964540598.a n : ℤ) = A206547 (n + 1)

end A206547

/-! ## A206547.P5290939148387899808

`∩[A084087(n+1), A162699(n+1)]`
-/

namespace A206547.P5290939148387899808
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084087 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162699 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A206547.P5290939148387899808

namespace A206547

/-- `∩[A084087(n+1), A162699(n+1)]` -/
def P5290939148387899808.Spec : Prop :=
  ∀ n, (P5290939148387899808.a n : ℤ) = A206547 (n + 1)

end A206547

/-! ## A206547.P5824814645715911836

`record[gcd(Δ[n²], A000540(n))]`
-/

namespace A206547.P5824814645715911836
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((f2 (n + 1) : ℤ) - (f2 n : ℤ)) (A000540 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A206547.P5824814645715911836

namespace A206547

/-- `record[gcd(Δ[n²], A000540(n))]` -/
def P5824814645715911836.Spec : Prop :=
  ∀ n, (P5824814645715911836.a n : ℤ) = A206547 (n + 1)

end A206547

/-! ## A206547.P14107611896977560792

`∩[A047259(n+1), A162699(n+1)]`
-/

namespace A206547.P14107611896977560792
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047259 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162699 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A206547.P14107611896977560792

namespace A206547

/-- `∩[A047259(n+1), A162699(n+1)]` -/
def P14107611896977560792.Spec : Prop :=
  ∀ n, (P14107611896977560792.a n : ℤ) = A206547 (n + 1)

end A206547

/-! ## A206547.P11207136498213075632

`∩[A047266(n+1), A162699(n+1)]`
-/

namespace A206547.P11207136498213075632
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047266 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162699 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A206547.P11207136498213075632

namespace A206547

/-- `∩[A047266(n+1), A162699(n+1)]` -/
def P11207136498213075632.Spec : Prop :=
  ∀ n, (P11207136498213075632.a n : ℤ) = A206547 (n + 1)

end A206547

/-!
# A206548: Period 12: repeat [1, 5, 11, 13, 17, 19, 19, 17, 13, 11, 5, 1].

The programs for A206548, the canonical program `A206548.P17948118842819733188` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A206548 has offset 1).

The definition of A206548 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A206548.anchor (n : ℕ) (hn : 1 ≤ n) : A206548 n = [1, 5, 11, 13, 17, 19, 19, 17, 13, 11, 5, 1].getD ((n - 1) % 12) 0` in `Proof.A206.A206548`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A206548.P17948118842819733188

`ogf((1+3x+3x^2+8x^4+3x^6+3x^7+x^8)/(1-2x+2x^2-x^3+x^6-2x^7+2x^8-x^9))`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A206548

/-- `ogf((1+3x+3x^2+8x^4+3x^6+3x^7+x^8)/(1-2x+2x^2-x^3+x^6-2x^7+2x^8-x^9))` -/
def P17948118842819733188.Spec : Prop :=
  ∀ n, P17948118842819733188.a n = A206548 (n + 1)

theorem P17948118842819733188.correct : P17948118842819733188.Spec := by
  intro n
  simp only [A206548, Nat.add_sub_cancel]

end A206548

/-!
# A206549: Nontrivial solution of x^2 == 1 (Modd p), where p is the n-th prime of the form 4*k+1, for odd restricted residue classes Modd p.

The programs for A206549, there is no canonical definition to state claims against.
-/

/-! ## A206549.P4291504816281539688

`1+2*A212353(n+1)`
-/

namespace A206549.P4291504816281539688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + 2 * A212353 (n + 1)

end

end A206549.P4291504816281539688

/-! ## A206549.P9458189068346560800

`A070669(2*p?[4*n+1])`
-/

namespace A206549.P9458189068346560800
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070669 (2 * f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A206549.P9458189068346560800

/-! ## A206549.P9408507030790094779

`p?[4*n+1]-A209874(n+1)`
-/

namespace A206549.P9408507030790094779
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) : ℤ) - A209874 (n + 1)

end

end A206549.P9408507030790094779

/-! ## A206549.P16990935491566183810

`A005408(A212353(n+1))`
-/

namespace A206549.P16990935491566183810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 (A212353 (n + 1)).toNat

end

end A206549.P16990935491566183810

/-! ## A206549.P15552871834482486649

`A004273(A212353(n+1)+1)`
-/

namespace A206549.P15552871834482486649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 (A212353 (n + 1) + 1).toNat

end

end A206549.P15552871834482486649

/-! ## A206549.P5339533085206219036

`A317439(A212353(n+1)+1)`
-/

namespace A206549.P5339533085206219036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317439 (A212353 (n + 1) + 1).toNat

end

end A206549.P5339533085206219036

/-! ## A206549.P13932170227827333075

`A004442(2*A212353(n+1))`
-/

namespace A206549.P13932170227827333075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004442 (2 * A212353 (n + 1)).toNat

end

end A206549.P13932170227827333075

/-! ## A206549.P1018184341489573353

`A002144(n+1)-A209874(n+1)`
-/

namespace A206549.P1018184341489573353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002144 (n + 1) - A209874 (n + 1)

end

end A206549.P1018184341489573353

/-! ## A206549.P6435558234879926830

`A002313(n+2)-A209874(n+1)`
-/

namespace A206549.P6435558234879926830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002313 (n + 2) - A209874 (n + 1)

end

end A206549.P6435558234879926830

/-! ## A206549.P18362859211706009247

`A014442(A002314(n+1))-A209874(n+1)`
-/

namespace A206549.P18362859211706009247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014442 (A002314 (n + 1)).toNat - A209874 (n + 1)

end

end A206549.P18362859211706009247

/-!
# A206551: Moduli n for which the multiplicative group Modd n is cyclic.

The programs for A206551, there is no canonical definition to state claims against.
-/

/-! ## A206551.P13533827468227587288

`1+comp[A206552(n+1)-1]`
-/

namespace A206551.P13533827468227587288
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206552 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A206551.P13533827468227587288

/-! ## A206551.P16372684847160403737

`lt[A034380(2*(1+n)), 3]+1`
-/

namespace A206551.P16372684847160403737
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034380 (2 * (1 + n))

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A206551.P16372684847160403737

/-! ## A206551.P1240231927175182271

`lt[n, 4*A002322(n+1)]+1`
-/

namespace A206551.P1240231927175182271
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A002322 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A206551.P1240231927175182271

/-! ## A206551.P6385425724145996267

`(lt[A034380(n+1), gcd(2, n+1)²]+1)/2`
-/

namespace A206551.P6385425724145996267
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034380 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 2 (n + 1) ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1 : ℚ) / 2

end

end A206551.P6385425724145996267

/-! ## A206551.P1531181705913633834

`lt[A002265(n), A002322(n+1)]+1`
-/

namespace A206551.P1531181705913633834
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002322 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A206551.P1531181705913633834

/-! ## A206551.P4273933769393672756

`comp[lt[2, A034380(A004277(n))]-1]+1`
-/

namespace A206551.P4273933769393672756
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034380 (A004277 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n : ℤ) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A206551.P4273933769393672756

/-! ## A206551.P18402632025878722841

`record[(n+1)%A008574(A011773(n+1))]`
-/

namespace A206551.P18402632025878722841
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n + 1 : ℤ) (A008574 (A011773 (n + 1)).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A206551.P18402632025878722841

/-! ## A206551.P7376108753889428974

`A110654(lt[A034380(n+1), A010684(n)])`
-/

namespace A206551.P7376108753889428974
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034380 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010684 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A206551.P7376108753889428974

/-! ## A206551.P11085642523569572950

`record[A032742(n+1)/A000010(A034380(n+1))]`
-/

namespace A206551.P11085642523569572950
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A032742 (n + 1) : ℚ) / (A000010 (A034380 (n + 1)).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A206551.P11085642523569572950

/-! ## A206551.P9627788781453208553

`record[A178804(n+1)/A025566(A034380(n+1))]`
-/

namespace A206551.P9627788781453208553
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A178804 (n + 1) : ℚ) / (A025566 (A034380 (n + 1)).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A206551.P9627788781453208553

/-!
# A206552: Moduli n for which the multiplicative group Modd n is non-cyclic (acyclic).

The programs for A206552, there is no canonical definition to state claims against.
-/

/-! ## A206552.P679365463588401196

`lt[2, A034380(2*(n+1))]+1`
-/

namespace A206552.P679365463588401196
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034380 (2 * (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A206552.P679365463588401196

/-! ## A206552.P6852754977104856977

`lt[4*A002322(n+1), n]+1`
-/

namespace A206552.P6852754977104856977
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A002322 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A206552.P6852754977104856977

/-! ## A206552.P5870228981533530095

`lt[2, A034380(gcd(n, C(2, n))+n)]`
-/

namespace A206552.P5870228981533530095
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034380 (Nat.gcd n (Nat.choose 2 n) + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A206552.P5870228981533530095

/-! ## A206552.P2638596690494892272

`lt[4, n/A002322(abs(1-n)+1)]`
-/

namespace A206552.P2638596690494892272
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (A002322 (|1 - (n : ℤ)| + 1).toNat : ℚ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℚ) < f2 j) n

end

end A206552.P2638596690494892272

/-! ## A206552.P9624542243158401024

`lt[4*A011773(n+1), n+1]+1`
-/

namespace A206552.P9624542243158401024
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A011773 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A206552.P9624542243158401024

/-! ## A206552.P14809558200667884072

`lt[2, A034380(A004277(n))]`
-/

namespace A206552.P14809558200667884072
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034380 (A004277 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A206552.P14809558200667884072

/-! ## A206552.P18406703854666151294

`lt[2, A034380(A028310(2*n))]`
-/

namespace A206552.P18406703854666151294
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034380 (A028310 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A206552.P18406703854666151294

/-! ## A206552.P3659125782096579108

`lt[2, A034380(A028310(n)+n)]`
-/

namespace A206552.P3659125782096579108
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034380 (A028310 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A206552.P3659125782096579108

/-! ## A206552.P41428931917694012

`A061767(lt[2, A034380(2*(n+1))])`
-/

namespace A206552.P41428931917694012
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034380 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061767 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A206552.P41428931917694012

/-! ## A206552.P5442156588118175469

`A113484(lt[2, A034380(2*(n+1))])`
-/

namespace A206552.P5442156588118175469
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034380 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113484 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A206552.P5442156588118175469

/-!
# A206554: Numbers n such that 2^n + 41*2^floor((n+1)/2) - 1 is prime.

The programs for A206554, there is no canonical definition to state claims against.
-/

/-! ## A206554.P2443285013729705687

`record[and(A001844(n), A057937(n+1))]`
-/

namespace A206554.P2443285013729705687
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A001844 n) (A057937 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A206554.P2443285013729705687

/-! ## A206554.P4828887519208774891

`record[and(A048654(n), A087092(n+1))]`
-/

namespace A206554.P4828887519208774891
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A048654 n) (A087092 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A206554.P4828887519208774891

/-! ## A206554.P7113859900465285089

`eq[A291304(n+2), A352226(n+1)]`
-/

namespace A206554.P7113859900465285089
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291304 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352226 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A206554.P7113859900465285089

/-! ## A206554.P4927703131519023638

`record[and(A057937(n+1), A057942(n+1))]`
-/

namespace A206554.P4927703131519023638
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A057937 (n + 1)) (A057942 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A206554.P4927703131519023638

/-!
# A206555: Number of 5's in the last section of the set of partitions of n.

The programs for A206555, there is no canonical definition to state claims against.
-/

/-! ## A206555.P8630677458958343543

`A240063(n-1)-a(n-1)` with `a(0)=0`
-/

namespace A206555.P8630677458958343543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A240063 (n - 1) - a (n - 1)

end

end A206555.P8630677458958343543

/-! ## A206555.P15622293325668453999

`A240065(n)-A240063(n+1)`
-/

namespace A206555.P15622293325668453999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240065 n - A240063 (n + 1)

end

end A206555.P15622293325668453999

/-! ## A206555.P18434639166273512021

`Δ[A024789(n+floor(3/(n+1)))]`
-/

namespace A206555.P18434639166273512021
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024789 ((n : ℤ) + ⌊3 / (n + 1 : ℚ)⌋).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A206555.P18434639166273512021

/-! ## A206555.P6032956630685155337

`A024789(n+1)-A024789(A028310(n))`
-/

namespace A206555.P6032956630685155337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024789 (n + 1) - A024789 (A028310 n).toNat

end

end A206555.P6032956630685155337

/-! ## A206555.P674277784222558182

`A024789(n+1)-A024789(A065033(2*n))`
-/

namespace A206555.P674277784222558182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024789 (n + 1) - A024789 (A065033 (2 * n)).toNat

end

end A206555.P674277784222558182

/-! ## A206555.P8036671240084090045

`A024789(n+1)-A024789(A000007(n)+n)`
-/

namespace A206555.P8036671240084090045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024789 (n + 1) - A024789 (A000007 n + (n : ℤ)).toNat

end

end A206555.P8036671240084090045

/-! ## A206555.P16462032760924233226

`A024789(n+1)-A024789(A004277(n)-n)`
-/

namespace A206555.P16462032760924233226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024789 (n + 1) - A024789 (A004277 n - (n : ℤ)).toNat

end

end A206555.P16462032760924233226

/-! ## A206555.P14089956348828740487

`A240063(n)-Δ[A024789(n+1)]`
-/

namespace A206555.P14089956348828740487
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024789 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240063 n - (f1 (n + 1) - f1 n)

end

end A206555.P14089956348828740487

/-!
# A206556: Number of 6's in the last section of the set of partitions of n.

The programs for A206556, there is no canonical definition to state claims against.
-/

/-! ## A206556.P5961809059770079323

`Δ[A024790(abs(1-n)+1)]`
-/

namespace A206556.P5961809059770079323
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024790 (|1 - (n : ℤ)| + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A206556.P5961809059770079323

/-! ## A206556.P16746925467072612026

`A024790(1+n)-A024790(A028310(n))`
-/

namespace A206556.P16746925467072612026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024790 (1 + n) - A024790 (A028310 n).toNat

end

end A206556.P16746925467072612026

/-! ## A206556.P5179329132948100698

`A024790(n+1)-A024790(A065033(2*n))`
-/

namespace A206556.P5179329132948100698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024790 (n + 1) - A024790 (A065033 (2 * n)).toNat

end

end A206556.P5179329132948100698

/-! ## A206556.P13257371215122847378

`A024790(n+1)-A024790(A233583(n+1))`
-/

namespace A206556.P13257371215122847378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024790 (n + 1) - A024790 (A233583 (n + 1)).toNat

end

end A206556.P13257371215122847378

/-!
# A206557: Number of 7's in the last section of the set of partitions of n.

The programs for A206557, there is no canonical definition to state claims against.
-/

/-! ## A206557.P14320744395875852732

`Δ[A024791(1+abs(n-1))]`
-/

namespace A206557.P14320744395875852732
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024791 (1 + |(n : ℤ) - 1|).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A206557.P14320744395875852732

/-! ## A206557.P6215638244094209756

`A024791(1+n)-A024791(A028310(n))`
-/

namespace A206557.P6215638244094209756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024791 (1 + n) - A024791 (A028310 n).toNat

end

end A206557.P6215638244094209756

/-! ## A206557.P18039530635079796039

`A024791(n+1)-A024791(A065033(2*n))`
-/

namespace A206557.P18039530635079796039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024791 (n + 1) - A024791 (A065033 (2 * n)).toNat

end

end A206557.P18039530635079796039

/-! ## A206557.P4730380207479127441

`A024791(n+1)-A024791(A233583(n+1))`
-/

namespace A206557.P4730380207479127441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024791 (n + 1) - A024791 (A233583 (n + 1)).toNat

end

end A206557.P4730380207479127441

/-!
# A206558: Number of 8's in the last section of the set of partitions of n.

The programs for A206558, there is no canonical definition to state claims against.
-/

/-! ## A206558.P7720501997173279924

`Δ[A024792(floor(acot(n)+n))]`
-/

namespace A206558.P7720501997173279924
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024792 ⌊SequenceMachineLib.acot (n : ℝ) + (n : ℝ)⌋.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A206558.P7720501997173279924

/-! ## A206558.P1841847820231135179

`Δ[A024792(A028310(n))]`
-/

namespace A206558.P1841847820231135179
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024792 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A206558.P1841847820231135179

/-! ## A206558.P11792284557184414190

`Δ[A024792(A065033(2*n))]`
-/

namespace A206558.P11792284557184414190
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024792 (A065033 (2 * n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A206558.P11792284557184414190

/-! ## A206558.P5204621930518890407

`Δ[A024792(A123108(2*n))]`
-/

namespace A206558.P5204621930518890407
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024792 (A123108 (2 * n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A206558.P5204621930518890407

/-! ## A206558.P3374008067392969792

`Δ[A024792(A000007(n)+n)]`
-/

namespace A206558.P3374008067392969792
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024792 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A206558.P3374008067392969792

/-! ## A206558.P17933718311325506361

`A024792(n+1)-A024792(A028310(n))`
-/

namespace A206558.P17933718311325506361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024792 (n + 1) - A024792 (A028310 n).toNat

end

end A206558.P17933718311325506361

/-!
# A206559: Number of 9's in the last section of the set of partitions of n.

The programs for A206559, there is no canonical definition to state claims against.
-/

/-! ## A206559.P455927303661020997

`Δ[A024793(n^floor(atan(n)))]`
-/

namespace A206559.P455927303661020997
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024793 (SequenceMachineLib.roundAway ((n : ℚ) ^ (⌊Real.arctan (n : ℝ)⌋ : ℤ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A206559.P455927303661020997

/-! ## A206559.P17027772810219744647

`Δ[A024793(A028310(n))]`
-/

namespace A206559.P17027772810219744647
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024793 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A206559.P17027772810219744647

/-! ## A206559.P18420234748566643256

`Δ[A024793(abs(A274922(n)))]`
-/

namespace A206559.P18420234748566643256
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024793 |A274922 n|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A206559.P18420234748566643256

/-! ## A206559.P13581661658492324458

`Δ[A024793(A065033(2*n))]`
-/

namespace A206559.P13581661658492324458
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024793 (A065033 (2 * n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A206559.P13581661658492324458

/-! ## A206559.P10005889750934044390

`Δ[A024793(A123108(2*n))]`
-/

namespace A206559.P10005889750934044390
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024793 (A123108 (2 * n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A206559.P10005889750934044390

/-! ## A206559.P6089579576757302391

`Δ[A024793(A004277(n)-n)]`
-/

namespace A206559.P6089579576757302391
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024793 (A004277 n - (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A206559.P6089579576757302391

/-! ## A206559.P10835312339072508690

`Δ[A024793(A274922(2*n)-n)]`
-/

namespace A206559.P10835312339072508690
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024793 (A274922 (2 * n) - (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A206559.P10835312339072508690

/-! ## A206559.P1126224110082869137

`Δ[A024793(or(n, A322586(n+1)))]`
-/

namespace A206559.P1126224110082869137
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024793 (Int.lor (n : ℤ) (A322586 (n + 1))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A206559.P1126224110082869137

/-! ## A206559.P3822294754101028386

`Δ[A024793(A322586(2*n+1)+n)]`
-/

namespace A206559.P3822294754101028386
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024793 (A322586 (2 * n + 1) + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A206559.P3822294754101028386

/-! ## A206559.P16442277440813903956

`A024793(n+1)-A024793(n^floor(atan(n)))`
-/

namespace A206559.P16442277440813903956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024793 (n + 1) - A024793 (SequenceMachineLib.roundAway ((n : ℚ) ^ (⌊Real.arctan (n : ℝ)⌋ : ℤ))).toNat

end

end A206559.P16442277440813903956

/-! ## A206559.P18396134222601418919

`Δ[A024793(A004525(A004277(n)))]`
-/

namespace A206559.P18396134222601418919
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024793 (A004525 (A004277 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A206559.P18396134222601418919

/-! ## A206559.P17972955780672266628

`Δ[A024793(A008619(A004273(n)))]`
-/

namespace A206559.P17972955780672266628
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024793 (A008619 (A004273 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A206559.P17972955780672266628

/-! ## A206559.P1087715305875732954

`A024793(n+1)-A024793(A028310(n))`
-/

namespace A206559.P1087715305875732954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024793 (n + 1) - A024793 (A028310 n).toNat

end

end A206559.P1087715305875732954

/-! ## A206559.P4409690385527232730

`A024793(n+1)-A024793(abs(A274922(n)))`
-/

namespace A206559.P4409690385527232730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024793 (n + 1) - A024793 |A274922 n|.toNat

end

end A206559.P4409690385527232730

/-! ## A206559.P15768854511159939682

`A024793(n+1)-A024793(A065033(2*n))`
-/

namespace A206559.P15768854511159939682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024793 (n + 1) - A024793 (A065033 (2 * n)).toNat

end

end A206559.P15768854511159939682

/-! ## A206559.P8686001051133464089

`A024793(n+1)-A024793(A004277(n)-n)`
-/

namespace A206559.P8686001051133464089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024793 (n + 1) - A024793 (A004277 n - (n : ℤ)).toNat

end

end A206559.P8686001051133464089

/-! ## A206559.P13685588008186719687

`A024793(n+1)-A024793(or(n, A322586(n+1)))`
-/

namespace A206559.P13685588008186719687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024793 (n + 1) - A024793 (Int.lor (n : ℤ) (A322586 (n + 1))).toNat

end

end A206559.P13685588008186719687

/-! ## A206559.P15714911749260545754

`A024793(n+1)-A024793(A233583(n+1))`
-/

namespace A206559.P15714911749260545754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024793 (n + 1) - A024793 (A233583 (n + 1)).toNat

end

end A206559.P15714911749260545754

/-! ## A206559.P1999100362872575699

`Δ[A024793(A233583(n+1))]`
-/

namespace A206559.P1999100362872575699
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024793 (A233583 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A206559.P1999100362872575699

/-! ## A206559.P10537203480075273419

`Δ[A024793(A000267(A002620(n)))]`
-/

namespace A206559.P10537203480075273419
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024793 (A000267 (A002620 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A206559.P10537203480075273419

/-!
# A206560: Number of 10's in the last section of the set of partitions of n.

The programs for A206560, there is no canonical definition to state claims against.
-/

/-! ## A206560.P11225757296003667951

`Δ[A024794(floor(acot(n)+n))]`
-/

namespace A206560.P11225757296003667951
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024794 ⌊SequenceMachineLib.acot (n : ℝ) + (n : ℝ)⌋.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A206560.P11225757296003667951

/-! ## A206560.P8298812497284208710

`Δ[A024794(abs(1-n)+1)]`
-/

namespace A206560.P8298812497284208710
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024794 (|1 - (n : ℤ)| + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A206560.P8298812497284208710

/-! ## A206560.P1115802746581841601

`A024794(n+1)-A024794(abs(1-n)+1)`
-/

namespace A206560.P1115802746581841601
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024794 (n + 1) - A024794 (|1 - (n : ℤ)| + 1).toNat

end

end A206560.P1115802746581841601

/-! ## A206560.P8711405803501148818

`A097448(A024794(n+1))-A326589(n)`
-/

namespace A206560.P8711405803501148818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097448 (A024794 (n + 1)).toNat - A326589 n

end

end A206560.P8711405803501148818

/-!
# A206561: Triangle read by rows: T(n,k) = total sum of parts >= k in all partitions of n.

The programs for A206561, there is no canonical definition to state claims against.
-/

/-! ## A206561.P844752321798684851

`A206562(n+1)+T(n-1,k)` with `a(0)=1`
-/

namespace A206561.P844752321798684851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A206562 (n + 1) + SequenceMachineLib.triUp a n

end

end A206561.P844752321798684851

/-!
# A206563: Triangle read by rows: T(n,k) = number of odd/even parts >= k in all partitions of n, if k is odd/even.

The programs for A206563, there is no canonical definition to state claims against.
-/

/-! ## A206563.P2427357843933640149

`A207032(n+1)+T(n-1,k)` with `a(0)=1`
-/

namespace A206563.P2427357843933640149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A207032 (n + 1) + SequenceMachineLib.triUp a n

end

end A206563.P2427357843933640149

/-! ## A206563.P7255062788684968771

`A191228(A201922(n+1))+A066633(n+1)`
-/

namespace A206563.P7255062788684968771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191228 (A201922 (n + 1)).toNat + A066633 (n + 1)

end

end A206563.P7255062788684968771

/-!
# A206564: Fibonacci sequence beginning 14, 13.

The programs for A206564, the canonical program `A206564.P9535093305750716082` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A206564 has offset 1).

The definition of A206564 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A206564.anchor : A206564 1 = 14 ∧ A206564 2 = 13 ∧ ∀ n, 1 ≤ n → A206564 (n + 2) = A206564 (n + 1) + A206564 n` in `Proof.A206.A206564`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A206564.P5442706267776423481

`ogf((14-x)/(1-x-x^2))`
-/

namespace A206564.P5442706267776423481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [14, -1] [1, -1, -1] n

end

end A206564.P5442706267776423481

namespace A206564

/-- `ogf((14-x)/(1-x-x^2))` -/
def P5442706267776423481.Spec : Prop :=
  ∀ n, P5442706267776423481.a n = A206564 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P5442706267776423481.correct : P5442706267776423481.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A206564, Nat.add_sub_cancel, A206564.P5442706267776423481.a, A206564.P9535093305750716082.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A206564

/-! ## A206564.P9535093305750716082

`a(n-1)+a(n-2)` with `a(0)=14, a(1)=13`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A206564

/-- `a(n-1)+a(n-2)` -/
def P9535093305750716082.Spec : Prop :=
  ∀ n, (P9535093305750716082.a n : ℤ) = A206564 (n + 1)

theorem P9535093305750716082.correct : P9535093305750716082.Spec := by
  intro n
  simp only [A206564, Nat.add_sub_cancel]

end A206564

/-! ## A206564.P12235752788555347926

`14*A000045(n+1)-A000045(n)`
-/

namespace A206564.P12235752788555347926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  14 * A000045 (n + 1) - A000045 n

end

end A206564.P12235752788555347926

namespace A206564

/-- `14*A000045(n+1)-A000045(n)` -/
def P12235752788555347926.Spec : Prop :=
  ∀ n, P12235752788555347926.a n = A206564 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12235752788555347926.correct : P12235752788555347926.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206564] [A206564.P12235752788555347926.a, A206564.P9535093305750716082.a] [A000045, A000045.P11838749114346432762.a]

end A206564

/-! ## A206564.P12833802867094842970

`abs(Δ[a(n-2)-a(n-1)])` with `a(0)=15, a(1)=1`
-/

namespace A206564.P12833802867094842970
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [15, 1] fun n f1 =>
  f1 (n - 2) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A206564.P12833802867094842970

namespace A206564

/-- `abs(Δ[a(n-2)-a(n-1)])` -/
def P12833802867094842970.Spec : Prop :=
  ∀ n, P12833802867094842970.a n = A206564 (n + 1)

end A206564

/-! ## A206564.P11124992074378936179

`a(n-1)-ceil(-a(n-2))` with `a(0)=14, a(1)=13`

`ceil` is left out, it is the identity on integers.
-/

namespace A206564.P11124992074378936179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [14, 13] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A206564.P11124992074378936179

namespace A206564

/-- `a(n-1)-ceil(-a(n-2))` -/
def P11124992074378936179.Spec : Prop :=
  ∀ n, P11124992074378936179.a n = A206564 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P11124992074378936179.correct : P11124992074378936179.Spec := by
  sequence_tactic Tactics.keepers_merged [A206564] [A206564.P11124992074378936179.a, A206564.P9535093305750716082.a] []

end A206564

/-! ## A206564.P12560176767941854720

`a(n-1)-(char[1]-a(n-2))` with `a(0)=14, a(1)=13`
-/

namespace A206564.P12560176767941854720
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [14, 13] fun n a =>
  a (n - 1) - (((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) - a (n - 2))

end

end A206564.P12560176767941854720

namespace A206564

/-- `a(n-1)-(char[1]-a(n-2))` -/
def P12560176767941854720.Spec : Prop :=
  ∀ n, P12560176767941854720.a n = A206564 (n + 1)

end A206564

/-! ## A206564.P2894015100471149726

`A022346(n+1)+A000032(n)`
-/

namespace A206564.P2894015100471149726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022346 (n + 1) + A000032 n

end

end A206564.P2894015100471149726

namespace A206564

/-- `A022346(n+1)+A000032(n)` -/
def P2894015100471149726.Spec : Prop :=
  ∀ n, P2894015100471149726.a n = A206564 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2894015100471149726.correct : P2894015100471149726.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206564] [A206564.P2894015100471149726.a, A206564.P9535093305750716082.a] [A000032, A000032.P8352177345629330861.a, A022346, A022346.P3506680417996539901.a, A000045, A000045.P11838749114346432762.a]

end A206564

/-! ## A206564.P14703907952804646513

`A022345(n+1)+A013655(n)`
-/

namespace A206564.P14703907952804646513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022345 (n + 1) + A013655 n

end

end A206564.P14703907952804646513

namespace A206564

/-- `A022345(n+1)+A013655(n)` -/
def P14703907952804646513.Spec : Prop :=
  ∀ n, P14703907952804646513.a n = A206564 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14703907952804646513.correct : P14703907952804646513.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206564] [A206564.P14703907952804646513.a, A206564.P9535093305750716082.a] [A013655, A013655.P8111097168935384148.a, A022345, A022345.P11331629753888677578.a, A000045, A000045.P11838749114346432762.a]

end A206564

/-! ## A206564.P3712106462923817335

`A118658(n)+A022102(n+1)`
-/

namespace A206564.P3712106462923817335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118658 n + A022102 (n + 1)

end

end A206564.P3712106462923817335

namespace A206564

/-- `A118658(n)+A022102(n+1)` -/
def P3712106462923817335.Spec : Prop :=
  ∀ n, P3712106462923817335.a n = A206564 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3712106462923817335.correct : P3712106462923817335.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206564] [A206564.P3712106462923817335.a, A206564.P9535093305750716082.a] [A022102, A022102.P13140924519174479458.a, A118658, A118658.P8652943087803871292.a]

end A206564

/-! ## A206564.P16723775735384539468

`A152163(n)+A022103(n+1)`
-/

namespace A206564.P16723775735384539468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152163 n + A022103 (n + 1)

end

end A206564.P16723775735384539468

namespace A206564

/-- `A152163(n)+A022103(n+1)` -/
def P16723775735384539468.Spec : Prop :=
  ∀ n, P16723775735384539468.a n = A206564 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16723775735384539468.correct : P16723775735384539468.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206564] [A206564.P16723775735384539468.a, A206564.P9535093305750716082.a] [A022103, A022103.P11139306393898818098.a, A152163, A152163.P15912959983015136417.a]

end A206564

/-! ## A206564.P380985094493393435

`A206609(n+1)+A000285(n)`
-/

namespace A206564.P380985094493393435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206609 (n + 1) + A000285 n

end

end A206564.P380985094493393435

namespace A206564

/-- `A206609(n+1)+A000285(n)` -/
def P380985094493393435.Spec : Prop :=
  ∀ n, P380985094493393435.a n = A206564 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P380985094493393435.correct : P380985094493393435.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206564] [A206564.P380985094493393435.a, A206564.P9535093305750716082.a] [A000285, A000285.P4375140302630972773.a, A206609, A206609.P9568327497703040843.a]

end A206564

/-! ## A206564.P1938843253913100447

`A184959(n)+A022087(n+1)`
-/

namespace A206564.P1938843253913100447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184959 n + A022087 (n + 1)

end

end A206564.P1938843253913100447

namespace A206564

/-- `A184959(n)+A022087(n+1)` -/
def P1938843253913100447.Spec : Prop :=
  ∀ n, P1938843253913100447.a n = A206564 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1938843253913100447.correct : P1938843253913100447.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206564] [A206564.P1938843253913100447.a, A206564.P9535093305750716082.a] [A022087, A022087.P15759272974687768527.a, A184959, A184959.P7984108584746166401.a, A000045, A000045.P11838749114346432762.a]

end A206564

/-! ## A206564.P7636684225564675858

`A206420(n+1)+A020701(n)`
-/

namespace A206564.P7636684225564675858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206420 (n + 1) + A020701 n

end

end A206564.P7636684225564675858

namespace A206564

/-- `A206420(n+1)+A020701(n)` -/
def P7636684225564675858.Spec : Prop :=
  ∀ n, P7636684225564675858.a n = A206564 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7636684225564675858.correct : P7636684225564675858.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206564] [A206564.P7636684225564675858.a, A206564.P9535093305750716082.a] [A020701, A020701.P3023773977330208485.a, A206420, A206420.P3550530061030299848.a]

end A206564

/-! ## A206564.P16669206292687220038

`A206423(n+1)+A022112(n)`
-/

namespace A206564.P16669206292687220038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206423 (n + 1) + A022112 n

end

end A206564.P16669206292687220038

namespace A206564

/-- `A206423(n+1)+A022112(n)` -/
def P16669206292687220038.Spec : Prop :=
  ∀ n, P16669206292687220038.a n = A206564 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16669206292687220038.correct : P16669206292687220038.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206564] [A206564.P16669206292687220038.a, A206564.P9535093305750716082.a] [A022112, A022112.P1023022218861032666.a, A206423, A206423.P167268090402775244.a]

end A206564

/-! ## A206564.P4241302293526734025

`A206610(n+1)+A022095(n)`
-/

namespace A206564.P4241302293526734025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206610 (n + 1) + A022095 n

end

end A206564.P4241302293526734025

namespace A206564

/-- `A206610(n+1)+A022095(n)` -/
def P4241302293526734025.Spec : Prop :=
  ∀ n, P4241302293526734025.a n = A206564 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4241302293526734025.correct : P4241302293526734025.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206564] [A206564.P4241302293526734025.a, A206564.P9535093305750716082.a] [A022095, A022095.P17672997871501638119.a, A206610, A206610.P16858076307894253414.a]

end A206564

/-! ## A206564.P17690987686366080220

`A206611(n+1)+A022096(n)`
-/

namespace A206564.P17690987686366080220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206611 (n + 1) + A022096 n

end

end A206564.P17690987686366080220

namespace A206564

/-- `A206611(n+1)+A022096(n)` -/
def P17690987686366080220.Spec : Prop :=
  ∀ n, P17690987686366080220.a n = A206564 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17690987686366080220.correct : P17690987686366080220.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206564] [A206564.P17690987686366080220.a, A206564.P9535093305750716082.a] [A022096, A022096.P12625714347536251379.a, A206611, A206611.P15323059358089091524.a]

end A206564

/-! ## A206564.P8872415800595019493

`A206612(n+1)+A022097(n)`
-/

namespace A206564.P8872415800595019493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206612 (n + 1) + A022097 n

end

end A206564.P8872415800595019493

namespace A206564

/-- `A206612(n+1)+A022097(n)` -/
def P8872415800595019493.Spec : Prop :=
  ∀ n, P8872415800595019493.a n = A206564 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8872415800595019493.correct : P8872415800595019493.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206564] [A206564.P8872415800595019493.a, A206564.P9535093305750716082.a] [A022097, A022097.P3484395744453812616.a, A206612, A206612.P2282506863032743482.a]

end A206564

/-! ## A206564.P3626950502874935144

`A206641(n+1)+A022087(n)`
-/

namespace A206564.P3626950502874935144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206641 (n + 1) + A022087 n

end

end A206564.P3626950502874935144

namespace A206564

/-- `A206641(n+1)+A022087(n)` -/
def P3626950502874935144.Spec : Prop :=
  ∀ n, P3626950502874935144.a n = A206564 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3626950502874935144.correct : P3626950502874935144.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206564] [A206564.P3626950502874935144.a, A206564.P9535093305750716082.a] [A022087, A022087.P15759272974687768527.a, A206641, A206641.P14558521030104861216.a, A000045, A000045.P11838749114346432762.a]

end A206564

/-! ## A206564.P9598110319485353550

`A212804(n)+A022347(n+1)`
-/

namespace A206564.P9598110319485353550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 n + A022347 (n + 1)

end

end A206564.P9598110319485353550

namespace A206564

/-- `A212804(n)+A022347(n+1)` -/
def P9598110319485353550.Spec : Prop :=
  ∀ n, P9598110319485353550.a n = A206564 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9598110319485353550.correct : P9598110319485353550.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206564] [A206564.P9598110319485353550.a, A206564.P9535093305750716082.a] [A022347, A022347.P1041826028407669146.a, A212804, A212804.P11720252403142705008.a, A000045, A000045.P11838749114346432762.a]

end A206564

/-! ## A206564.P4974233063281214066

`A190996(n)+A078642(n+1)`
-/

namespace A206564.P4974233063281214066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190996 n + A078642 (n + 1)

end

end A206564.P4974233063281214066

namespace A206564

/-- `A190996(n)+A078642(n+1)` -/
def P4974233063281214066.Spec : Prop :=
  ∀ n, P4974233063281214066.a n = A206564 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4974233063281214066.correct : P4974233063281214066.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206564] [A206564.P4974233063281214066.a, A206564.P9535093305750716082.a] [A078642, A078642.P10542729900721948604.a, A190996, A190996.P13109645690583072028.a, A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A206564

/-!
# A206565: Expansion of 1/(1 - 37*x + x^2).

The programs for A206565, the canonical program `A206565.P15597588247801171732` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A206565 has offset 0).

The definition of A206565 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-37x+x^2))` (program `A206565.P15597588247801171732`, by `A206565.P15597588247801171732.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A206565.P15597588247801171732

`ogf(1/(1-37x+x^2))`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A206565

/-- `ogf(1/(1-37x+x^2))` -/
def P15597588247801171732.Spec : Prop :=
  ∀ n, P15597588247801171732.a n = A206565 n

theorem P15597588247801171732.correct : P15597588247801171732.Spec := by
  intro n
  simp only [A206565]

end A206565

/-! ## A206565.P8486145038807053244

`37*a(n-1)-a(n-2)` with `a(0)=1, a(1)=37`
-/

namespace A206565.P8486145038807053244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 37] fun n a =>
  37 * a (n - 1) - a (n - 2)

end

end A206565.P8486145038807053244

namespace A206565

/-- `37*a(n-1)-a(n-2)` -/
def P8486145038807053244.Spec : Prop :=
  ∀ n, P8486145038807053244.a n = A206565 n

/-- Found by the tactic `generating_function`. -/
theorem P8486145038807053244.correct : P8486145038807053244.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A206565, Nat.add_sub_cancel, A206565.P8486145038807053244.a, A206565.P15597588247801171732.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A206565

/-! ## A206565.P4211422158069514225

`∑{#}[n, A101950(C(n+1, 2)+#)*36^#]`
-/

namespace A206565.P4211422158069514225
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A101950 (Nat.choose (n + 1) 2 + k) * (36 ^ k : ℤ)

end

end A206565.P4211422158069514225

namespace A206565

/-- `∑{#}[n, A101950(C(n+1, 2)+#)*36^#]` -/
def P4211422158069514225.Spec : Prop :=
  ∀ n, P4211422158069514225.a n = A206565 n

end A206565

/-! ## A206565.P11544336231780530493

`∑{#}[n, A049310(C(n+1, 2)+#)*37^#]`
-/

namespace A206565.P11544336231780530493
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A049310 (Nat.choose (n + 1) 2 + k) * (37 ^ k : ℤ)

end

end A206565.P11544336231780530493

namespace A206565

/-- `∑{#}[n, A049310(C(n+1, 2)+#)*37^#]` -/
def P11544336231780530493.Spec : Prop :=
  ∀ n, P11544336231780530493.a n = A206565 n

end A206565

/-! ## A206565.P7513017034186346188

`(a(n-1)²-1)/a(n-2)` with `a(0)=1, a(1)=37`
-/

namespace A206565.P7513017034186346188
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 37] fun n a =>
  (a (n - 1) ^ 2 - 1) / a (n - 2)

end

end A206565.P7513017034186346188

namespace A206565

/-- `(a(n-1)²-1)/a(n-2)` -/
def P7513017034186346188.Spec : Prop :=
  ∀ n, P7513017034186346188.a n = (A206565 n : ℚ)

end A206565

/-!
# A206566: Triangular array: T(i,j) = number of terms common to the binary expansions of i+1 and j, for j=1,2,3,...,i; i=1,2,3,...

The programs for A206566, there is no canonical definition to state claims against.
-/

/-! ## A206566.P18440308626316859219

`A000120(and(1-C(∑[char[∑[n]]], 2)+n, comp[∑[n]]-n))`
-/

namespace A206566.P18440308626316859219
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f5 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (Int.land (1 - (Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j) 2 : ℤ) + (n : ℤ)) ((SequenceMachineLib.nth (fun x => ∀ j, f4 j ≠ x) n : ℤ) - (n : ℤ))).toNat

end

end A206566.P18440308626316859219

/-! ## A206566.P18003204875531695588

`A086342(and(A003057(n+2), A193738(n)))`
-/

namespace A206566.P18003204875531695588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086342 (Int.land (A003057 (n + 2)) (A193738 n)).toNat

end

end A206566.P18003204875531695588

/-! ## A206566.P15891303931746729015

`A274036(and(A003057(n+2), A193738(n)))`
-/

namespace A206566.P15891303931746729015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274036 (Int.land (A003057 (n + 2)) (A193738 n)).toNat

end

end A206566.P15891303931746729015

/-!
# A206567: S(m,n) = (number of nonzero terms common to the base 3 expansions of m and n), a symmetric matrix read by antidiagonals.

The programs for A206567, there is no canonical definition to state claims against.
-/

/-! ## A206567.P14138955075299148983

`A328003(A280544(n))%2`
-/

namespace A206567.P14138955075299148983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A328003 (A280544 n).toNat) 2

end

end A206567.P14138955075299148983

/-! ## A206567.P10059537033734110011

`A056558(A129600(n))^n²`
-/

namespace A206567.P10059537033734110011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056558 (A129600 n).toNat ^ n ^ 2

end

end A206567.P10059537033734110011

/-! ## A206567.P4010170714840692925

`A287234(A188910(n+1)/2)`
-/

namespace A206567.P4010170714840692925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287234 (SequenceMachineLib.roundAway ((A188910 (n + 1) : ℚ) / 2)).toNat

end

end A206567.P4010170714840692925

/-! ## A206567.P5963569627241136572

`A341753(A219570(n))`
-/

namespace A206567.P5963569627241136572
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341753 (A219570 n).toNat

end

end A206567.P5963569627241136572

/-!
# A206568: Expand 1/(8 - 8 x + 3 x^3 - 2 x^4) in powers of x, then multiply coefficient of x^n by 8^(1 + floor(n/3)) to get integers.

The programs for A206568, the canonical program `A206568.P16532120568983447400` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A206568 has offset 0).

The definition of A206568 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A206568.P16532120568983447400

`ogf((1+x+x^2+6x^3+5x^4+4x^5+9x^6+6x^7+4x^8)/(1+x^3-21x^6-69x^9-64x^12))`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A206568

/-- `ogf((1+x+x^2+6x^3+5x^4+4x^5+9x^6+6x^7+4x^8)/(1+x^3-21x^6-69x^9-64x^12))` -/
def P16532120568983447400.Spec : Prop :=
  ∀ n, P16532120568983447400.a n = A206568 n

theorem P16532120568983447400.correct : P16532120568983447400.Spec := by
  intro n
  simp only [A206568]

end A206568

/-!
# A206569: Number of n X n 0..3 arrays avoiding the pattern z-1 z-1 z in any row, column or nw-to-se diagonal.

The programs for A206569, there is no canonical definition to state claims against.
-/

/-! ## A206569.P9263480319546750896

`A206577(∑[4*n]+1)`
-/

namespace A206569.P9263480319546750896
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206577 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A206569.P9263480319546750896

/-!
# A206570: Number of n X 1 0..3 arrays avoiding the pattern z-1 z-1 z in any row, column or nw-to-se diagonal.

The programs for A206570, the canonical program `A206570.P10741307235797301965` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A206570 has offset 1).

The definition of A206570 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 172 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A206570.P10741307235797301965

`ogf((4-3x^2+2x^4-x^6)/(1-4x+3x^3-2x^5+x^7))`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A206570

/-- `ogf((4-3x^2+2x^4-x^6)/(1-4x+3x^3-2x^5+x^7))` -/
def P10741307235797301965.Spec : Prop :=
  ∀ n, P10741307235797301965.a n = A206570 (n + 1)

theorem P10741307235797301965.correct : P10741307235797301965.Spec := by
  intro n
  simp only [A206570, Nat.add_sub_cancel]

end A206570

/-! ## A206570.P18341270073636070339

`sqrt(A206571(n+1))`
-/

namespace A206570.P18341270073636070339
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A206571 (n + 1) : ℝ)

end

end A206570.P18341270073636070339

namespace A206570

/-- `sqrt(A206571(n+1))` -/
def P18341270073636070339.Spec : Prop :=
  ∀ n, P18341270073636070339.a n = (A206570 (n + 1) : ℝ)

end A206570

/-! ## A206570.P11662234211216068457

`A207057(∑[n]+1)`
-/

namespace A206570.P11662234211216068457
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207057 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A206570.P11662234211216068457

namespace A206570

/-- `A207057(∑[n]+1)` -/
def P11662234211216068457.Spec : Prop :=
  ∀ n, P11662234211216068457.a n = A206570 (n + 1)

end A206570

/-! ## A206570.P4758113573507488108

`record[A010054(n)*A207057(n+1)]`
-/

namespace A206570.P4758113573507488108
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A207057 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A206570.P4758113573507488108

namespace A206570

/-- `record[A010054(n)*A207057(n+1)]` -/
def P4758113573507488108.Spec : Prop :=
  ∀ n, P4758113573507488108.a n = A206570 (n + 1)

end A206570

/-! ## A206570.P15163487100495341655

`A206577(∑[n]+1)`
-/

namespace A206570.P15163487100495341655
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206577 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A206570.P15163487100495341655

namespace A206570

/-- `A206577(∑[n]+1)` -/
def P15163487100495341655.Spec : Prop :=
  ∀ n, P15163487100495341655.a n = A206570 (n + 1)

end A206570

/-!
# A206571: Number of nX2 0..3 arrays avoiding the pattern z-1 z-1 z in any row, column or nw-to-se diagonal.

The programs for A206571, there is no canonical definition to state claims against.
-/

/-! ## A206571.P13388390867564411955

`A206570(1+n)²`
-/

namespace A206571.P13388390867564411955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206570 (1 + n) ^ 2

end

end A206571.P13388390867564411955

/-! ## A206571.P5307277533884089481

`A206570(n+1)^2`
-/

namespace A206571.P5307277533884089481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206570 (n + 1) ^ 2

end

end A206571.P5307277533884089481

/-! ## A206571.P1841997284582313196

`A206570(n+1)*A206570(A000027(n+1))`
-/

namespace A206571.P1841997284582313196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206570 (n + 1) * A206570 (A000027 (n + 1)).toNat

end

end A206571.P1841997284582313196

/-! ## A206571.P7398732178690276686

`A207057(∑[n]+1)²`
-/

namespace A206571.P7398732178690276686
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207057 (∑ j ∈ Finset.range (n + 1), f1 j + 1) ^ 2

end

end A206571.P7398732178690276686

/-! ## A206571.P13542080633489154364

`A206577(∑[n]+1)²`
-/

namespace A206571.P13542080633489154364
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206577 (∑ j ∈ Finset.range (n + 1), f1 j + 1) ^ 2

end

end A206571.P13542080633489154364

/-!
# A206572: Number of nX3 0..3 arrays avoiding the pattern z-1 z-1 z in any row, column or nw-to-se diagonal.

The programs for A206572, there is no canonical definition to state claims against.
-/

/-! ## A206572.P16443029035429374311

`A206577(∑[n+2]+4)`
-/

namespace A206572.P16443029035429374311
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206577 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A206572.P16443029035429374311

/-!
# A206573: Number of nX4 0..3 arrays avoiding the pattern z-1 z-1 z in any row, column or nw-to-se diagonal.

The programs for A206573, there is no canonical definition to state claims against.
-/

/-! ## A206573.P17964046727032304463

`A206577(A141214(n)+7)`
-/

namespace A206573.P17964046727032304463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206577 (A141214 n + 7).toNat

end

end A206573.P17964046727032304463

/-! ## A206573.P5262024210954888392

`A206577(∑[n+4]+3)`
-/

namespace A206573.P5262024210954888392
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206577 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A206573.P5262024210954888392

/-!
# A206574: Number of nX5 0..3 arrays avoiding the pattern z-1 z-1 z in any row, column or nw-to-se diagonal.

The programs for A206574, there is no canonical definition to state claims against.
-/

/-! ## A206574.P9814906159220714340

`A206577(A374005(n+1))`
-/

namespace A206574.P9814906159220714340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206577 (A374005 (n + 1)).toNat

end

end A206574.P9814906159220714340

/-!
# A206575: Number of nX6 0..3 arrays avoiding the pattern z-1 z-1 z in any row, column or nw-to-se diagonal.

The programs for A206575, there is no canonical definition to state claims against.
-/

/-! ## A206575.P12474797419412298885

`A206577(A167499(n+4)+1)`
-/

namespace A206575.P12474797419412298885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206577 (A167499 (n + 4) + 1).toNat

end

end A206575.P12474797419412298885

/-! ## A206575.P5428023045314973160

`A206577(A052905(n+3))`
-/

namespace A206575.P5428023045314973160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206577 (A052905 (n + 3)).toNat

end

end A206575.P5428023045314973160

/-!
# A206577: T(n,k)=Number of nXk 0..3 arrays avoiding the pattern z-1 z-1 z in any row, column or nw-to-se diagonal.

The programs for A206577, there is no canonical definition to state claims against.
-/

/-! ## A206577.P2889315744844516795

`A206967(n+1)-A020987(A110148(n+1))`
-/

namespace A206577.P2889315744844516795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206967 (n + 1) - A020987 (A110148 (n + 1)).toNat

end

end A206577.P2889315744844516795

/-! ## A206577.P7391654078678759224

`A206967(n+1)-A010054(A207050(n+1))`
-/

namespace A206577.P7391654078678759224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206967 (n + 1) - A010054 (A207050 (n + 1)).toNat

end

end A206577.P7391654078678759224

/-! ## A206577.P8591857183894246095

`A206967(n+1)-A101605(A000051(n))`
-/

namespace A206577.P8591857183894246095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206967 (n + 1) - A101605 (A000051 n).toNat

end

end A206577.P8591857183894246095

/-! ## A206577.P5671867796292514944

`A206967(n+1)-A206499(A000930(n))`
-/

namespace A206577.P5671867796292514944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206967 (n + 1) - A206499 (A000930 n).toNat

end

end A206577.P5671867796292514944

/-! ## A206577.P13113280196871776342

`A206967(n+1)-A025458(A001676(n+1))`
-/

namespace A206577.P13113280196871776342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206967 (n + 1) - A025458 (A001676 (n + 1)).toNat

end

end A206577.P13113280196871776342

/-!
# A206579: Numbers k such that the periodic part of the continued fraction of sqrt(k) has more ones than any smaller k.

The programs for A206579, there is no canonical definition to state claims against.
-/

/-! ## A206579.P4600737615858601286

`A206578(A206580(1+n))`
-/

namespace A206579.P4600737615858601286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206578 (A206580 (1 + n)).toNat

end

end A206579.P4600737615858601286

/-! ## A206579.P14432579841470047614

`A003056(A074664(n+1)*A306466(3*(n+1)))`
-/

namespace A206579.P14432579841470047614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (A074664 (n + 1) * A306466 (3 * (n + 1))).toNat

end

end A206579.P14432579841470047614

/-!
# A206581: Odd primes p such that p+1 is a prime times a power of two.

The programs for A206581, the canonical program `A206581.P6744461879614919973` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A206581 has offset 1).

The definition of A206581 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A206581.P6744461879614919973

`p?[A100368(n+1)-1]`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A206581

/-- `p?[A100368(n+1)-1]` -/
def P6744461879614919973.Spec : Prop :=
  ∀ n, P6744461879614919973.a n = A206581 (n + 1)

theorem P6744461879614919973.correct : P6744461879614919973.Spec := by
  intro n
  simp only [A206581, Nat.add_sub_cancel]

end A206581

/-! ## A206581.P12292289880056242971

`p?[n*A353671(n+1)]`
-/

namespace A206581.P12292289880056242971
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A353671 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A206581.P12292289880056242971

namespace A206581

/-- `p?[n*A353671(n+1)]` -/
def P12292289880056242971.Spec : Prop :=
  ∀ n, P12292289880056242971.a n = A206581 (n + 1)

end A206581

/-! ## A206581.P4880381610772612023

`p?[2*A038550(n+1)-1]`
-/

namespace A206581.P4880381610772612023
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A038550 (n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A206581.P4880381610772612023

namespace A206581

/-- `p?[2*A038550(n+1)-1]` -/
def P4880381610772612023.Spec : Prop :=
  ∀ n, P4880381610772612023.a n = A206581 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4880381610772612023.correct : P4880381610772612023.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206581] [A206581.P4880381610772612023.f1, A206581.P4880381610772612023.a, A206581.P6744461879614919973.f1, A206581.P6744461879614919973.a] [A038550, A038550.P2945403005886742259.f1, A038550.P2945403005886742259.f2, A038550.P2945403005886742259.a, A100368, A100368.P13264735113197873513.a, A087436, A087436.P13287701826401831056.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A007814, A007814.P13537437864234730737.a, A001511, A001511.P17146462531039486101.a]

end A206581

/-! ## A206581.P5090230953956240959

`record[A006530(A100368(n+1)-1)]`
-/

namespace A206581.P5090230953956240959
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A100368 (n + 1) - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A206581.P5090230953956240959

namespace A206581

/-- `record[A006530(A100368(n+1)-1)]` -/
def P5090230953956240959.Spec : Prop :=
  ∀ n, P5090230953956240959.a n = A206581 (n + 1)

end A206581

/-! ## A206581.P8766187248311280802

`∩[A063479(n+1), A192862(n+1)]`
-/

namespace A206581.P8766187248311280802
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063479 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192862 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A206581.P8766187248311280802

namespace A206581

/-- `∩[A063479(n+1), A192862(n+1)]` -/
def P8766187248311280802.Spec : Prop :=
  ∀ n, (P8766187248311280802.a n : ℤ) = A206581 (n + 1)

end A206581

/-! ## A206581.P395538987828077736

`∩[A138837(n+1), A192868(n+1)]`
-/

namespace A206581.P395538987828077736
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138837 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192868 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A206581.P395538987828077736

namespace A206581

/-- `∩[A138837(n+1), A192868(n+1)]` -/
def P395538987828077736.Spec : Prop :=
  ∀ n, (P395538987828077736.a n : ℤ) = A206581 (n + 1)

end A206581

/-! ## A206581.P13682427665111147264

`p?[n*(A340371(n+1)-A340375(n))]`
-/

namespace A206581.P13682427665111147264
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A340371 (n + 1) - A340375 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A206581.P13682427665111147264

namespace A206581

/-- `p?[n*(A340371(n+1)-A340375(n))]` -/
def P13682427665111147264.Spec : Prop :=
  ∀ n, P13682427665111147264.a n = A206581 (n + 1)

end A206581

/-! ## A206581.P17729251798138398241

`p?[A001222(A000265(n+1))*(2*n+1)]`
-/

namespace A206581.P17729251798138398241
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A000265 (n + 1)).toNat * (2 * n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A206581.P17729251798138398241

namespace A206581

/-- `p?[A001222(A000265(n+1))*(2*n+1)]` -/
def P17729251798138398241.Spec : Prop :=
  ∀ n, P17729251798138398241.a n = A206581 (n + 1)

end A206581

/-! ## A206581.P18414091751906936216

`∩[A063479(n+1), A192869(n+1)]`
-/

namespace A206581.P18414091751906936216
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063479 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192869 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A206581.P18414091751906936216

namespace A206581

/-- `∩[A063479(n+1), A192869(n+1)]` -/
def P18414091751906936216.Spec : Prop :=
  ∀ n, (P18414091751906936216.a n : ℤ) = A206581 (n + 1)

end A206581

/-! ## A206581.P5619300919117562353

`∩[A138837(n+1), A192869(n+1)]`
-/

namespace A206581.P5619300919117562353
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138837 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192869 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A206581.P5619300919117562353

namespace A206581

/-- `∩[A138837(n+1), A192869(n+1)]` -/
def P5619300919117562353.Spec : Prop :=
  ∀ n, (P5619300919117562353.a n : ℤ) = A206581 (n + 1)

end A206581

/-! ## A206581.P15122956629936188955

`p?[eq[5, A336156(n+1)]]`
-/

namespace A206581.P15122956629936188955
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336156 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A206581.P15122956629936188955

namespace A206581

/-- `p?[eq[5, A336156(n+1)]]` -/
def P15122956629936188955.Spec : Prop :=
  ∀ n, (P15122956629936188955.a n : ℤ) = A206581 (n + 1)

end A206581

/-! ## A206581.P6161535048020076766

`p?[lt[A000265(n+1)+1, A008472(n+1)]]`
-/

namespace A206581.P6161535048020076766
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (n + 1) + 1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008472 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < f3 j) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A206581.P6161535048020076766

namespace A206581

/-- `p?[lt[A000265(n+1)+1, A008472(n+1)]]` -/
def P6161535048020076766.Spec : Prop :=
  ∀ n, (P6161535048020076766.a n : ℤ) = A206581 (n + 1)

end A206581

/-! ## A206581.P5045900909759584804

`p?[A273401(n+1)]`
-/

namespace A206581.P5045900909759584804
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273401 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A206581.P5045900909759584804

namespace A206581

/-- `p?[A273401(n+1)]` -/
def P5045900909759584804.Spec : Prop :=
  ∀ n, P5045900909759584804.a n = A206581 (n + 1)

end A206581

/-! ## A206581.P18435188602164199034

`record[A006530(A273401(n+2))]`
-/

namespace A206581.P18435188602164199034
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A273401 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A206581.P18435188602164199034

namespace A206581

/-- `record[A006530(A273401(n+2))]` -/
def P18435188602164199034.Spec : Prop :=
  ∀ n, P18435188602164199034.a n = A206581 (n + 1)

end A206581

/-! ## A206581.P2248967441238871075

`filter[A273401(n+1), A010051(#)]`
-/

namespace A206581.P2248967441238871075
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273401 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A206581.P2248967441238871075

namespace A206581

/-- `filter[A273401(n+1), A010051(#)]` -/
def P2248967441238871075.Spec : Prop :=
  ∀ n, P2248967441238871075.a n = A206581 (n + 1)

end A206581

/-! ## A206581.P727936381239075762

`∩[A000040(n+1), A273401(n+1)]`
-/

namespace A206581.P727936381239075762
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273401 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A206581.P727936381239075762

namespace A206581

/-- `∩[A000040(n+1), A273401(n+1)]` -/
def P727936381239075762.Spec : Prop :=
  ∀ n, (P727936381239075762.a n : ℤ) = A206581 (n + 1)

end A206581

/-! ## A206581.P9727096355062512420

`∩[A045344(n+1), A273401(n+1)]`
-/

namespace A206581.P9727096355062512420
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273401 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A206581.P9727096355062512420

namespace A206581

/-- `∩[A045344(n+1), A273401(n+1)]` -/
def P9727096355062512420.Spec : Prop :=
  ∀ n, (P9727096355062512420.a n : ℤ) = A206581 (n + 1)

end A206581

/-! ## A206581.P3367807031725673663

`∩[A065091(n+1), A273401(n+1)]`
-/

namespace A206581.P3367807031725673663
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273401 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A206581.P3367807031725673663

namespace A206581

/-- `∩[A065091(n+1), A273401(n+1)]` -/
def P3367807031725673663.Spec : Prop :=
  ∀ n, (P3367807031725673663.a n : ℤ) = A206581 (n + 1)

end A206581

/-! ## A206581.P6525494861417075425

`∩[A066542(n+1), A273401(n+1)]`
-/

namespace A206581.P6525494861417075425
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066542 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273401 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A206581.P6525494861417075425

namespace A206581

/-- `∩[A066542(n+1), A273401(n+1)]` -/
def P6525494861417075425.Spec : Prop :=
  ∀ n, (P6525494861417075425.a n : ℤ) = A206581 (n + 1)

end A206581

/-! ## A206581.P12148514755096678020

`∩[A083249(n+1), A273401(n+1)]`
-/

namespace A206581.P12148514755096678020
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083249 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273401 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A206581.P12148514755096678020

namespace A206581

/-- `∩[A083249(n+1), A273401(n+1)]` -/
def P12148514755096678020.Spec : Prop :=
  ∀ n, (P12148514755096678020.a n : ℤ) = A206581 (n + 1)

end A206581

/-!
# A206584: The least number s having exactly n fours in the continued fraction of sqrt(s).

The programs for A206584, there is no canonical definition to state claims against.
-/

/-! ## A206584.P6477917066275508364

`A008619(A238122(n)*A324317(2*(n+2)))`
-/

namespace A206584.P6477917066275508364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A238122 n * A324317 (2 * (n + 2))).toNat

end

end A206584.P6477917066275508364

/-!
# A206586: Numbers k such that the periodic part of the continued fraction of sqrt(k) has positive even length.

The programs for A206586, there is no canonical definition to state claims against.
-/

/-! ## A206586.P2368938722807619112

`lt[0, A068717(n+1)]+1`
-/

namespace A206586.P2368938722807619112
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068717 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A206586.P2368938722807619112

/-! ## A206586.P12441941125699624740

`eq[1, A068717(1+n)]+1`
-/

namespace A206586.P12441941125699624740
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068717 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A206586.P12441941125699624740

/-! ## A206586.P8901081342989206347

`comp[∪[A003814(1+n), n²]]`
-/

namespace A206586.P8901081342989206347
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003814 (1 + n)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = x) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A206586.P8901081342989206347

/-! ## A206586.P10769988599216410864

`eq[1, A068717(A028310(n))]`
-/

namespace A206586.P10769988599216410864
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068717 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A206586.P10769988599216410864

/-! ## A206586.P7763936914995493411

`eq[2, A040001(A003285(n+1))]+1`
-/

namespace A206586.P7763936914995493411
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040001 (A003285 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A206586.P7763936914995493411

/-! ## A206586.P7221028074982722448

`eq[2, A020639(A097853(n+1))]+1`
-/

namespace A206586.P7221028074982722448
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A097853 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A206586.P7221028074982722448

/-! ## A206586.P13506144339921462505

`eq[2, A040001(A097853(n+1)²)]+1`
-/

namespace A206586.P13506144339921462505
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040001 (A097853 (n + 1) ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A206586.P13506144339921462505

/-! ## A206586.P12844994515011737966

`eq[6, A010123(A097853(n+1)²)]+1`
-/

namespace A206586.P12844994515011737966
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010123 (A097853 (n + 1) ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A206586.P12844994515011737966

/-! ## A206586.P143557241587231491

`eq[A065803(n+1), A068716(n+1)]+1`
-/

namespace A206586.P143557241587231491
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065803 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068716 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A206586.P143557241587231491

/-! ## A206586.P13471012865339835484

`lt[A002349(A028310(n)), A341862(n)]`
-/

namespace A206586.P13471012865339835484
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002349 (A028310 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341862 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A206586.P13471012865339835484

/-! ## A206586.P8231688395621343862

`eq[A000122(n), A068716(A065033(2*n))]`
-/

namespace A206586.P8231688395621343862
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000122 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068716 (A065033 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A206586.P8231688395621343862

/-! ## A206586.P17903777459128946514

`eq[A000122(n), A068716(A123108(2*n))]`
-/

namespace A206586.P17903777459128946514
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000122 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068716 (A123108 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A206586.P17903777459128946514

/-! ## A206586.P8807546895893524536

`eq[A000122(n), A068716(A000122(n)+n)]`
-/

namespace A206586.P8807546895893524536
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000122 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068716 (A000122 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A206586.P8807546895893524536

/-! ## A206586.P5969908396762986084

`lt[A068716(n+1), A325937(A067280(n+1))]+1`
-/

namespace A206586.P5969908396762986084
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068716 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325937 (A067280 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A206586.P5969908396762986084

/-! ## A206586.P2297346623117202864

`filter[A206587(n+1), A049240(#)]`
-/

namespace A206586.P2297346623117202864
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206587 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A049240 (f1 j).toNat = 1) n)

end

end A206586.P2297346623117202864

/-! ## A206586.P9733382939951290609

`filter[A206587(n+1), A267635(#)]`
-/

namespace A206586.P9733382939951290609
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206587 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267635 (f1 j).toNat = 1) n)

end

end A206586.P9733382939951290609

/-! ## A206586.P2923329305750706546

`∩[A000037(n+1), A206587(n+1)]`
-/

namespace A206586.P2923329305750706546
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000037 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206587 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A206586.P2923329305750706546

/-! ## A206586.P16905884902596142378

`eq[0, A000035(A097853(A233583(n+1)))]`
-/

namespace A206586.P16905884902596142378
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A097853 (A233583 (n + 1)).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A206586.P16905884902596142378

/-!
# A206587: Numbers k such that the periodic part of the continued fraction of sqrt(k) has even length.

The programs for A206587, there is no canonical definition to state claims against.
-/

/-! ## A206587.P10265064010564870658

`eq[0, A068716(1+n)]+1`
-/

namespace A206587.P10265064010564870658
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068716 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A206587.P10265064010564870658

/-! ## A206587.P9273398697036968487

`comp[A003814(1+n)-1]+1`
-/

namespace A206587.P9273398697036968487
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003814 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A206587.P9273398697036968487

/-! ## A206587.P8122408727914344145

`comp[A031396(2+n)-1]+1`
-/

namespace A206587.P8122408727914344145
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031396 (2 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A206587.P8122408727914344145

/-! ## A206587.P17613456213167816914

`lt[-A068717(n+1), 1]+1`
-/

namespace A206587.P17613456213167816914
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A068717 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A206587.P17613456213167816914

/-! ## A206587.P11310652304353386353

`∪[(n+1)², A206586(n+1)]`
-/

namespace A206587.P11310652304353386353
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206586 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A206587.P11310652304353386353

/-! ## A206587.P9779292184039033932

`eq[0, A003285(n+1)%2]+1`
-/

namespace A206587.P9779292184039033932
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A003285 (n + 1)) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A206587.P9779292184039033932

/-! ## A206587.P5396805877333901351

`eq[1, A067280(n+1)%2]+1`
-/

namespace A206587.P5396805877333901351
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A067280 (n + 1)) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A206587.P5396805877333901351

/-! ## A206587.P5109591201514128242

`A028310(comp[A031396(n+1)])`
-/

namespace A206587.P5109591201514128242
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031396 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A206587.P5109591201514128242

/-! ## A206587.P5209232511910727973

`comp[n*A068716(A028310(n))]`
-/

namespace A206587.P5209232511910727973
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A068716 (A028310 n).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A206587.P5209232511910727973

/-! ## A206587.P6714595502472832656

`record[A033999(A003285(n+1))+n]`
-/

namespace A206587.P6714595502472832656
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 (A003285 (n + 1)).toNat + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A206587.P6714595502472832656

/-! ## A206587.P10490092332904189038

`comp[A031396(n+1)%A014255(n)]`
-/

namespace A206587.P10490092332904189038
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A031396 (n + 1)) (A014255 n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A206587.P10490092332904189038

/-! ## A206587.P17361978750224202279

`∪[A206586(n+1), A046871(n+1)]`
-/

namespace A206587.P17361978750224202279
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206586 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046871 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A206587.P17361978750224202279

/-! ## A206587.P14797871411928416327

`eq[2, A059866(A003285(n+1)+2)]+1`
-/

namespace A206587.P14797871411928416327
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059866 (A003285 (n + 1) + 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A206587.P14797871411928416327

/-! ## A206587.P508688476342757851

`eq[A002349(n+1), A006703(n+1)]+1`
-/

namespace A206587.P508688476342757851
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002349 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006703 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A206587.P508688476342757851

/-! ## A206587.P13468283363648532277

`eq[A002350(n+1), A006702(n+1)]+1`
-/

namespace A206587.P13468283363648532277
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002350 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006702 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A206587.P13468283363648532277

/-! ## A206587.P1512591553488782863

`record[n+1-A068716(n+1)*A121576(n)]`
-/

namespace A206587.P1512591553488782863
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A068716 (n + 1) * A121576 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A206587.P1512591553488782863

/-! ## A206587.P6474057341916079637

`record[A317108(n+1)/A059866(A003285(n+1)+2)]`
-/

namespace A206587.P6474057341916079637
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A317108 (n + 1) : ℚ) / (A059866 (A003285 (n + 1) + 2).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A206587.P6474057341916079637

/-!
# A206588: Number of solutions k of prime(k)=prime(n) (mod n), where 1<=k<n.

The programs for A206588, there is no canonical definition to state claims against.
-/

/-! ## A206588.P14368293985078061254

`A101436(A329793(n+1)²)`
-/

namespace A206588.P14368293985078061254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101436 (A329793 (n + 1) ^ 2).toNat

end

end A206588.P14368293985078061254

/-! ## A206588.P11877645552227343735

`A075950(n)%A084558(A131816(n))`
-/

namespace A206588.P11877645552227343735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A075950 n) (A084558 (A131816 n).toNat)

end

end A206588.P11877645552227343735

/-! ## A206588.P13478258805533448809

`∑{p}[A225598(3*n+2), A225595(#)]`
-/

namespace A206588.P13478258805533448809
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225598 (3 * n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A225595 p

end

end A206588.P13478258805533448809

/-! ## A206588.P16383515182610691695

`A284203(∑[A064654(A137041(n+1))])`
-/

namespace A206588.P16383515182610691695
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064654 (A137041 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284203 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A206588.P16383515182610691695

/-! ## A206588.P1992736510761785442

`A007877(A196272(2*n)+A000769(n+1))`
-/

namespace A206588.P1992736510761785442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007877 (A196272 (2 * n) + A000769 (n + 1)).toNat

end

end A206588.P1992736510761785442

/-!
# A206589: Number of solutions (n,k) of p(k+1)=p(n+1) (mod n), where 1<=k<n.

The programs for A206589, there is no canonical definition to state claims against.
-/

/-! ## A206589.P8758898567686465443

`and(A144396(n+1), A277745(A294563(n)))`
-/

namespace A206589.P8758898567686465443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A144396 (n + 1)) (A277745 (A294563 n).toNat)

end

end A206589.P8758898567686465443

/-! ## A206589.P12219690286322250250

`A279497(n+1)-Δ[A279496(A279508(n))]`
-/

namespace A206589.P12219690286322250250
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279496 (A279508 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279497 (n + 1) - (f1 (n + 1) - f1 n)

end

end A206589.P12219690286322250250

/-! ## A206589.P15620450295845389035

`A043493(2*n+1)%A043534(A043523(2*n+5))`
-/

namespace A206589.P15620450295845389035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A043493 (2 * n + 1)) (A043534 (A043523 (2 * n + 5)).toNat)

end

end A206589.P15620450295845389035

/-! ## A206589.P17937312711918571976

`A342595(A284516(n+1)+1)`
-/

namespace A206589.P17937312711918571976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342595 (A284516 (n + 1) + 1).toNat

end

end A206589.P17937312711918571976

/-!
# A206590: Number of solutions (n,k) of k^3=n^3 (mod n), where 1<=k<n.

The programs for A206590, the canonical program `A206590.P3046185336414950720` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A206590 has offset 2).

The definition of A206590 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A206590.P3046185336414950720

`A000189(A057521(n+2))-1`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A206590

/-- `A000189(A057521(n+2))-1` -/
def P3046185336414950720.Spec : Prop :=
  ∀ n, P3046185336414950720.a n = A206590 (n + 2)

theorem P3046185336414950720.correct : P3046185336414950720.Spec := by
  intro n
  simp only [A206590, Nat.add_sub_cancel]

end A206590

/-! ## A206590.P2539334877660277206

`A000189(2+n)-1`
-/

namespace A206590.P2539334877660277206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000189 (2 + n) - 1

end

end A206590.P2539334877660277206

namespace A206590

/-- `A000189(2+n)-1` -/
def P2539334877660277206.Spec : Prop :=
  ∀ n, P2539334877660277206.a n = A206590 (n + 2)

end A206590

/-! ## A206590.P8477004196082860598

`floor(n/A019555(2+n))`
-/

namespace A206590.P8477004196082860598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / (A019555 (2 + n) : ℚ)⌋

end

end A206590.P8477004196082860598

namespace A206590

/-- `floor(n/A019555(2+n))` -/
def P8477004196082860598.Spec : Prop :=
  ∀ n, P8477004196082860598.a n = A206590 (n + 2)

end A206590

/-! ## A206590.P12967133437788140459

`(n+1)%A000189(n+2)`
-/

namespace A206590.P12967133437788140459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n + 1 : ℤ) (A000189 (n + 2))

end

end A206590.P12967133437788140459

namespace A206590

/-- `(n+1)%A000189(n+2)` -/
def P12967133437788140459.Spec : Prop :=
  ∀ n, P12967133437788140459.a n = A206590 (n + 2)

end A206590

/-! ## A206590.P4654067987350301716

`abs(∑[Δ[-(A000189(n+1)+n)]+1])`
-/

namespace A206590.P4654067987350301716
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(A000189 (n + 1) + (n : ℤ))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j|

end

end A206590.P4654067987350301716

namespace A206590

/-- `abs(∑[Δ[-(A000189(n+1)+n)]+1])` -/
def P4654067987350301716.Spec : Prop :=
  ∀ n, P4654067987350301716.a n = A206590 (n + 2)

end A206590

/-! ## A206590.P5538821859560770198

`∑[-Δ[-((n+1)/A019555(n+1))]]`
-/

namespace A206590.P5538821859560770198
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  -((n + 1 : ℚ) / (A019555 (n + 1) : ℚ))

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  -(f2 (n + 1) - f2 n)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206590.P5538821859560770198

namespace A206590

/-- `∑[-Δ[-((n+1)/A019555(n+1))]]` -/
def P5538821859560770198.Spec : Prop :=
  ∀ n, P5538821859560770198.a n = (A206590 (n + 2) : ℚ)

end A206590

/-! ## A206590.P15586500571203912483

`(A000010(n+2)-A390753(n+2))/A390753(n+2)`
-/

namespace A206590.P15586500571203912483
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000010 (n + 2) - A390753 (n + 2) : ℚ) / (A390753 (n + 2) : ℚ)

end

end A206590.P15586500571203912483

namespace A206590

/-- `(A000010(n+2)-A390753(n+2))/A390753(n+2)` -/
def P15586500571203912483.Spec : Prop :=
  ∀ n, P15586500571203912483.a n = (A206590 (n + 2) : ℚ)

end A206590

/-! ## A206590.P15297659309566046065

`(A001615(n+2)-A392167(n+2))/A392167(n+2)`
-/

namespace A206590.P15297659309566046065
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001615 (n + 2) - A392167 (n + 2) : ℚ) / (A392167 (n + 2) : ℚ)

end

end A206590.P15297659309566046065

namespace A206590

/-- `(A001615(n+2)-A392167(n+2))/A392167(n+2)` -/
def P15297659309566046065.Spec : Prop :=
  ∀ n, P15297659309566046065.a n = (A206590 (n + 2) : ℚ)

end A206590

/-! ## A206590.P1018049236471539469

`A057918(A000189(n+2)²)`
-/

namespace A206590.P1018049236471539469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057918 (A000189 (n + 2) ^ 2).toNat

end

end A206590.P1018049236471539469

namespace A206590

/-- `A057918(A000189(n+2)²)` -/
def P1018049236471539469.Spec : Prop :=
  ∀ n, P1018049236471539469.a n = A206590 (n + 2)

end A206590

/-! ## A206590.P4907489172433090333

`A004197(2*A000189(n+2)²)`
-/

namespace A206590.P4907489172433090333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004197 (2 * A000189 (n + 2) ^ 2).toNat

end

end A206590.P4907489172433090333

namespace A206590

/-- `A004197(2*A000189(n+2)²)` -/
def P4907489172433090333.Spec : Prop :=
  ∀ n, P4907489172433090333.a n = A206590 (n + 2)

end A206590

/-! ## A206590.P12553794211371673461

`A070139((2*A000189(n+2))²)`
-/

namespace A206590.P12553794211371673461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070139 ((2 * A000189 (n + 2)) ^ 2).toNat

end

end A206590.P12553794211371673461

namespace A206590

/-- `A070139((2*A000189(n+2))²)` -/
def P12553794211371673461.Spec : Prop :=
  ∀ n, P12553794211371673461.a n = A206590 (n + 2)

end A206590

/-! ## A206590.P1202312391684388875

`A019555(A003557(n+2)²)-1`
-/

namespace A206590.P1202312391684388875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019555 (A003557 (n + 2) ^ 2).toNat - 1

end

end A206590.P1202312391684388875

namespace A206590

/-- `A019555(A003557(n+2)²)-1` -/
def P1202312391684388875.Spec : Prop :=
  ∀ n, P1202312391684388875.a n = A206590 (n + 2)

end A206590

/-! ## A206590.P7415149002510835907

`A053150(A170826(n+2))-1`
-/

namespace A206590.P7415149002510835907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053150 (A170826 (n + 2)).toNat - 1

end

end A206590.P7415149002510835907

namespace A206590

/-- `A053150(A170826(n+2))-1` -/
def P7415149002510835907.Spec : Prop :=
  ∀ n, P7415149002510835907.a n = A206590 (n + 2)

end A206590

/-!
# A206591: E.g.f.: Sum_{n>=0} x^(n^2)*exp(n^2*x).

The programs for A206591, there is no canonical definition to state claims against.
-/

/-! ## A206591.P6924479255607437200

`lcm(n, A088803(a(n-1)))` with `a(0)=1`
-/

namespace A206591.P6924479255607437200
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Int.lcm (n : ℤ) (A088803 (a (n - 1)))

end

end A206591.P6924479255607437200

/-! ## A206591.P16007092612380016845

`2+A051990(a(n-1))` with `a(0)=1, a(1)=1, a(2)=2, a(3)=3`
-/

namespace A206591.P16007092612380016845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2, 3] fun n a =>
  2 + A051990 (a (n - 1)).toNat

end

end A206591.P16007092612380016845

/-!
# A206592: E.g.f.: Sum_{n>=0} x^(n^2) * exp(n*x).

The programs for A206592, there is no canonical definition to state claims against.
-/

/-! ## A206592.P18302761381451789143

`A072411(3^n)+(n-3)*(n-2)*(n-1)*n*2^(n-4)`
-/

namespace A206592.P18302761381451789143
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A072411 (3 ^ n) : ℚ) + ((n : ℤ) - 3 : ℚ) * (((n : ℤ) - 2 : ℚ) * (((n : ℤ) - 1 : ℚ) * ((n : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 4 : ℤ))))

end

end A206592.P18302761381451789143

/-! ## A206592.P5517203626418290148

`gcd(A052796(n)+n, A097945(3^n))`
-/

namespace A206592.P5517203626418290148
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A052796 n + (n : ℤ)) (A097945 (3 ^ n))

end

end A206592.P5517203626418290148

/-! ## A206592.P5848796074364919344

`A105570(A052796(n))+A028310(n)`
-/

namespace A206592.P5848796074364919344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105570 (A052796 n).toNat + A028310 n

end

end A206592.P5848796074364919344

/-! ## A206592.P3871383148164161303

`A114806(n)+A105570(A052796(n))`
-/

namespace A206592.P3871383148164161303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114806 n + A105570 (A052796 n).toNat

end

end A206592.P3871383148164161303

/-! ## A206592.P8329175591063774440

`A105570(A052796(n))+gcd(n, A193421(n))`
-/

namespace A206592.P8329175591063774440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105570 (A052796 n).toNat + (Int.gcd (n : ℤ) (A193421 n) : ℤ)

end

end A206592.P8329175591063774440

/-!
# A206593: Number of (n+1)X(n+1) 0..3 arrays with every 2X3 or 3X2 subblock having no more than three equal edges, and new values 0..3 introduced in row major order.

The programs for A206593, there is no canonical definition to state claims against.
-/

/-! ## A206593.P6761850356811588671

`A206600(∑[4*n]+1)`
-/

namespace A206593.P6761850356811588671
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206600 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A206593.P6761850356811588671

/-!
# A206594: Number of (n+1)X2 0..3 arrays with every 2X3 or 3X2 subblock having no more than three equal edges, and new values 0..3 introduced in row major order.

The programs for A206594, there is no canonical definition to state claims against.
-/

/-! ## A206594.P3297679139629308653

`A206600(∑[n]+1)`
-/

namespace A206594.P3297679139629308653
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206600 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A206594.P3297679139629308653

/-! ## A206594.P56472496842426073

`record[A206600(A114091(n+1))]`
-/

namespace A206594.P56472496842426073
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206600 (A114091 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A206594.P56472496842426073

/-! ## A206594.P9144301218846491058

`record[A206600(n+1)/A176642(n)]`
-/

namespace A206594.P9144301218846491058
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A206600 (n + 1) : ℚ) / (A176642 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A206594.P9144301218846491058

/-! ## A206594.P5320481868515823620

`record[root(A206600(n+1), A086404(n))]`
-/

namespace A206594.P5320481868515823620
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A206600 (n + 1) : ℝ) ^ (1 / (A086404 n : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A206594.P5320481868515823620

/-! ## A206594.P7103406239226636587

`record[root(A206600(n+1), A307239(n))]`
-/

namespace A206594.P7103406239226636587
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A206600 (n + 1) : ℝ) ^ (1 / (A307239 n : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A206594.P7103406239226636587

/-!
# A206595: Number of (n+1)X3 0..3 arrays with every 2X3 or 3X2 subblock having no more than three equal edges, and new values 0..3 introduced in row major order.

The programs for A206595, there is no canonical definition to state claims against.
-/

/-! ## A206595.P10732492629939712585

`A206600(∑[n+1]+2)`
-/

namespace A206595.P10732492629939712585
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206600 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A206595.P10732492629939712585

/-! ## A206595.P166548604088735596

`record[A206600(A114091(n+1)+1)]`
-/

namespace A206595.P166548604088735596
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206600 (A114091 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A206595.P166548604088735596

/-! ## A206595.P9296008454372943595

`record[A206600(A198455(n+1))]`
-/

namespace A206595.P9296008454372943595
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206600 (A198455 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A206595.P9296008454372943595

/-!
# A206596: Number of (n+1)X4 0..3 arrays with every 2X3 or 3X2 subblock having no more than three equal edges, and new values 0..3 introduced in row major order.

The programs for A206596, there is no canonical definition to state claims against.
-/

/-! ## A206596.P8499775733328359515

`A206600(∑[n+2]+4)`
-/

namespace A206596.P8499775733328359515
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206600 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A206596.P8499775733328359515

/-!
# A206597: Number of (n+1)X5 0..3 arrays with every 2X3 or 3X2 subblock having no more than three equal edges, and new values 0..3 introduced in row major order.

The programs for A206597, there is no canonical definition to state claims against.
-/

/-! ## A206597.P895806398569079502

`A206600(A055999(n)+10)`
-/

namespace A206597.P895806398569079502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206600 (A055999 n + 10).toNat

end

end A206597.P895806398569079502

/-!
# A206598: Number of (n+1)X6 0..3 arrays with every 2X3 or 3X2 subblock having no more than three equal edges, and new values 0..3 introduced in row major order.

The programs for A206598, there is no canonical definition to state claims against.
-/

/-! ## A206598.P6431340245793037995

`A206600(A046691(n+3))`
-/

namespace A206598.P6431340245793037995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206600 (A046691 (n + 3)).toNat

end

end A206598.P6431340245793037995

/-!
# A206599: Number of (n+1)X7 0..3 arrays with every 2X3 or 3X2 subblock having no more than three equal edges, and new values 0..3 introduced in row major order.

The programs for A206599, there is no canonical definition to state claims against.
-/

/-! ## A206599.P18215148389659218114

`A206600(A077169(n+6)+1)`
-/

namespace A206599.P18215148389659218114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206600 (A077169 (n + 6) + 1).toNat

end

end A206599.P18215148389659218114

